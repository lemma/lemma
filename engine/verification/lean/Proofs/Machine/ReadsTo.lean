module
public import Proofs.Machine.PathsFound

/-! `NamedPaths::reads_to`: the places read to find a path, in order: those of the path found
before it (`above`), then those of its last part (`ReadsTo`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec

theorem segment_length (reads : eval.paths.SegmentReads) :
    reads.len ⦃ k => k.val = reads.val.length ⦄ := by
  cases reads <;> simp [eval.paths.SegmentReads.len,eval.paths.SegmentReads.val]

/-- Append a segment in reverse order. A row can add its pending element
and then the list itself. Both writes fit the original reservation. -/
theorem push_backwards_spec (into : alloc.vec.Vec eval.outcome.Place)
    (reads : eval.paths.SegmentReads)
    (hroom : into.val.length + reads.val.length ≤ Usize.max) :
    reads.push_backwards into ⦃ r => r.val = into.val ++ reads.val.reverse ⦄ := by
  cases reads with
  | Empty => simp [eval.paths.SegmentReads.push_backwards,eval.paths.SegmentReads.val]
  | One p =>
    obtain ⟨after,push,eq⟩ := gv_push_ok into p (by simp [eval.paths.SegmentReads.val] at hroom; omega)
    simp [eval.paths.SegmentReads.push_backwards,eval.paths.SegmentReads.val,push,eq]
  | Two p q =>
    simp [eval.paths.SegmentReads.val] at hroom
    obtain ⟨partialRow,first,part⟩ := gv_push_ok into q (by omega)
    obtain ⟨after,second,eq⟩ := gv_push_ok partialRow p (by rw [part]; simp; omega)
    simp [eval.paths.SegmentReads.push_backwards,eval.paths.SegmentReads.val,first,second,part,eq]

/-- The places read to find the path at a position of what is found. -/
inductive ReadsTo (found : List eval.paths.Found) : Nat → List eval.outcome.Place → Prop where
  | zero : ReadsTo found 0 []
  | step {k : Nat} {f : eval.paths.Found} {r : List eval.outcome.Place} (hk : 0 < k)
      (hf : found[k]? = some f) (h : ReadsTo found f.above.val r) :
      ReadsTo found k (r ++ f.reads.val)

theorem ReadsTo.fun {found : List eval.paths.Found} {k : Nat} {r r' : List eval.outcome.Place}
    (h : ReadsTo found k r) (h' : ReadsTo found k r') : r = r' := by
  induction h generalizing r' with
  | zero =>
    cases h' with
    | zero => rfl
    | step hk _ _ => omega
  | step hk hf _ ih =>
    cases h' with
    | zero => omega
    | step hk' hf' h'' =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      rw [ih h'']

/-- The places read to find a path stay the same when more is found. -/
theorem ReadsTo.mono {found found' : List eval.paths.Found} (hp : found <+: found') {k : Nat}
    {r : List eval.outcome.Place} (h : ReadsTo found k r) : ReadsTo found' k r := by
  induction h with
  | zero => exact .zero
  | step hk hf _ ih =>
    refine .step hk ?_ ih
    obtain ⟨t, rfl⟩ := hp
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
  {ix : eval.paths.PathIndex} {found : List eval.paths.Found} {qs : List Usize} {As : List FAbs}

/-- The places read to find a path found are those of its instance. -/
theorem ReadsTo.rep (hF : FoundRep nodes heap c M ix found qs As) {k : Nat}
    {r : List eval.outcome.Place} (h : ReadsTo found k r) :
    ∀ A, As[k]? = some A → List.Forall₂ (PlaceRep nodes heap) r A.2.2 := by
  induction h with
  | zero =>
    intro A hA
    have hl : 0 < found.length := by
      rw [← hF.lenA]; exact (List.getElem?_eq_some_iff.mp hA).1
    obtain ⟨-, -, -, -, h5, -⟩ := hF.ent 0 _ _ _
      (List.getElem?_eq_getElem (by rw [hF.lenq]; exact hl)) (List.getElem?_eq_getElem hl) hA
    rw [(h5 rfl).2]
    exact .nil
  | @step k f r hk hf _ ih =>
    intro A hA
    have hl : k < found.length := (List.getElem?_eq_some_iff.mp hf).1
    obtain ⟨-, -, -, -, -, h6⟩ := hF.ent k _ _ _
      (List.getElem?_eq_getElem (by rw [hF.lenq]; exact hl)) hf hA
    obtain ⟨-, A0, s, rr, hA0, -, hrs, hrr⟩ := h6 hk
    rw [hrs]
    exact List.rel_append (ih A0 hA0) hrr

open eval.paths plan.premises

abbrev directReads := plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place

/-- Each slot receives exactly one place, ordered from the root to the leaf.
The bound counts both the member and the selected element of each row. -/
structure RouteModel {S : Type} (ops : TableBuffer S eval.outcome.Place) (bound : Nat) where
  live : S → Prop
  stopped : S → eval.storage.Stop → Prop
  reserve : ∀ {s}, live s → ∀ n : Usize, n.val ≤ 2 * bound →
    ops.fresh s n ⦃ r => match r.1 with
      | .Err reason => stopped r.2 reason
      | .Ok reads => live r.2 ∧ reads = alloc.vec.Vec.new eval.outcome.Place ⦄

def directRoutes {bound : Nat} : RouteModel directReads bound where
  live := fun _ => True
  stopped := fun _ _ => False
  reserve := by
    intro s _ n _
    simp [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh]

/-- Every step of the count consumes one ancestor link. The entries remaining
to be visited account for exactly the unread prefix. -/
theorem count_route {self : NamedPaths}
    (hF : FoundRep nodes heap c M self.index self.found.val qs As) {k : Usize} {A : FAbs}
    (hA : As[k.val]? = some A) (hroom : A.2.2.length ≤ Usize.max) :
    self.reads_to_loop0 0#usize k ⦃ result => result.1 = self ∧ result.2.val = A.2.2.length ⦄ := by
  unfold NamedPaths.reads_to_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => q.2.val)
    (inv := fun q => ∃ a, As[q.2.val]? = some a ∧ q.1.val + a.2.2.length = A.2.2.length)
  · rintro ⟨count,i⟩ ⟨a,atIndex,total⟩
    simp only at atIndex total ⊢
    unfold NamedPaths.reads_to_loop0.body
    have inRange : i.val < self.found.val.length := by
      rw [← hF.lenA]; exact (List.getElem?_eq_some_iff.mp atIndex).1
    have here : self.found.val[i.val]? = some self.found.val[i.val] := List.getElem?_eq_getElem inRange
    obtain ⟨_,_,_,_,root,child⟩ := hF.ent i.val _ _ _
      (List.getElem?_eq_getElem (by rw [hF.lenq]; exact inRange)) here atIndex
    by_cases next : i != 0#usize
    · have hp : 0 < i.val := by
        have : ¬ i.val = 0 := by simpa using next
        omega
      obtain ⟨decrease,parent,_,part,above,_,reads,matchPart⟩ := child hp
      rw [reads,List.length_append,← matchPart.length_eq] at total
      simp only [next,ite_true,HeapSpec.vec_index_ok here,bind_ok]
      step with segment_length as ⟨size,len⟩
      step as ⟨newCount,eq⟩
      exact ⟨⟨parent,above,by omega⟩,decrease⟩
    · have first : i.val = 0 := by simpa using next
      rw [(root first).2] at total
      simp only [next,Bool.false_eq_true,ite_false,spec_ok]
      exact ⟨trivial,by simpa using total⟩
  · exact ⟨A,hA,by simp⟩

theorem read_route {self : NamedPaths}
    (hF : FoundRep nodes heap c M self.index self.found.val qs As) {k : Usize} {A : FAbs}
    (hA : As[k.val]? = some A) (hroom : A.2.2.length ≤ Usize.max) :
    self.reads_to_loop1 (alloc.vec.Vec.new eval.outcome.Place) k
      ⦃ back => ReadsTo self.found.val k.val back.val.reverse ⦄ := by
  unfold NamedPaths.reads_to_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => q.2.val)
    (inv := fun q => (∃ A1 rest, As[q.2.val]? = some A1 ∧ A.2.2 = A1.2.2 ++ rest ∧
        q.1.val.length = rest.length) ∧
      ∀ r, ReadsTo self.found.val q.2.val r → ReadsTo self.found.val k.val (r ++ q.1.val.reverse))
  · rintro ⟨back, a⟩ ⟨⟨A1, rest, hA1, hrest, hbl⟩, hinv⟩
    simp only at hA1 hbl hinv ⊢
    unfold NamedPaths.reads_to_loop1.body
    by_cases hne : a != 0#usize
    · simp only [hne, ite_true]
      have hap : 0 < a.val := by
        have : ¬ a.val = 0 := by simpa using hne
        omega
      have hal : a.val < self.found.val.length := by
        rw [← hF.lenA]; exact (List.getElem?_eq_some_iff.mp hA1).1
      have hf : self.found.val[a.val]? = some self.found.val[a.val] :=
        List.getElem?_eq_getElem hal
      obtain ⟨-, -, -, -, -, h6⟩ := hF.ent a.val _ _ _
        (List.getElem?_eq_getElem (by rw [hF.lenq]; exact hal)) hf hA1
      obtain ⟨hab, A0, s, rr, hA0, -, hrs, hrr⟩ := h6 hap
      have hrl := hrr.length_eq
      have hlen : A.2.2.length = A0.2.2.length + rr.length + rest.length := by
        rw [hrest, hrs]; simp; omega
      obtain ⟨back1,hbe,hb1'⟩ := Lemma.Link.s1_spec_exists
        (push_backwards_spec back self.found.val[a.val].reads (by omega))
      simp only [Lemma.Link.HeapSpec.vec_index_ok hf, bind_ok, hbe, spec_ok]
      refine ⟨⟨⟨A0, rr ++ rest, hA0, by rw [hrest, hrs]; simp, by rw [hb1']; simp; omega⟩,
        ?_⟩, hab⟩
      intro r hr
      have := hinv _ (ReadsTo.step hap hf hr)
      rw [hb1']
      simpa using this
    · simp only [hne, Bool.false_eq_true, ite_false, spec_ok]
      have ha0 : a.val = 0 := by simpa using hne
      have := hinv [] (by rw [ha0]; exact .zero)
      simpa using this
  · exact ⟨⟨A, [], hA, by simp, rfl⟩, fun r hr => by simpa using hr⟩

/-- The order on return is independent of the reservation. A denied
reservation precedes the first append and leaves the caller's table intact. -/
theorem reads_to_spec {self : NamedPaths}
    {S : Type} {ops : TableBuffer S eval.outcome.Place} {B : Nat}
    (model : RouteModel ops B) {state : S} (active : model.live state)
    (hF : FoundRep nodes heap c M self.index self.found.val qs As) {k : Usize} {A : FAbs}
    (hA : As[k.val]? = some A) (hroom : A.2.2.length ≤ Usize.max) (small : A.2.2.length ≤ 2 * B) :
    NamedPaths.reads_to ops self k state ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2 reason
      | .Ok reads => model.live r.2 ∧ ReadsTo self.found.val k.val reads.val ∧
        reads.val.length = A.2.2.length ∧
        NamedPaths.reads_to directReads self k () = ok (.Ok reads,()) ⦄ := by
  obtain ⟨⟨_,count⟩,counted,rfl,exactCount⟩ :=
    Lemma.Link.s1_spec_exists (count_route hF hA hroom)
  obtain ⟨⟨answer,next⟩,fresh,post⟩ :=
    Lemma.Link.s1_spec_exists (model.reserve active count (by simpa [exactCount] using small))
  unfold NamedPaths.reads_to
  simp only [counted,uncurry,bind_ok,fresh,core.result.Result.Insts.CoreOpsTry.branch]
  cases answer with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok buffer =>
    obtain ⟨alive,rfl⟩ := post
    obtain ⟨back,read,order⟩ := Lemma.Link.s1_spec_exists (read_route hF hA hroom)
    simp only [read,
      plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
      core.slice.Slice.reverse,alloc.vec.Vec.deref_mut,lift,spec_ok]
    simp only [alloc.vec.Vec.val,Slice.from_val]
    exact ⟨alive,order,(ReadsTo.rep hF order A hA).length_eq,trivial⟩

end Lemma.Machine
