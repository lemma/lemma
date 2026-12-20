module
public import Proofs.Machine.PathsFound

/-! `NamedPaths::reads_to`: the places read to find a path, in order: those of the path found
before it (`above`), then those of its last part (`ReadsTo`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec

/-- `push_backwards`: the places are added, the last one first. -/
theorem push_backwards_spec (into : alloc.vec.Vec eval.outcome.Place)
    («from» : Slice eval.outcome.Place)
    (hroom : into.val.length + «from».val.length ≤ Usize.max) :
    eval.paths.push_backwards into «from» ⦃ r => r.val = into.val ++ «from».val.reverse ⦄ := by
  unfold eval.paths.push_backwards eval.paths.push_backwards_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ «from».val.length ∧
      q.1.val = into.val ++ («from».val.drop q.2.val).reverse)
  · rintro ⟨acc, i⟩ ⟨hi, hacc⟩
    simp only at hi hacc ⊢
    unfold eval.paths.push_backwards_loop.body
    by_cases hpos : i > 0#usize
    · simp only [hpos, ite_true]
      have hip : 0 < i.val := by scalar_tac
      obtain ⟨i1, hi1e, hi1⟩ := gv_sub1 i (by omega)
      have hlt : i1.val < «from».val.length := by omega
      have hidx : Slice.index_usize «from» i1 = ok «from».val[i1.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hlt]
      have hal : acc.val.length ≤ into.val.length + («from».val.length - i.val) := by
        rw [hacc]; simp
      obtain ⟨acc1, hpe, hacc1⟩ := gv_push_ok acc «from».val[i1.val] (by omega)
      simp only [hi1e, bind_ok, hidx, hpe, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hacc1, hacc, List.drop_eq_getElem_cons hlt]
      have : i1.val + 1 = i.val := by omega
      simp [this]
    · simp only [hpos, ite_false, spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      rw [hacc, hi0]
      simp
  · refine ⟨by simp, ?_⟩
    simp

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

/-- `reads_to`: the places read to find the path at a position. -/
theorem reads_to_spec {self : eval.paths.NamedPaths}
    (hF : FoundRep nodes heap c M self.index self.found.val qs As) {k : Usize} {A : FAbs}
    (hA : As[k.val]? = some A) (hroom : A.2.2.length ≤ Usize.max) :
    eval.paths.NamedPaths.reads_to self k ⦃ r => ReadsTo self.found.val k.val r.val ⦄ := by
  unfold eval.paths.NamedPaths.reads_to
  have hloop : eval.paths.NamedPaths.reads_to_loop self (alloc.vec.Vec.new eval.outcome.Place) k
      ⦃ back => ReadsTo self.found.val k.val back.val.reverse ⦄ := by
    unfold eval.paths.NamedPaths.reads_to_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => q.2.val)
      (inv := fun q => (∃ A1 rest, As[q.2.val]? = some A1 ∧ A.2.2 = A1.2.2 ++ rest ∧
          q.1.val.length = rest.length) ∧
        ∀ r, ReadsTo self.found.val q.2.val r → ReadsTo self.found.val k.val (r ++ q.1.val.reverse))
    · rintro ⟨back, a⟩ ⟨⟨A1, rest, hA1, hrest, hbl⟩, hinv⟩
      simp only at hA1 hbl hinv ⊢
      unfold eval.paths.NamedPaths.reads_to_loop.body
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
        have hdv : (alloc.vec.Vec.deref self.found.val[a.val].reads).val =
            self.found.val[a.val].reads.val := by simp [alloc.vec.Vec.deref]
        have hlen : A.2.2.length = A0.2.2.length + rr.length + rest.length := by
          rw [hrest, hrs]; simp; omega
        obtain ⟨back1, hbe, hb1⟩ := Lemma.Link.s1_spec_exists (push_backwards_spec back
          (alloc.vec.Vec.deref self.found.val[a.val].reads) (by
            rw [hdv]; omega))
        have hb1' : back1.val = back.val ++ self.found.val[a.val].reads.val.reverse := by
          rw [hb1, hdv]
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
  refine spec_bind hloop ?_
  intro back hback
  have hbl : back.val.length ≤ Usize.max := by
    have := (ReadsTo.rep hF hback A hA).length_eq
    simp at this
    omega
  have hdv : (alloc.vec.Vec.deref back).val = back.val := by simp [alloc.vec.Vec.deref]
  refine spec_mono (push_backwards_spec (alloc.vec.Vec.new eval.outcome.Place)
    (alloc.vec.Vec.deref back) (by rw [hdv]; simp)) ?_
  intro r hr
  have hr' : r.val = back.val.reverse := by
    rw [hr, hdv]; simp
  rw [hr']
  exact hback

end Lemma.Machine
