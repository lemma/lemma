module
public import Proofs.Query.DirectJunction

public import Proofs.Query.JunctionOperands
public import Proofs.Query.JunctionResults

/-! **`junction`** of `astep/lists.rs` (the scan of `and`, `or`,
`any` and `all`).

- `jrust_iff`: what the Rust joins after the scan (`JRust`) is the hits (`JHit`) and, when every place
  may be another outcome than the absorbing boolean, the other boolean when every place may be a value
  other than it and the violations (`VSet`).
- `junction_spec`: when a place that the scan looks at (`jScan`) is not given, the first such place
  is the error and nothing changed; otherwise the rep is exact for the closure of the union of the
  set it was exact for and `JRust`, the reads are the list (when given) and the first
  `junctionReads` places added (none when a place is looked at and no run reads one), and `any` says
  whether something was joined. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- The list place and its place, when there is one. -/
def OptPlaceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Option eval.outcome.Place → Option Place → Prop
  | none, none => True
  | some q, some π => PlaceRep nodes heap q π
  | _, _ => False

theorem readsAdd_append_list (rs l1 l2 : List Place) :
    readsAdd rs (l1 ++ l2) = readsAdd (readsAdd rs l1) l2 := by
  induction l1 generalizing rs with
  | nil => rfl
  | cons x l ih => exact ih _

/-- What `junction` gives when every place the scan looks at is given: the heap grew, the rep is
exact for the closure of `T` joined with `JRust`, the reads, and `any`. -/
abbrev JTail (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World) (b : Bool)
    (R : Place → ARec) (πs : List Place) (lam : Option Place) (A : ARep) (rs : List Place)
    (any : Bool) (T : Outcome → Prop) (heap' : eval.heap.Heap) (g' : eval.query.astep.Gathered) :
    Prop :=
  Grew nodes heap heap' (πs.length + 1) ∧ ∃ C rs', GatheredRep nodes heap' g' C rs' g'.any ∧
    Exact (Clo (Union T (JRust w b R (jScan b R πs) πs.length))) C ∧ C.size ≤ A.size ∧
    rs' = (if 0 < πs.length ∧ junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 then rs
      else readsAdd rs (lam.toList ++
        πs.take (junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep)))) ∧
    (g'.any = true ↔ any = true ∨ ∃ o, JRust w b R (jScan b R πs) πs.length o)

/-- **`junction`**: the first place that the scan looks at and that is not given is the error, and
nothing changed; when every place it looks at is given, `JTail`. -/
theorem junction_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {list : Option eval.outcome.Place} {lam : Option Place} (hl : OptPlaceRep nodes heap list lam)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (b : Bool)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (hroomH : heap.cells.val.length + πs.length + 3 ≤ Usize.max)
    (hroomR : rs.length + πs.length + 3 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max) :
    Lemma.Link.QueryLists.directJunction heap look list ps b g ⦃ x =>
      (∀ e, x.1 = .Err e → x.2.1 = heap ∧ x.2.2 = g ∧ ∃ q k π, e = .Need q ∧ (jScan b R πs)[k]? = some π ∧
        π ∉ gv ∧ (∀ ρ ∈ (jScan b R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ u, x.1 = .Ok u → (∀ ρ ∈ jScan b R πs, ρ ∈ gv) ∧
        JTail nodes heap w b R πs lam A rs any T x.2.1 x.2.2) ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold Lemma.Link.QueryLists.directJunction eval.query.astep.lists.try_junction
  obtain ⟨⟨r,⟨⟩⟩,run,err,success⟩ := spec_imp_exists
    (junction_operands_spec (look := look) hn hw hrr hsz hp b (by omega))
  simp only [run,bind_ok,uncurry] at *
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    refine ⟨?_, fun _ h => by cases h⟩
    rintro e he
    cases he
    exact ⟨trivial,trivial,err _ rfl⟩
  | Ok reps =>
    obtain ⟨given,hr⟩ := success reps rfl
    have hrs : List.Forall₂ (RepRep nodes heap) (alloc.vec.Vec.deref reps).val
        ((jScan b R πs).map fun ρ => (R ρ).rep) := by rw [deref_val]; exact hr
    obtain ⟨m,read,count⟩ := spec_imp_exists (junction_reads_spec b _ hrs)
    have hlsc := jScan_length_le b R πs
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,read]
    by_cases zero : 0 < πs.length ∧ m.val = 0
    · obtain ⟨hn0,h0⟩ := zero
      have ne : core.slice.Slice.is_empty ps = ok false := by
        have : ps.val ≠ [] := List.ne_nil_of_length_pos (by omega)
        simp [core.slice.Slice.is_empty,this]
      have hm0 : m = 0#usize := by scalar_tac
      simp only [ne,bind_ok,Bool.false_eq_true,hm0,↓reduceIte,uncurry]
      have hm0' : junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 := by
        rw [← count, hm0]; rfl
      refine (spec_ok _).mpr (And.intro (fun q hq => by cases hq) (fun u _ => ⟨given,
        (Grew.refl hw).mono (by omega), A, rs, ?_, ?_, le_refl _, by simp [hn0, hm0'], ?_⟩))
      · exact hg.2.2 ▸ hg
      · refine union_none hA (fun o ho => ?_)
        rw [jrust_iff hlsc, hm0'] at ho
        rcases ho with ho | ⟨⟨h0, -⟩, -⟩
        · exact jHit_zero _ _ _ ho
        · omega
      · rw [hg.2.2]
        constructor
        · exact Or.inl
        · rintro (h | ⟨o, ho⟩)
          · exact h
          · rw [jrust_iff hlsc, hm0'] at ho
            rcases ho with ho | ⟨⟨h0, -⟩, -⟩
            · exact absurd ho (jHit_zero _ _ _)
            · omega
    · obtain ⟨g1,first,rep⟩ : ∃ g1, (match list with
          | none => g1 = g
          | some p => Lemma.Link.QueryLists.directRead g p = ok g1) ∧
          GatheredRep nodes heap g1 A (readsAdd rs lam.toList) any := by
        cases list <;> cases lam <;> simp only [OptPlaceRep] at hl
        · exact ⟨g,rfl,hg⟩
        · obtain ⟨g',call,rep,-⟩ := spec_imp_exists (gathered_read_spec hn hw hg hl (by omega))
          exact ⟨g',call,by simpa [readsAdd] using rep⟩
      have firstLen : (readsAdd rs lam.toList).length ≤ rs.length + 1 := by
        have := length_readsAdd rs lam.toList
        cases lam <;> simp_all only [Option.toList_none, Option.toList_some, List.length_nil,
          List.length_cons]; omega
      obtain ⟨⟨a,h2,g2,⟨⟩⟩,finish,ha,growth,C,hrep,hx,hs,hy⟩ := spec_imp_exists
        (junction_results_spec hn hw hp hrs (fun ρ h => hE ρ (given ρ h)) count.symm hlsc
          (by omega) rep hA (by omega) hroomA)
      dsimp only at ha growth hrep hx hs hy
      subst a
      have tail : JTail nodes heap w b R πs lam A rs any T h2 g2 := by
        refine ⟨growth,C,_,hrep,hx,hs,?_,hy⟩
        rw [← count, ite_eq_right zero, readsAdd_append_list]
      have full : core.slice.Slice.is_empty ps = ok (decide (πs.length = 0)) := by
        simp [core.slice.Slice.is_empty,← hlen]
      have skip : πs.length ≠ 0 → m ≠ 0#usize := by
        rintro h rfl
        exact zero ⟨by omega,rfl⟩
      cases list with
      | none =>
        dsimp only at first
        subst g1
        by_cases e : πs.length = 0 <;>
          simp only [full,e,decide_true,decide_false,bind_ok,↓reduceIte,Bool.false_eq_true,
            finish,uncurry,eval.query.astep.lists.allocated,spec_ok]
        all_goals try simp only [skip e, ↓reduceIte, bind_ok, uncurry, spec_ok]
        all_goals exact ⟨(fun _ h => by cases h),fun _ _ => ⟨given,tail⟩⟩
      | some p =>
        dsimp only at first
        by_cases e : πs.length = 0 <;>
          simp only [full,e,decide_true,decide_false,bind_ok,↓reduceIte,Bool.false_eq_true,
            direct_read,first,finish,uncurry,eval.query.astep.lists.allocated,
            spec_ok]
        all_goals try simp only [skip e, ↓reduceIte, bind_ok, uncurry, spec_ok]
        all_goals exact ⟨(fun _ h => by cases h),fun _ _ => ⟨given,tail⟩⟩

/-- **`junction` over distinct places**: as `junction_spec`, with the outcomes of the junction
(`JOut`) in place of what the Rust joins (`jrust_exact`, `jrust_cover`). -/
theorem junction_exact_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hE : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {list : Option eval.outcome.Place} {lam : Option Place} (hl : OptPlaceRep nodes heap list lam)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (hnd : πs.Nodup) (b : Bool)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (hroomH : heap.cells.val.length + πs.length + 3 ≤ Usize.max)
    (hroomR : rs.length + πs.length + 3 ≤ Usize.max) (hroomA : A.size + 2 ≤ Usize.max) :
    Lemma.Link.QueryLists.directJunction heap look list ps b g ⦃ x =>
      (∀ e, x.1 = .Err e → x.2.1 = heap ∧ x.2.2 = g ∧ ∃ q k π, e = .Need q ∧ (jScan b R πs)[k]? = some π ∧
        π ∉ gv ∧ (∀ ρ ∈ (jScan b R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
      (∀ u, x.1 = .Ok u → (∀ ρ ∈ jScan b R πs, ρ ∈ gv) ∧
        Grew nodes heap x.2.1 (πs.length + 1) ∧ ∃ C rs', GatheredRep nodes x.2.1 x.2.2 C rs' x.2.2.any ∧
        Exact (Clo (RecordJoin.Union T (Lemma.Ir.AbsStep.JOut w b πs))) C ∧ C.size ≤ A.size ∧
        rs' = (if 0 < πs.length ∧ junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep) = 0 then rs
          else readsAdd rs (lam.toList ++
            πs.take (junctionReads b ((jScan b R πs).map fun ρ => (R ρ).rep)))) ∧
        (x.2.2.any = true ↔ any = true ∨ ∃ o, Lemma.Ir.AbsStep.JOut w b πs o)) ⦄ := by
  apply spec_mono (junction_spec hn hw hrr hE hsz hl hp b hg hA hroomH hroomR hroomA)
  rintro x ⟨herr, hok⟩
  refine ⟨herr, fun u hu => ?_⟩
  obtain ⟨hgv, hG, C, rs', hgC, hC, hCs, hrs', hany⟩ := hok u hu
  have hA' : ∀ ρ ∈ jScan b R πs, Late.ARec.Rep w ρ (R ρ) := fun ρ h => hE ρ (hgv ρ h)
  obtain ⟨h1, h2⟩ := jrust_cover (w := w) hnd hA'
  refine ⟨hgv, hG, C, rs', hgC, jrust_exact hnd hA' hC, hCs, hrs', ?_⟩
  rw [hany]
  constructor
  · rintro (h | ⟨o, ho⟩)
    · exact Or.inl h
    · obtain ⟨o', ho', -⟩ := h1 o ho
      exact Or.inr ⟨o', ho'⟩
  · rintro (h | ⟨o, ho⟩)
    · exact Or.inl h
    · obtain ⟨o', ho', -⟩ := h2 o ho
      exact Or.inr ⟨o', ho'⟩

end Lemma.Link.QueryLists
