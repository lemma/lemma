module
public import Proofs.Steps.GivenReadsLeaf
public import Proofs.Steps.GivenReadsSeq
public import Proofs.Steps.GivenReadsDim
public import Proofs.Steps.GivenAmountBase

/-! `reads_elem`, the reading of a supplied value of an element type, a range
included (a range reads both ends in turn). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- What is known of the paths of a value, in a heap that extends the heap. -/
theorem gv_knownRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap} {c : Ctx}
    {M : Memo} {F : Prop} {known : eval.given.KnownPaths} {rv : ReqVal}
    (hext : HeapExtends heap heap') (h : KnownRep nodes heap c M F known rv) :
    KnownRep nodes heap' c M F known rv := by
  intro k hk
  obtain ⟨q, i, kp, hq, hget, hkp, hrep⟩ := h k hk
  exact ⟨q, i, kp, gv_pathRep_ext hext hq, hget, hkp, ga_knownPathRep_ext hext hrep⟩

/-- The room for the places read on the paths of a value, in a heap that extends the heap. -/
theorem gv_knownReadsRoom_ext {heap heap' : eval.heap.Heap} {known : eval.given.KnownPaths}
    {rv : ReqVal} (hext : HeapExtends heap heap') (h : KnownReadsRoom heap known rv) :
    KnownReadsRoom heap' known rv := by
  obtain ⟨ns, hns, hsum⟩ := h
  refine ⟨ns, hns.imp ?_, hsum⟩
  rintro k n ⟨q, kp, hq, hof, hn⟩
  exact ⟨q, kp, gv_pathRep_ext hext hq, hof, hn⟩

/-- A reading of the path of a unit, in a heap that extends the heap. -/
theorem gv_knownReads_ext {heap heap' : eval.heap.Heap} {known : eval.given.KnownPaths}
    {ks : List Key} {ns : List Nat} (hext : HeapExtends heap heap')
    (h : List.Forall₂ (KnownReads heap known) ks ns) :
    List.Forall₂ (KnownReads heap' known) ks ns := by
  refine h.imp ?_
  rintro k n ⟨q, kp, hq, hof, hn⟩
  exact ⟨q, kp, gv_pathRep_ext hext hq, hof, hn⟩

/-- What is known of the paths of a value whose shape holds is known whatever is asked. -/
theorem KnownRep.of_holds {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx}
    {M : Memo} {F F' : Prop} {known : eval.given.KnownPaths} {rv : ReqVal} (hF : F)
    (h : KnownRep nodes heap c M F known rv) : KnownRep nodes heap c M F' known rv := by
  intro k hk
  obtain ⟨q, i, kp, hq, hget, hkp, h1, h2, h3, h4⟩ := h k hk
  exact ⟨q, i, kp, hq, hget, hkp, h1, h2, h3, fun _ => h4 hF⟩

/-- The readings of the paths of two lists, one after the other. -/
theorem gvr_forall₂_split {α β : Type} {R : α → β → Prop} {a b : List α} {ns : List β}
    (h : List.Forall₂ R (a ++ b) ns) :
    ∃ na nb, ns = na ++ nb ∧ List.Forall₂ R a na ∧ List.Forall₂ R b nb := by
  refine ⟨ns.take a.length, ns.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · simpa using List.forall₂_take a.length h
  · simpa using List.forall₂_drop a.length h

theorem ReqStepRoom.sub {rv y : ReqVal} (h : ReqStepRoom rv) (hy : ReqVal.Sub y rv) :
    ReqStepRoom y := fun z hz => h z (Relation.ReflTransGen.trans hz hy)

theorem amountPaths_length (v : ReqVal) : (amountPaths v).length = amountUnits v := by
  cases v <;> simp [amountPaths, amountUnits]

theorem ReqStepRoom.amountUnits_le {rv : ReqVal} (h : ReqStepRoom rv) :
    amountUnits rv ≤ Usize.max / 64 := by
  have := h rv .refl
  cases rv <;> simp_all [amountUnits]

theorem gvr_range_end {r : ir.syntax.RangeOf} {rr : RangeOf} (h : RangeOfRep r rr) :
    ∃ en, eval.given.range_end_elem r = ok en ∧ ElemRep en rr.elem ∧ ∀ r', rr.elem ≠ .range r' := by
  cases r with
  | Number =>
    cases rr with
    | number => exact ⟨.Number, rfl, trivial, fun r' => by simp [RangeOf.elem]⟩
    | measure m => simp [RangeOfRep] at h
  | Measure m =>
    cases rr with
    | number => simp [RangeOfRep] at h
    | measure m' =>
      unfold eval.given.range_end_elem
      dsimp only
      rw [HeapSpec.copy_meas_ok]
      simp only [bind_ok]
      exact ⟨.Measure m, rfl, h, fun r' => by simp [RangeOf.elem]⟩

theorem gvr_elem_leaf {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {e : ir.syntax.Elem} {id : Usize} (h : ∀ r, e ≠ .Range r) :
    eval.given.reads_elem ctx heap memo known s e id =
      eval.given.reads_leaf ctx heap memo known s e id := by
  cases e with
  | Range r => exact absurd rfl (h r)
  | _ => rfl

end Lemma.Link
