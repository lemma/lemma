module
public import Proofs.Machine.Run
public import Proofs.Steps.SideAnswer

/-! What the rule of the place on top of the stack gives, as the Lean says
it. The reference answer `E` has a `Step` for the place, so the rule is done when the memo has what
the reference reads, and otherwise it needs the first place that the memo has not, which is read
by every rule from the memo. The place is stepped with a cursor that it may be stepped with
(`CursorFrom`), which gives what the cursor 0 gives (`StepCursor`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

theorem step_on_top (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {c : Ctx} [RunLayout c] {L : Limits} {E es0 es : List Entry} {π0 p' : Place}
    {ps' : List Place} {i0 : Nat} {is' : List Nat} {p : eval.outcome.Place} {k : Usize}
    (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (henv : AnswerEnv ctx heap c L memo es)
    (hA : Abs c E es0 es π0 (p' :: ps') (i0 :: is'))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p p')
    (hk : CursorFrom ctx c L p heap memo k) :
    ∃ heap1, HeapExtends heap heap1 ∧ CellsSmall heap1 ∧
      StepSide c (Memo.ofEntries es) p' ∧
      WfHeap ctx.program.exprs.nodes.val heap1 ∧
      ((∃ rs o rs' o', eval.steps.step ctx heap memo p k = .ok (.Done rs o, heap1) ∧
          DoneRep ctx.program.exprs.nodes.val heap1 rs o rs' o' ∧
          Step c (Memo.ofEntries es) p' rs' o' ∧
          heap1.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
            suppliedCost c p' + shapeCost p') ∨
        (∃ q k' πq j, eval.steps.step ctx heap memo p k = .ok (.Need q k', heap1) ∧
          PlaceRep ctx.program.exprs.nodes.val heap1 q πq ∧ j < i0 ∧
          Abs c E es0 es π0 (πq :: p' :: ps') (j :: i0 :: is') ∧
          Memo.ofEntries es πq = none ∧ πq ≠ p' ∧
          heap1.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c p' + shapeCost p')) := by
  obtain ⟨ep, hep, hpp⟩ := hA.onref.head
  have hstep := step_of_answer hE hep
  rw [hpp] at hstep
  have hle := ofEntries_le_ref hdet hA.ans hE hA.sub
  have hDBe : ep.outcome.DimBounded := hDB ep (List.mem_of_getElem? hep)
  have hfits : ∀ q, p'.expr = .number q → Fits q :=
    fun q hq => hNum ep (List.mem_of_getElem? hep) q (by rw [hpp] at *; exact hq)
  have hhas : c.prog.HasExpr p'.expr ∨ ∃ m u, p'.expr = .sizeOf m u := by
    have := hHas ep (List.mem_of_getElem? hep); rw [hpp] at this; exact this
  have keyed : Room.Lmax c.prog c.ann L.rows * (1 + Room.κ c.prog) < Usize.max := by
    have input := henv.2.2.1
    unfold RunLayout.input at input
    split at input
    · exact input.2.1
    · exact keyedRaw_of_wide henv.2.2.2.2.1 (by have := Encode.usize_max_64 input.1.1; omega)
  have hans : StepSide c (Memo.ofEntries es) p' :=
    stepSide_of_answer henv.2.2.2.2.1 henv.step.2.2.1 hA.ans hE hEall hA.sub ⟨ep, List.mem_of_getElem? hep, hpp⟩
      keyed
  rw [hC ctx heap c L memo es p p' k henv.step hp hfits hhas hans hk]
  obtain ⟨hsound, hcomp⟩ := stepAny hS ctx heap c L memo es p p' henv.step hp trivial hfits hhas hans
  by_cases hall : ∀ r ∈ ep.reads, Memo.ofEntries es r ≠ none
  · obtain ⟨rs, o, heap1, hst, hdone⟩ := ((hcomp (Memo.ofEntries E) ep.reads ep.outcome hle hstep hDBe).1 hall)
    obtain ⟨hext, hwf, hcs, hsd⟩ := hsound _ _ hst
    exact ⟨heap1, hext, hcs, hans, hwf,
      Or.inl ⟨rs, o, ep.reads, ep.outcome, hst, hdone, (hsd.2 _ _ hdone).1, (hsd.2 _ _ hdone).2⟩⟩
  · obtain ⟨q, k', heap1, πq, hst, hq, pre, post, hrs, hnone, hpre⟩ :=
      ((hcomp (Memo.ofEntries E) ep.reads ep.outcome hle hstep hDBe).2 hall)
    obtain ⟨hext, hwf, hcs, hsn⟩ := hsound _ _ hst
    obtain ⟨j, hj, hA'⟩ := Abs.need hdet hE hA hnone
      ⟨Memo.ofEntries E, ep.reads, ep.outcome, hle, hstep, pre, post, hrs, hpre⟩
    refine ⟨heap1, hext, hcs, hans, hwf,
      Or.inr ⟨q, k', πq, j, hst, hq, hj, hA', hnone, ?_, hsn.2⟩⟩
    obtain ⟨eq, heq, hqq⟩ := hA'.onref.head
    intro hqp
    have := places_ne hE.1 heq hep (by omega)
    exact this (hqq.trans (hqp.trans hpp.symm))

end Lemma.Machine
