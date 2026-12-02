module
public import Proofs.Machine.Run

/-! Package M (the machine): what the rule of the place on top of the stack gives, as the Lean says
it. The reference answer `E` has a `Step` for the place, so the rule is done when the memo has what
the reference reads, and otherwise it needs the first place that the memo has not, which is read
by every rule from the memo. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

theorem step_on_top (hS : StepRefines) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {c : Ctx} {L : Limits} {E es0 es : List Entry} {π0 p' : Place}
    {ps' : List Place} {i0 : Nat} {is' : List Nat} {p : eval.outcome.Place}
    (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (henv : StepEnv ctx heap c L memo es)
    (hA : Abs c E es0 es π0 (p' :: ps') (i0 :: is'))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap.cells.val p p') :
    ∃ heap1, HeapExtends heap heap1 ∧ CellsSmall heap1 ∧
      WfHeap ctx.program.exprs.nodes.val heap1.cells.val ∧
      ((∃ rs o rs' o', eval.steps.step ctx heap memo p = .ok (.Done rs o, heap1) ∧
          DoneRep ctx.program.exprs.nodes.val heap1.cells.val rs o rs' o' ∧
          Step c (Memo.ofEntries es) p' rs' o' ∧
          heap1.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
            2 * pairsMade (Memo.ofEntries es) rs' p' o' + suppliedCost c p' + shapeCost p') ∨
        (∃ q πq j, eval.steps.step ctx heap memo p = .ok (.Need q, heap1) ∧
          PlaceRep ctx.program.exprs.nodes.val heap1.cells.val q πq ∧ j < i0 ∧
          Abs c E es0 es π0 (πq :: p' :: ps') (j :: i0 :: is') ∧
          Memo.ofEntries es πq = none ∧ πq ≠ p' ∧
          heap1.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c p' + shapeCost p')) := by
  obtain ⟨ep, hep, hpp⟩ := hA.onref.head
  have hstep := step_of_answer hE hep
  rw [hpp] at hstep
  have hle := ofEntries_le_ref hdet hA.ans hE hA.sub
  have hDBe : ep.outcome.DimBounded := hDB ep (List.mem_of_getElem? hep)
  obtain ⟨hsound, hcomp⟩ := stepAny hS ctx heap c L memo es p p' henv hp trivial
    (fun q hq => hNum ep (List.mem_of_getElem? hep) q (by rw [hpp] at *; exact hq))
    (by have := hHas ep (List.mem_of_getElem? hep); rw [hpp] at this; exact this)
    ⟨E, hE, hEall, ep, List.mem_of_getElem? hep, hpp⟩
  by_cases hall : ∀ r ∈ ep.reads, Memo.ofEntries es r ≠ none
  · obtain ⟨rs, o, heap1, hst, hdone⟩ := ((hcomp (Memo.ofEntries E) ep.reads ep.outcome hle hstep hDBe).1 hall)
    obtain ⟨hext, hwf, hcs, hsd⟩ := hsound _ _ hst
    exact ⟨heap1, hext, hcs, hwf,
      Or.inl ⟨rs, o, ep.reads, ep.outcome, hst, hdone, (hsd.2 _ _ hdone).1, (hsd.2 _ _ hdone).2⟩⟩
  · obtain ⟨q, heap1, πq, hst, hq, pre, post, hrs, hnone, hpre⟩ :=
      ((hcomp (Memo.ofEntries E) ep.reads ep.outcome hle hstep hDBe).2 hall)
    obtain ⟨hext, hwf, hcs, hsn⟩ := hsound _ _ hst
    obtain ⟨j, hj, hA'⟩ := Abs.need hdet hE hA hnone
      ⟨Memo.ofEntries E, ep.reads, ep.outcome, hle, hstep, pre, post, hrs, hpre⟩
    refine ⟨heap1, hext, hcs, hwf,
      Or.inr ⟨q, πq, j, hst, hq, hj, hA', hnone, ?_, hsn.2⟩⟩
    obtain ⟨eq, heq, hqq⟩ := hA'.onref.head
    intro hqp
    have := places_ne hE.1 heq hep (by omega)
    exact this (hqq.trans (hqp.trans hpp.symm))

end Lemma.Machine
