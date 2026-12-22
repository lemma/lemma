module
public import Proofs.Machine.Run
public import Proofs.Machine.StepCost
public import Proofs.Steps.SideAnswer

/-! What the rule of the place on top of the stack gives, as the Lean says it. The reference answer
`E` has a `Step` for the place, and the room that `place_room` has checked is the room of the rule
(`cost_of_room`), so the step of the machine (`NamedModel.step`) is sound: its rule is done from the
memo, or it needs a place without an entry that every rule of the place reads, which is an earlier
place of the reference answer. It stops only when one step cannot read a supplied value or hold the
places read on the paths that it names, or when the heap has no room for the rule. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

theorem step_on_top (model : NamedModel) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {c : Ctx} {E es0 es : List Entry} {π0 p' : Place}
    {ps' : List Place} {i0 : Nat} {is' : List Nat} {p : eval.outcome.Place} {k : Usize}
    {named : eval.paths.NamedPaths} (keep : Bool)
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (henv : AnswerEnv ctx heap c memo es)
    (hroom : PlaceRoomOk c es p' heap)
    (hinv : model.Inv ctx c heap (Memo.ofEntries es) named)
    (hA : Abs c E es0 es π0 (p' :: ps') (i0 :: is'))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p p')
    (hk : model.Cursor ctx c p heap memo named k) :
    ∃ ep, ep ∈ E ∧ ep.place = p' ∧
    StepSide c (Memo.ofEntries es) p' ∧
    ∃ r named' heap1, eval.paths.NamedPaths.step named ctx heap memo p k keep =
        .ok (r, named', heap1) ∧
      HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      model.Ext named named' ∧ model.Inv ctx c heap1 (Memo.ofEntries es) named' ∧
      match r with
      | .Err s => s = .Index ∧ (stepRoom < ep.reads.length + suppliedCost c p' ∨
          (heapRoom < heap1.cells.val.length ∧
            heap1.cells.val.length + model.size named ≤
              heap.cells.val.length + model.size named'))
      | .Ok (.Done rs o) =>
        ∃ rs' o', OutcomeRep ctx.program.exprs.nodes.val heap1 o o' ∧
          (keep = true → List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) rs.val rs') ∧
          Step c (Memo.ofEntries es) p' rs' o' ∧
          heap1.cells.val.length + model.size named ≤ heap.cells.val.length + model.size named' +
            18 + 4 * max rs'.dedup.length o'.listLen + suppliedCost c p' + shapeCost p'
      | .Ok (.Need q k') =>
        ∃ πq j, PlaceRep ctx.program.exprs.nodes.val heap1 q πq ∧ j < i0 ∧
          Abs c E es0 es π0 (πq :: p' :: ps') (j :: i0 :: is') ∧
          Memo.ofEntries es πq = none ∧ πq ≠ p' ∧ model.Cursor ctx c p heap1 memo named' k' ∧
          heap1.cells.val.length + model.size named ≤ heap.cells.val.length + model.size named' +
            18 + suppliedCost c p' + shapeCost p' := by
  obtain ⟨ep, hep, hpp⟩ := hA.onref.head
  have hmem : ep ∈ E := List.mem_of_getElem? hep
  have hstep := Lemma.Ir.step_full hE hep
  rw [hpp] at hstep
  have hle := ofEntries_le_ref hdet hA.ans hE hA.sub
  have hDBe : ep.outcome.DimBounded := hDB ep hmem
  have hfits : ∀ q, p'.expr = .number q → Fits q :=
    fun q hq => hNum ep hmem q (by rw [hpp] at *; exact hq)
  have hhas : c.prog.HasExpr p'.expr ∨ ∃ m u, p'.expr = .sizeOf m u := by
    have := hHas ep hmem; rw [hpp] at this; exact this
  have hans : StepSide c (Memo.ofEntries es) p' :=
    stepSide_of_answer henv.2.2.2.2.1 (henv.step hroom.1).2.2.1 hA.ans hE hEall
      ⟨ep, hmem, hpp⟩ (cost_of_room henv hroom hhas) (raw_of_room hroom)
  obtain ⟨r, named', heap1, hrun, hext, hwf, hcs, hx, hinv', hpost⟩ :=
    model.step ctx heap c memo es named p p' k keep (Memo.ofEntries E) ep.reads ep.outcome
      henv hroom.1 hinv hp hfits hhas hans hk hle hstep hDBe
  refine ⟨ep, hmem, hpp, hans, r, named', heap1, hrun, hext, hwf, hcs, hx, hinv', ?_⟩
  unfold NamedStepPost at hpost
  match r, hpost with
  | .Err s, hpost => exact ⟨hpost.1, hpost.2.2.imp_right fun h => ⟨h, hpost.2.1⟩⟩
  | .Ok (.Done rs o), hpost => exact hpost
  | .Ok (.Need q k'), ⟨πq, hq, hnone, hf, hcur, hcells⟩ =>
    obtain ⟨j, hj, hA'⟩ := Abs.need hdet hE hA hnone hf
    have hne : πq ≠ p' := by
      obtain ⟨eq, heq, hqq⟩ := hA'.onref.head
      have := places_ne hE.1 heq hep (Nat.ne_of_lt hj)
      rw [hqq, hpp] at this
      exact this
    exact ⟨πq, j, hq, hj, hA', hnone, hne, hcur, hcells⟩

end Lemma.Machine
