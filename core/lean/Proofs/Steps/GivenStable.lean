module
public import Proofs.Steps.GivenReadsList
public import Proofs.Steps.ReplayGiven

/-! `reads_elem` of an item that gave `Done` gives it again, and leaves the heap unchanged, in a
well formed heap that extends the heap it left and a memo whose entries extend those it read
(`GvReadsElemStable`), by the replay of its run (`Replay.runs_reads_elem`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- Two environments of a rule whose memos extend one another: the memo of the second extends the
memo of the first (`Replay.MemoExt`). -/
theorem gv_memoExt {ctx : eval.context.Ctx} {heap0 heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry} (hE0 : StepEnvCore ctx heap0 c L memo0 es0)
    (hE : StepEnvCore ctx heap c L memo es) (hp : memo0.entries.val <+: memo.entries.val) :
    Replay.MemoExt memo0 memo :=
  ⟨hp, hE0.2.2.2.2.2.1.2, hE.2.2.2.2.2.1.2,
    Lists.entries_nodup hE.2.1.2.2.1 hE.2.1.1.1 hE.2.2.2.2.2.1.1 hE.2.2.2.2.2.2.1⟩

theorem gv_reads_elem_stable : GvReadsElemStable := by
  intro ctx heap0 heap1 heap c L memo0 memo es0 es s e id Φ I l Tm E rv rs o hE0 _ _ _ _ _ _ _ _ _
    H hx hE hp
  have hw0 := hE0.2.1.2.2.1
  have hw := hE.2.1.2.2.1
  obtain ⟨-, -, hrun⟩ :=
    Replay.runs_reads_elem (nodes := ctx.program.exprs.nodes.val) (gv_memoExt hE0 hE hp) ctx s e
      id heap0 _ H
  obtain ⟨-, -, hre⟩ := hrun (Replay.lightInv_of_wf hw0)
    (lt_of_le_of_lt hx.1.length_le (Replay.wf_room hw))
  exact hre ⟨rs, o, rfl⟩ heap hx hw

end Lemma.Link
