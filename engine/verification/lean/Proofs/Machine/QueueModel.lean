module
public import Proofs.Machine.TotalModel
public import Proofs.Machine.QueueWriter

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine
open Lemma.Link Lemma.Ir

structure QueueModel {M : Type} (ops : eval.machine.TotalHost M) (E : List Entry) (W : Nat)
    extends TotalModel ops E W where
  start : ∀ {state empty}, live state → eval.table.KeyTable.new = ok empty →
    ops.tableIndexBufferInst.index state ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok table => live r.2 ∧ table = empty ⦄
  mark : ∀ {state} {table out : eval.table.KeyTable} {key added},
    live state → table.entries.val.length ≤ E.length →
    table.insert key 0#usize = ok (added,out) →
    ops.tableIndexBufferInst.remember state table key 0#usize ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok value => live r.2.1 ∧ value = added ∧ r.2.2 = out ⦄
  enqueue : ∀ {state}, live state → ∀ {bound}, bound ≤ W →
    ∃ writer : QueueWriter M bound, writer.slot = ops.plantypingSlotSelfPlaceInst ∧
      writer.live state ∧ (∀ s, writer.live s → live s) ∧
      ∀ reason, writer.failed reason → blocked reason

def directTotal (E : List Entry) (W : Nat) :
    QueueModel plan.occurrences.Direct.Insts.Lemma_irEvalMachineTotalHost E W where
  live := fun _ => True
  blocked := Stopped W
  limit := id
  rules := fun _ _ _ _ => ⟨directWriter _,rfl,rfl,trivial,fun _ => trivial,False.elim⟩
  bodies := fun _ _ _ _ _ _ => ⟨directBodies _ _,⟨rfl,rfl,trivial,fun _ => trivial,False.elim⟩,rfl⟩
  values := fun _ => ⟨directReaderFor W,⟨rfl,rfl,trivial,fun _ => trivial,False.elim⟩,rfl,rfl⟩
  visit := by
    intro state active named ctx c es π heap memo root hd he all db num has rates valid work
      trail key budget env sub rep member kept inv
    obtain ⟨⟨res,h,m,t⟩,call,post⟩ := spec_imp_exists
      (run_place_on_spec named hd he all db num has valid work trail key budget env sub rep member kept inv)
    change plan.occurrences.Direct.Insts.Lemma_irEvalMachineTotalHost.visit _ _ _ _ _ _ ⦃ _ ⦄
    cases res <;> simpa [plan.occurrences.Direct.Insts.Lemma_irEvalMachineTotalHost.visit,
      call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  start := by
    intro state empty active call
    simp [
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,call]
  mark := by
    intro state table out key added active few call
    simp [
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,call,uncurry]
  enqueue := fun _ _ _ => ⟨directQueue _,rfl,trivial,fun _ _ => trivial, fun _ => False.elim⟩

end Lemma.Machine
