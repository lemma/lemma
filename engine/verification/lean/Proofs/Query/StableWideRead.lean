module
public import Proofs.Query.SizeRequiredCalls

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size

open plan.occurrences.Direct.Insts

/-- Only the result and the `required` table are mutable in a dependency read. -/
theorem union_of_read (w : eval.query.world.World) (ms : eval.query.machine.Requireds)
    (qs : Slice eval.outcome.Place) :
    Post (ms.try_union_of Lemma_irEvalQueryMachineRequiredBuffer w qs ()) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w := direct_union_read ms w qs

theorem inter_of_read (w : eval.query.world.World) (ms : eval.query.machine.Requireds)
    (qs : Slice eval.outcome.Place) :
    Post (ms.try_inter_of Lemma_irEvalQueryMachineRequiredBuffer w qs ()) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w := direct_inter_read ms w qs

theorem lacking_read (w : eval.query.world.World) (ms : eval.query.machine.Requireds)
    (qs : Slice eval.outcome.Place) :
    Post (ms.try_lacking Lemma_irEvalQueryMachineRequiredBuffer w qs ()) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w :=
  post_mono (direct_lacking_read ms w qs) fun _ h => ⟨h.1,h.2.1⟩

theorem branch_set_read (w : eval.query.world.World) (ms : eval.query.machine.Requireds)
    (f : Usize) (b : ir.program.Branch) (acc : eval.query.machine.KeySet) :
    Post (ms.try_branch_set Lemma_irEvalQueryMachineRequiredBuffer w f b acc ()) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w := direct_branch_read ms w f b acc

theorem choose_set_loop_read (w : eval.query.world.World) (ms : eval.query.machine.Requireds)
    (f : Usize) (bs : Slice ir.program.Branch) (acc : eval.query.machine.KeySet) :
    Post (Ir.Execution.branchLoop Lemma_irEvalQueryMachineRequiredBuffer ms w f bs () acc none 0#usize) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w := direct_choose_loop f bs ms acc 0#usize

theorem choose_set_read (w : eval.query.world.World) (ms : eval.query.machine.Requireds)
    (f d : Usize) (bs : Slice ir.program.Branch) :
    Post (ms.try_choose_set Lemma_irEvalQueryMachineRequiredBuffer w f d bs ()) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w := direct_choose_read ms w f d bs

end Lemma.Size
