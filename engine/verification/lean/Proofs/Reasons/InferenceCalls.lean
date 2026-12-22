module
public import Proofs.Plan.InferenceBinder

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC
namespace DiscoveryWriter

theorem observeInference {rp : ir.program.Program} {members : eval.table.KeyTable}
    {env : plan.typing.Scope} {expr : Usize} {head o : Option ir.syntax.Ty}
    (walk : PlanRoom.InputWrites (some members) rp env head expr o)
    {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} (physical : PlanRoom.TurnHost host m live layout) :
    ObservedRead host m live layout (fun inst s => inst.infer s members rp env head expr) o := by
  intro state prior here passed
  obtain ⟨events,size,result⟩ := walk.observed physical here passed
  exact ⟨events,⟨size,by simp⟩,result⟩

theorem Checks.infer {rp : ir.program.Program} {members : eval.table.KeyTable}
    {env : plan.typing.Scope} {expr : Usize} {head o : Option ir.syntax.Ty}
    (read : plan.typing.least_in (some members) rp env head expr = ok o)
    (walk : PlanRoom.InputWrites (some members) rp env head expr o) :
    Checks (fun inst s => inst.infer s members rp env head expr) o := by
  refine ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,read],walk.scheduled,?_⟩
  intro M host m live layout _ infer
  exact observeInference walk (infer rfl)

end DiscoveryWriter

end Lemma.Link.SC
