module
public import Proofs.Plan.RankingBasics
public import Proofs.Reasons.InferenceCalls

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open plan.reports

abbrev NameQueue := alloc.vec.Vec (Usize × plan.typing.Scope)

/-- The body head is moved. Only the inherited portion of a scope needs
copies, including when several operands share their source binders. -/
theorem Checks.childScope {P : Program} {Γ : Scope} {s : plan.typing.Scope}
    (small : P.Counted) (wf : Γ.WF P) (rep : ScopeRep s Γ)
    (bl : Γ.binders.length < nodeLimit)
    (head : Option ir.syntax.Ty) (target : alloc.vec.Vec ir.syntax.Ty)
    (contents : target.val = head.toList ++ s.binders.val) :
    Checks (fun inst state => inst.child_scope state s head) ⟨s.definition,target⟩ := by
  refine Checks.fixed ?_ (fun layout => ⟨layout.copies.sizes.scope s.binders.val head,?_,?_⟩)
  · simp [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_scope,
      direct_scope_eq s head target contents]
  · refine ⟨?_,by simp⟩
    intro fits
    rw [layout.copies.sizes.scope_eq rep.2]
    apply layout.copies.scope small wf
    have cap : nodeLimit ≤ nameLimit := min_le_left _ _
    cases head <;> simp <;> omega
  · intro M host m live state prior physical here passed
    exact physical.copies.child physical.width here passed s head target contents

theorem Checks.resolution (queue : NameQueue) (item : Usize × plan.typing.Scope)
    (room : queue.val.length < Usize.max) (bound : queue.val.length < nodeLimit) :
    ∃ out, Checks (fun inst state => inst.resolution state queue item) out ∧
      out.val = queue.val ++ [item] := by
  exact Checks.enqueue queue item room bound _ InferenceLayout.pendingNames InferenceLayout.resolution
    (fun _ fits => fits.resolutionSize) (by simp) rfl (by intros; rfl) (fun physical h => physical.pendingNames queue h)
    (fun physical h => physical.pendingNames queue h)

end Lemma.Link.SC.DiscoveryWriter
