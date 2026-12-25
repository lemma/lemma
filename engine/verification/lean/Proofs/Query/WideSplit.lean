module
public import Proofs.Query.WideSplitRegion
public import Proofs.Query.ConditionKey
public import Proofs.Query.StableReceivers
public import Proofs.Query.StableWideShrink

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {π g : Place} {F : Place → Prop}
  {A : Annotations} {r : GuardResult}

theorem WideSplit.mono (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (block : WideSplit c A g r π) : WideSplit t A g r π := by
  unfold WideSplit
  rw [ext.1]
  exact SplitBlocked.map block
    (fun _ blocked can => blocked (WideCan.shrinks setup valid ext can))

/-- The structural split can be reused on any dependency closure whose
widening receivers are covered by the accepting analysis. -/
theorem WideSplit.of_accepting (setup : Setup c A) (inside : F π)
    (closed : ∀ {p q}, F p → RequiredRule.Needs c (WideReceiver c A) p q → F q)
    (receivers : ∀ {Φ e l ds ty j}, F ⟨Φ,.project e l ds ty⟩ →
      WideReceiver c A ⟨Φ,e⟩ j → c.MayInst A ⟨Φ,e⟩ j)
    (block : SplitRequired (c.accepting A).ctx A g r π []) :
    WideSplit c A g r π := by
  have required := SplitBlocked.of_required setup (SplitRequired.accepting.mp block)
  refine required.transport inside closed ?_
  intro y active seed can
  exact (ReportedRequired.empty_iff setup).mp seed ((canValue_accepting_ctx c A y).mpr
    (CanValueFor.transfer can rfl active closed receivers))

/-- Without projections the empty key and widening seeds coincide
throughout the closure, including all named rules and singleton arms. -/
theorem WideSplit.plain_iff (setup : Setup c A) (inside : F π)
    (closed : ∀ {p q}, F p → RequiredRule.Needs c (WideReceiver c A) p q → F q)
    (plain : ∀ {Φ e l ds ty}, ¬ F ⟨Φ,.project e l ds ty⟩) :
    WideSplit c A g r π ↔ SplitRequired (c.accepting A).ctx A g r π [] := by
  refine ⟨fun block => ?_,of_accepting setup inside closed (fun project _ => (plain project).elim)⟩
  apply SplitRequired.accepting.mpr
  apply SplitBlocked.to_required
  refine SplitBlocked.transport block inside closed ?_
  intro y active seed
  apply (ReportedRequired.empty_iff setup).mpr
  intro can
  exact seed ((canValue_without_projections active closed plain).mpr
    ((canValue_accepting_ctx c A y).mp can))

end Lemma.Ir
