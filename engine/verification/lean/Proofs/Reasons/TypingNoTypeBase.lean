module
public import Proofs.Reasons.ScopeQueue
public import Proofs.Reasons.TypingSpecs
public import Proofs.Plan.TypingMachineMain

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- A pending sub-expression stands for an item with its path: the expression, the binders of the
scope, the definition of the scope, the path and the bit. -/
def PendRep (rp : ir.program.Program) (dl : Nat) (pd : plan.typing_reasons.Pending)
    (x : TItem × List Nat) : Prop :=
  ExprRep rp.exprs.nodes.val pd.expr.val x.1.e ∧ ScopeRep pd.scope x.1.Γ ∧
    x.1.Γ.definition = dl ∧ IndexPathRep pd.path x.2 ∧ pd.alive = x.1.alive

/-- `push_child` appends the part with the path of the parent and the index. -/
theorem push_child_spec (stack : alloc.vec.Vec plan.typing_reasons.Pending) («from» i part : Usize)
    (scope : plan.typing.Scope) (head : Option ir.syntax.Ty) (alive : Bool) (pd : plan.typing_reasons.Pending)
    (hpd : stack.val[«from».val]? = some pd) (hs : stack.val.length < Usize.max)
    (hp : pd.path.val.length < Usize.max) (made : plan.scope.direct_scope pd.scope head = ok scope) :
    ∃ (s' : alloc.vec.Vec plan.typing_reasons.Pending) (path : alloc.vec.Vec Usize),
      plan.typing_reasons.push_child SC.directReports () stack «from» i part head alive =
        ok (.Ok (),(),s') ∧ path.val = pd.path.val ++ [i] ∧
      s'.val = stack.val ++ [({ expr := part, scope, path, alive } :
          plan.typing_reasons.Pending)] := by
  obtain ⟨_,extend,path,rfl,eq⟩ := spec_imp_exists
    (SC.extended_spec pd.path.deref i (by rw [deref_val]; omega))
  let child : plan.typing_reasons.Pending := { expr := part, scope, path, alive }
  obtain ⟨v,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack child hs)
  refine ⟨v,path,?_,by rwa [deref_val] at eq,contents⟩
  simp only [plan.typing_reasons.push_child,alloc.vec.Vec.index_slice_index,
    vec_idx «from» hpd,bind_ok,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_scope,made,extend,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.pending]
  rw [push,bind_ok]

end Lemma.Link
