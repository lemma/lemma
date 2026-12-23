module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.GatherWrites
public import Proofs.Query.DirectListOps

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.Link.QueryTable

def blankViolation (top : Bool) : Result query.table.Rep :=
  if top then Lemma.Link.QueryLists.directTop else Lemma.Link.QueryLists.directFinal

theorem direct_violation (top : Bool) :
    lists.violation_rep directIds top () = (do
      let r ← blankViolation top
      ok (.Ok r,())) := by
  cases top <;> simp only [lists.violation_rep,direct_empty_parts,blankViolation,
    Lemma.Link.QueryLists.directTop,Lemma.Link.QueryLists.directFinal,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte]

end Lemma.Link.QueryLists

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.eval.query.astep QueryTable QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize}

/-- Even an empty violation payload creates three independent indexes. -/
theorem MergeHost.violation_checked (b : MergeHost host m live word entry)
    (top : Bool) (width : m.bits = Usize.numBits) (here : live state prior)
    (paid : Passed m prior) (start : 16 * 8 < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, lists.violation_rep (table.IndexBuffer.Blanket host) top state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ blankViolation top = ok dst) ∨
      ∃ reason, lists.violation_rep (table.IndexBuffer.Blanket host) top state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,cost,t,result⟩ := b.empty_parts_checked width here paid
  refine ⟨xs,cost.layout (by omega) start,t,?_⟩
  rcases result with ⟨p,call,active,grants,direct⟩ | ⟨reason,call,stop⟩
  · cases top <;> simp [lists.violation_rep,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      active,grants,blankViolation,Lemma.Link.QueryLists.directTop,Lemma.Link.QueryLists.directFinal,direct]
  · refine .inr ⟨reason,?_,stop⟩
    simp [lists.violation_rep,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution
