module
public import Proofs.Query.DirectDispatch

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable Lemma.Link.QueryAStep

variable (ctx : context.Ctx) (h : heap.Heap) (rr : ReadReps) (p : outcome.Place)
  (more : alloc.vec.Vec outcome.Place)

set_option maxHeartbeats 1300000 in
/-- The public call specializes the checked dispatcher to a granting host.
    Suspension and ordered extra operands are part of the equality. -/
theorem dispatch_eq : abstract_step ctx h rr p more = stepView ctx h rr p more := by
  unfold abstract_step stepView try_abstract_step
  rw [Std.bind_assoc]
  congr 1
  funext b
  cases b
  case true =>
    simp only [↓reduceIte,direct_gather,lists.allocated,Std.bind_assoc,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [Std.bind_assoc]
  congr 1
  funext n
  rw [Std.bind_assoc]
  generalize eq : try_fold_operands _ ctx h p n () = result
  cases result with
  | div => simp only [Std.bind_div]
  | vis ev k =>
    cases ev with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]
  | ret a =>
    rcases a with ⟨r,⟨⟩⟩
    cases r with
    | Err reason => exact (operands_granted ctx h p n reason eq).elim
    | Ok value =>
      simp only [Std.uncurry_apply_pair,bind_ok,lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
      cases value
      case some =>
        cases n <;> simp only [directFold,Std.bind_assoc,uncurry,bind_ok]
      cases n <;> simp only [nodeAnswer,plainAnswer,searchAnswer,junctionAnswer,
        projectAnswer,directEnd,directBody,directKeyed,directLookup,directMember,
        direct_search,Std.bind_assoc,uncurry,bind_ok,lift]
      all_goals repeat' first | (congr 1; funext a) | (split <;>
        simp_all only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch])

      all_goals first | rfl | (rw [direct_merge]; simp only [Std.bind_assoc,uncurry,bind_ok])

end Lemma.Link.QueryLists
