module
public import Proofs.Query.ConditionSplitHost
public import Proofs.Query.ConditionAgreementScheduled
public import Proofs.Bounds.GuardLayout

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.machine RequiredLoop QueryTable Lemma.Size PlanRoom QueryContract QueryTop
open Lemma.plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {memo : outcome.Memo} {es : List Entry} {c : Ctx}
  {W A : query.world.World} {h g : heap.Heap} {π : Place} {e : outcome.Entry}
  {ms : Requireds} {i j : Usize} {M : Type} {host : storage.Storage M}
  {m : Machine} {live : M → List Event → Prop} {state next : M}
  {word slot place flag record row stride header : Usize} {bound : Nat}
  {prior writes : List Event}

set_option maxHeartbeats 1200000 in
theorem checked_dependencies (b : RequiredHost host m live word slot place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (layout : GuardLayout host m live flag header es bound)
    (input : QueryInputs ctx h c memo es e.place π)
    (get : memo.entries.val[i.val]? = some e)
    (target : (es.map Entry.place)[i.val]? = some π)
    (hc : W.ctx = requiredCtx ctx) (hk : W.kind = .Accepting)
    (world : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W h [])
    (ways : W.ways.ways.val.length = 1) (glob : W.global_sets.val = []) (prev : W.prev.val = [])
    (space : 18 * (h.cells.val.length + requiredCost c π + 1) + 1 ≤ bound)
    (room : 64 * (h.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits)
    (paid : Passed m prior)
    (solve : SolverRun host m live W h e.place true state prior) :
    query.machine.dependencies (RequiredBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (steps.ApplicationBuffer.Blanket host) ctx W h memo i state ⦃ r =>
        WorldEnded m live prior id (query.dependencies ctx W h memo i)
          (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨⟨r,A,g,t⟩,call,events,bytes,out⟩ := spec_imp_exists solve
  rcases out with ⟨here,pass,same⟩ | ⟨reason,err,stop,_⟩
  case inr =>
    change r = .Err reason at err
    subst r
    simp only [query.machine.dependencies,vec_index_ok get,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid bytes stop rfl
  obtain ⟨⟨v,B,k,⟨⟩⟩,plain,answer⟩ := spec_imp_exists (accepting_call input hc hk world ways glob prev)
  simp only [plain,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  cases v with
  | Err => exact absurd answer.2 (usize_max_lt room)
  | Ok u =>
    obtain ⟨ms,j⟩ := u
    obtain ⟨sol,made,used⟩ := answer
    obtain ⟨split,check,_⟩ := spec_imp_exists
      (sol.can_split_deref (ctx := ctx) input.setup input.total input.entry)
    cases split
    · exact spec_mono (b.checked_straight sol input.setup input.total input.entry check get
        plain call (by omega) paid bytes here pass) (fun _ result => result.1)
    exact checked_split b runtime items layout input get target plain call sol made used check
      space room paid bytes here pass

end Lemma.Ir.Execution.Conditions
