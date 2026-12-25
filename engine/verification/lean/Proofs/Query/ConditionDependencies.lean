module
public import Proofs.Query.ConditionSolveCall
public import Proofs.Query.ConditionScheduled
public import Proofs.Query.ConditionStraight
public import Proofs.Query.ConditionBind
public import Proofs.Bounds.GuardUnconditional

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.machine RequiredLoop QueryTable Lemma.Size WorldEnsure QueryContract QueryTop
open Lemma.plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {memo : outcome.Memo} {es : List Entry} {c : Ctx}
  {W : query.world.World} {h : heap.Heap} {π : Place} {pi : outcome.Place}

open Classical in
theorem dependencies_direct (hin : QueryInputs ctx h c memo es pi π)
    {i : Usize} {e : Entry} (get : es[i.val]? = some e) (same : e.place = π)
    (hc : W.ctx = requiredCtx ctx) (hk : W.kind = .Accepting)
    (world : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W h [])
    (ways : W.ways.ways.val.length = 1) (glob : W.global_sets.val = []) (prev : W.prev.val = []) :
    query.dependencies ctx W h memo i ⦃ r =>
      DependencyFound ctx.program.exprs.nodes.val h c π r.2.2 r.1 ⦄ := by
  obtain ⟨entry,atRoot,input⟩ := hin.at_memo get same
  obtain ⟨⟨r,A,g,⟨⟩⟩,call,answer⟩ := spec_imp_exists (accepting_call input hc hk world ways glob prev)
  cases r with
  | Err reason =>
    simp only [query.dependencies,query.machine.dependencies,vec_index_ok atRoot,call,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,bind_ok,spec_ok]
    exact ⟨answer.1,fun limit => usize_max_lt limit answer.2⟩
  | Ok pair =>
    obtain ⟨ms,id⟩ := pair
    obtain ⟨sol,made,paid⟩ := answer
    have solved := sol
    obtain ⟨_,_,_,_,last,_,_⟩ := solved
    have current := input.after_solve sol
    obtain ⟨split,check,_⟩ := spec_imp_exists
      (sol.can_split_deref (ctx := ctx) input.setup input.total input.entry)
    cases split
    case false =>
      obtain ⟨keys,out,good⟩ := direct_straight sol input.setup input.total input.entry check atRoot call
      rw [out,spec_ok]
      exact ⟨good,last.rnd.extendsWorld.heap,last.rnd.st.world.wf,last.rnd.st.world.small⟩
    obtain ⟨d,within,ps,_,rows⟩ := solution_region sol
    obtain ⟨sets,places⟩ := solution_small sol
    obtain ⟨⟨result,out,⟨⟩⟩,bindCall,built⟩ := spec_imp_exists
      (rows.direct_columns_fallible current sets)
    unfold directColumns at bindCall
    simp only [query.dependencies,query.machine.dependencies,vec_index_ok atRoot,call,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,check,↓reduceIte]
    have slice : ms.finished.deref = ms.finished.slice := Slice.ext _ _ (deref_val _)
    rw [slice]
    erw [bindCall]
    cases result with
    | Err reason =>
      simp only [uncurry,bind_ok,
        WorldId.from_err,bind_ok,spec_ok]
      refine ⟨built.1,fun limit => ?_⟩
      have cover := solved_covered input.setup input.total rows made
      have space := guard_room input.setup input.total input.entry cover paid limit
      exact Nat.not_lt_of_le (space.probes.trans space.heap) built.2
    | Ok a =>
      have active := rows.active_rows input.total places
      have grown := current.grow built.ext built.wf (built.small current.small)
      have runs : ColumnRuns d ctx out memo es := by
        intro k base seeds required initial guard masks length marks b
        exact direct_restricted_unconditional grown required initial length marks active
      have target : (es.map Entry.place)[i.val]? = some π := by simp [get,same]
      obtain ⟨ids,keys,guards,collect,good,_⟩ := direct_scheduled within grown built.columns
        built.active target (active.log_capacity input.total) runs
      simp only [uncurry,bind_ok]
      erw [guards]
      simp only [uncurry,bind_ok]
      erw [collect]
      simp only [uncurry,bind_ok,spec_ok]
      exact ⟨good,heapExtends_trans last.rnd.extendsWorld.heap built.ext,built.wf,
        built.small current.small⟩

end Lemma.Ir.Execution.Conditions
