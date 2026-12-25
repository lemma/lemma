module
public import Proofs.Query.ConditionDependencies
public import Proofs.Query.ConditionAgreementScheduled
public import Proofs.Bounds.GuardLayout

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.machine RequiredLoop QueryTable Lemma.Size PlanRoom QueryContract
open Lemma.plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {memo : outcome.Memo} {es : List Entry} {c : Ctx}
  {W A : query.world.World} {h g : heap.Heap} {π : Place} {e : outcome.Entry}
  {ms : Requireds} {i j : Usize} {M : Type} {host : storage.Storage M}
  {m : Machine} {live : M → List Event → Prop} {state next : M}
  {word slot place flag record row stride header : Usize} {bound : Nat}
  {prior writes : List Event}

set_option maxHeartbeats 1200000 in
theorem checked_split (b : RequiredHost host m live word slot place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (layout : GuardLayout host m live flag header es bound)
    (input : QueryInputs ctx h c memo es e.place π)
    (get : memo.entries.val[i.val]? = some e)
    (target : (es.map Entry.place)[i.val]? = some π)
    (run : try_solve Lemma_irEvalQueryMachineRequiredBuffer W h e.place true () =
      ok (.Ok (ms,j),A,g,()))
    (checked : try_solve (RequiredBuffer.Blanket host) W h e.place true state =
      ok (.Ok (ms,j),A,g,next))
    (sol : Solution ⟨W,h,[]⟩ true ctx.program.exprs.nodes.val c (some c.rowDepth) π A g (ms,j))
    (made : FinishedMade ctx.program.exprs.nodes.val c (some c.rowDepth) π.frame.start A g ms)
    (used : g.cells.val.length + (ms.sets.val.length + 1) ≤ h.cells.val.length + requiredCost c π)
    (on : can_split ctx A.table.places.deref ms.made.deref = ok true)
    (space : 18 * (h.cells.val.length + requiredCost c π + 1) + 1 ≤ bound)
    (room : 64 * (h.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits)
    (paid : Passed m prior) (fit : Addressable m.bits writes)
    (here : live next (prior ++ writes)) (pass : Passed m (prior ++ writes)) :
    query.machine.dependencies (RequiredBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (steps.ApplicationBuffer.Blanket host) ctx W h memo i state ⦃ r =>
        WorldEnded m live prior id (query.dependencies ctx W h memo i)
          (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨d,within,ps,_,rows⟩ := solution_region sol
  have current := input.after_solve sol
  have limit := guard_room input.setup input.total input.entry
    (solved_covered input.setup input.total rows made) used room
  have budget := layout.bindBudget b runtime items current space limit
  have scratch := layout.scratch b space
  have ready := limit.ready b.records.merge layout.rows layout.bits b.records.width scratch
  obtain ⟨⟨r,out,s⟩,call,events,bytes,result⟩ := spec_imp_exists
    (rows.checked_columns current (solution_small sol).1 (limit.probes.trans limit.heap)
      budget limit.probes here pass)
  have slice : ms.finished.deref = ms.finished.slice := Slice.ext _ _ (deref_val _)
  unfold query.machine.dependencies
  simp only [vec_index_ok get,checked,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    on,↓reduceIte,slice]
  erw [call]
  rcases result with ⟨active,passed,direct,a,okA,built⟩ | ⟨err,denied⟩
  case inr =>
    change r = .Err .Refused at err
    subst r
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact (WorldEnded.stopped pass bytes denied rfl).prepend fit paid
  change r = .Ok a at okA
  subst r
  have grown := current.grow built.ext built.wf (built.small current.small)
  obtain ⟨⟨r,g',t⟩,scan,eq,more,size,status⟩ := spec_imp_exists
    (guard_storage grown built.columns built.active ready.cost (le_max_left _ _)
      ready.room active passed)
  change g' = out at eq
  subst g'
  simp only [uncurry,bind_ok]
  erw [scan]
  rcases status with ⟨liveT,passT,ids,okIds,picked⟩ | ⟨err,denied⟩
  case inr =>
    change r = .Err .Refused at err
    subst r
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ((WorldEnded.stopped passed size denied rfl).prepend bytes pass).prepend fit paid
  change r = .Ok ids at okIds
  subst r
  obtain ⟨⟨result,z,u⟩,collect,answer⟩ := spec_imp_exists
    (limit.collect_selected built.cells within grown built.columns target picked b.records.merge
      layout.rows layout.bits b.records.width scratch liveT passT)
  simp only [uncurry,bind_ok]
  erw [collect]
  simp only [uncurry,bind_ok,spec_ok]
  have activeRows := rows.active_rows input.total (solution_small sol).2
  have runs : ColumnRuns d ctx out memo es := by
    intro k base seeds required initial guard masks length marks choice
    exact direct_restricted_unconditional grown required initial length marks activeRows
  obtain ⟨gs,keys,guards,output,_,ordered⟩ := direct_scheduled within grown built.columns
    built.active target (activeRows.log_capacity input.total) runs
  have plain : query.dependencies ctx W h memo i = ok (.Ok keys,A,out) := by
    unfold directColumns at direct
    simp only [query.dependencies,query.machine.dependencies,vec_index_ok get,run,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,on,↓reduceIte,slice]
    erw [direct]
    simp only [uncurry,bind_ok]
    erw [guards]
    simp only [uncurry,bind_ok]
    erw [output]
    simp only [uncurry,bind_ok]
  obtain ⟨eq,extra,cost,status⟩ := answer
  change z = out at eq
  subst z
  apply WorldEnded.prepend _ fit paid
  apply WorldEnded.prepend _ bytes pass
  apply WorldEnded.prepend _ size passed
  rcases status with ⟨okU,passU,key,done,_,order⟩ | ⟨err,denied⟩
  · change result = .Ok key at done
    subst result
    exact WorldEnded.granted cost okU passU (by rw [plain,ordered.unique order])
  · exact WorldEnded.stopped passT cost denied err

end Lemma.Ir.Execution.Conditions
