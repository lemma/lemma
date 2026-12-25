module
public import Proofs.Bounds.GuardSolution
public import Proofs.Query.PendingSelect

/-! A charged solver either refuses an allocation or provides a
solution with a paid outside row. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open PlanRoom Lemma.eval RequiredLoop QueryTable Lemma.Size WorldEnsure QueryContract QueryTop
open Lemma.plan.occurrences.Direct.Insts

variable {c : Ctx} {W : query.world.World} {h : heap.Heap} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event}

theorem checked_storage {ctx : context.Ctx} {memo : outcome.Memo} {es : List Entry}
    {pi : outcome.Place} (hin : QueryInputs ctx h c memo es pi π)
    (hc : W.ctx = requiredCtx ctx) (hk : W.kind = .Accepting)
    (world : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W h [])
    (ways : W.ways.ways.val.length = 1) (glob : W.global_sets.val = []) (prev : W.prev.val = [])
    (room : 64 * (h.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits)
    (run : SolverRun host m live W h pi true state prior) :
    query.machine.try_solve (query.machine.RequiredBuffer.Blanket host) W h pi true state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          ∃ u, r.1 = .Ok u ∧
            Solution ⟨W,h,[]⟩ true ctx.program.exprs.nodes.val c (some c.rowDepth) π r.2.1 r.2.2.1 u ∧
            FinishedMade ctx.program.exprs.nodes.val c (some c.rowDepth) π.frame.start r.2.1 r.2.2.1 u.1 ∧
            r.2.2.1.cells.val.length + (u.1.sets.val.length + 1) ≤ h.cells.val.length + requiredCost c π) ∨
         (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
          ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false)) ⦄ := by
  refine spec_mono run ?_
  rintro r ⟨writes,fits,out⟩
  refine ⟨writes,fits,?_⟩
  rcases out with ⟨here,pass,direct⟩ | ⟨reason,err,stop,rfl,denied⟩
  · refine .inl ⟨here,pass,?_⟩
    refine Post.out (Q := fun q => ∃ u, q.1 = .Ok u ∧
      Solution ⟨W,h,[]⟩ true ctx.program.exprs.nodes.val c (some c.rowDepth) π q.2.1 q.2.2 u ∧
      FinishedMade ctx.program.exprs.nodes.val c (some c.rowDepth) π.frame.start q.2.1 q.2.2 u.1 ∧
      q.2.2.cells.val.length + (u.1.sets.val.length + 1) ≤ h.cells.val.length + requiredCost c π) ?_ direct
    refine post_bind (accepting_storage hin hc hk world ways glob prev) ?_
    rintro ⟨a,t,g,⟨⟩⟩ ⟨err,done⟩
    refine post_ok.mpr ?_
    cases a with
    | Ok u => exact ⟨u,rfl,done u rfl⟩
    | Err s => exact absurd err (usize_max_lt room)
  · exact .inr ⟨err,stop,denied⟩

end Lemma.Ir.Execution.Conditions
