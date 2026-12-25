module
public import Proofs.Query.WorldStart
public import Proofs.Query.RequiredComplete

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTop eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride : Usize}
    {bound : Nat} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : outcome.Memo} {pi : outcome.Place}

open Lemma.Size QueryContract RequiredLoop

private theorem accepting_world
    {c : Ctx} {es : List Entry} {π : Place} (hin : QueryInputs ctx heap c memo es pi π)
    : ∃ (i : Usize) (w : eval.query.world.World), outcome.Memo.index_of memo pi = ok (some i) ∧
        World.new (requiredCtx ctx) .Accepting = ok w ∧
        w.ctx = requiredCtx ctx ∧ w.kind = .Accepting ∧
        WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) w heap [] ∧
        w.ways.ways.val.length = 1 ∧ w.global_sets.val = [] ∧ w.prev.val = [] := by
  obtain ⟨e,he,rfl⟩ := hin.entry
  obtain ⟨o,found,matchEntry⟩ := spec_imp_exists
    (Lemma.Machine.index_of_spec hin.wf.1.1 hin.wf.2.2.1 hin.memo hin.place)
  obtain ⟨i,rfl⟩ : ∃ i, o = some i := by
    cases o with
    | none => exact absurd rfl (matchEntry.1.mp rfl e he)
    | some i => exact ⟨i,rfl⟩
  have hc : CtxRep (requiredCtx ctx) heap (bare c) :=
    ⟨hin.rep.1, hin.rep.2.1, emptyRequest_rep heap, hin.rep.2.2.2⟩
  have hw : WfCtx (requiredCtx ctx) heap :=
    ⟨hin.wf.1, hin.wf.2.1, hin.wf.2.2.1, emptyRequest_wf heap, hin.wf.2.2.2.2⟩
  obtain ⟨w,init,hctx,hkind,rep⟩ := spec_imp_exists
    (world_new_proof (ctx := requiredCtx ctx) (heap := heap) (c := c) .Accepting
      hc hw hin.small (fun _ => by simp [requiredCtx, emptyRequest, alloc.vec.Vec.new]))
  obtain ⟨ways,globals,prev,_⟩ := Post.out (world_new_held .Accepting) init
  exact ⟨i,w,found,init,hctx,hkind,rep,ways,globals,prev⟩

open QueryTable WorldEnsure WorldStorage QuerySearch

/-- At the memo root, the charged accepting solver matches the direct solver
    on the result, world and heap, or reports an actual allocation refusal. -/
theorem RequiredHost.accepting_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {c : Ctx} {es : List Entry} {π : Place} (hin : QueryInputs ctx heap c memo es pi π)
    {slot part link : Usize}
    (buffers : AcceptingStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    (space : 18 * (heap.cells.val.length + requiredCost c π + 1) + 1 ≤ bound)
    : ∃ (i : Usize) (w : eval.query.world.World), outcome.Memo.index_of memo pi = ok (some i) ∧
        World.new (requiredCtx ctx) .Accepting = ok w ∧
        w.ctx = requiredCtx ctx ∧ w.kind = .Accepting ∧
        WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) w heap [] ∧
        w.ways.ways.val.length = 1 ∧ w.global_sets.val = [] ∧ w.prev.val = [] ∧
        ∀ {s history}, live s history → Passed m history →
          SolverRun host m live w heap pi true s history := by
  obtain ⟨i,w,found,init,hctx,hkind,rep,ways,globals,prev⟩ := accepting_world hin
  refine ⟨i,w,found,init,hctx,hkind,rep,ways,globals,prev,?_⟩
  intro s history here pass
  obtain ⟨e,he,rfl⟩ := hin.entry
  obtain ⟨E,hWS,hm,paid⟩ := accepting_start_exact hin.setup hin.total he hin.representable
    hin.precision hin.rep hin.wf hctx hkind rep ways globals prev
  have good := CleanEntry.entry_round hin.setup hin.total (O := fun _ _ => False)
    (E := fun _ _ => False) he
  refine b.cut_solve runtime items fresh (representable_none hin.representable) hin.precision E
    (accepting_visits hin.setup hin.total he hin.representable hin.precision buffers links bytes _)
    (needs_within _ _) hWS (fun _ => hkind) hin.place good.1 good.2 hm ?_ here pass
  omega

/-- An actual memo entry determines a direct accepting world. Its checked
    solver works from any valid history, including the world's own reservations. -/
theorem RequiredHost.accepting_entry (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {c : Ctx} {es : List Entry} {π : Place} (hin : QueryInputs ctx heap c memo es pi π)
    {slot part link : Usize}
    (buffers : AcceptingStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    (space : 18 * (heap.cells.val.length + requiredCost c π + 1) + 1 ≤ bound)
    : ∃ (i : Usize) (w : eval.query.world.World), outcome.Memo.index_of memo pi = ok (some i) ∧
        World.new (requiredCtx ctx) .Accepting = ok w ∧
        ∀ {s history}, live s history → Passed m history →
        query.machine.try_required (query.machine.RequiredBuffer.Blanket host) w heap pi s ⦃ r =>
          WorldEnded m live history id (query.machine.required w heap pi)
            (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨i,w,found,init,hctx,hkind,rep,ways,globals,prev⟩ := accepting_world hin
  obtain ⟨e,he,rfl⟩ := hin.entry
  refine ⟨i,w,found,init,?_⟩
  intro s history here pass
  exact b.checked_required runtime items fresh hin.setup hin.total he hin.representable
    hin.precision hin.rep hin.wf hctx hkind rep ways globals prev hin.place buffers links
    bytes space here pass

end Lemma.Ir.Execution
