module
public import Proofs.Query.RequiredCutVisits
public import Proofs.Query.RequiredMachine

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
open RequiredLoop Lemma.Ir.AbsStep Lemma.Link.QueryContract Lemma.Link.QueryTop
variable {row : Usize}

/-- All accepting rounds, including cache hits, projection retries and
    copying the root keys to the result, use the same charged host. -/
theorem RequiredHost.checked_required (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {es : List Entry}
    {e : Entry} (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es)
    (hrep : c.Fits) (hδ : c.δ = δRust) (hc : CtxRep ctx heap1 c) (hwf : WfCtx ctx heap1)
    {W : eval.query.world.World} (hWc : W.ctx = requiredCtx ctx) (hWk : W.kind = .Accepting)
    (hW : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W heap1 [])
    (hways : W.ways.ways.val.length = 1) (hglob : W.global_sets.val = []) (hprev : W.prev.val = [])
    {pi : eval.outcome.Place} (hp : PlaceRep ctx.program.exprs.nodes.val heap1 pi e.place)
    {part link : Usize}
    (buffers : AcceptingStorage host m live c e.place.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    (space : 18 * (heap1.cells.val.length + requiredCost c e.place + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    eval.query.machine.try_required (eval.query.machine.RequiredBuffer.Blanket host) W heap1 pi state ⦃ r =>
      WorldEnded m live prior _root_.id (eval.query.machine.required W heap1 pi) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨E,hWS,hm,paid⟩ := accepting_start_exact hS hT he hrep hδ hc hwf hWc hWk hW hways hglob hprev
  have good := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine b.machine_required runtime items fresh (representable_none hrep) hδ E
    (accepting_visits hS hT he hrep hδ buffers links bytes _) (needs_within _ _) hWS hWk hp
    good.1 good.2 hm ?_ active pass
  omega

end Lemma.Ir.Execution
