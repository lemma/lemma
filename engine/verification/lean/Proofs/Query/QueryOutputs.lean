module
public import Proofs.Query.KnownGraphHost
public import Proofs.Query.NeededGraphHost
public import Proofs.Query.PendingComplete
public import Proofs.Query.ClosureResult
public import Proofs.Query.QueryWork
public import Proofs.Query.AcceptingEntry
public import Proofs.Query.InspectionChecked
public import Proofs.Query.WorldStart

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts Closure RoomUnit QueryWorld QueryHnf

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat}

variable {nodes : List ir.program.Node} {c : Ctx} {ps : List Place}
    {W : query.world.World} {heap : heap.Heap} {cl : query.machine.Closed}

open Lemma.Size QueryContract

/-- The heap and closure allowances can be fixed before either pass runs.
The second pass retains Reach while spelling supplied keys. -/
structure OutputRoom (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (ctx : context.Ctx) (c : Ctx) (cells places : Nat) : Prop where
  units : UnitDiscovery host m live ctx c.prog
  definitions : ctx.program.definitions.val.length ≤ bound
  space : 4 * cells + 2 * places + 5 ≤ bound
  walk : reachLimit ctx cells places + cells + 1 ≤ bound
  values : c.valueCost ≤ bound

variable {ctx : context.Ctx} {cells places : Nat}

theorem OutputRoom.input (f : OutputRoom host m live bound ctx c cells places)
    (world : WorldRep nodes c (wide c) W heap ps) (eq : W.ctx = ctx) (kind : W.kind = .Widening)
    (hw : WfHeap nodes heap) (setup : Setup c c.ann) (fits : c.Fits) (precision : c.δ = δRust)
    (length : heap.cells.val.length ≤ cells) (count : cl.givens.val.length ≤ places)
    {π : Place} (closed : ClosedRep c ctx.request.values.val heap ps .Reaches π cl) :
    OutputInput host m live bound nodes c ps W heap cl := by
  subst ctx
  obtain ⟨hk,xs,-,-,-,gs,-⟩ := closed
  have space := f.space
  have walk := f.walk
  unfold reachLimit at walk
  refine ⟨world,kind,hw,setup,fits,precision,hk,fun g h => (gs g h).2,f.units,
    vEnv_of_rep world.ctx world.wfCtx fits setup.planned.hshaped, fits.2.1,f.definitions,
    by omega,by unfold reachLimit; omega,?_⟩
  exact fun k v h => le_trans (Ctx.le_values setup.intake.finite ReqVal.cost h) f.values

theorem OutputStorage.pending_graph (b : OutputStorage host m live bound)
    (f : OutputRoom host m live bound ctx c cells places)
    (hw : WfHeap nodes heap) (length : heap.cells.val.length ≤ cells)
    (count : cl.givens.val.length ≤ places) {visited : Place → Prop}
    {original : query.machine.Closed}
    (closed : ClosedOver c ctx.request.values.val heap ps .Pending visited original)
    (kind : cl.closure = original.closure)
    (subset : ∀ g ∈ cl.givens.val, g ∈ original.givens.val)
    (here : live state prior) (paid : Passed m prior) :
    try_needed_graph (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      heap cl state ⦃ r => WorldEnded m live prior id
        (do let ans ← eval.query.graph.needed_graph heap cl; ok (ans,())) (r.1,(),r.2) ⦄ := by
  obtain ⟨hk,xs,-,-,-,gs,-⟩ := closed
  have size := f.space
  have bytes := b.cells
  refine b.graph.needed_graph b.cache (by omega) b.prune hw cl (kind.trans hk) ?_ (by omega) here paid
  intro g h
  obtain ⟨Φ,l,fb,-,-,path,-⟩ := (gs g (subset g h)).2
  exact ⟨_,path⟩

end Lemma.Ir.Execution
