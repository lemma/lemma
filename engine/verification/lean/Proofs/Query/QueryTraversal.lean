module
public import Proofs.Query.QueryOutputs

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop
open AbsStep

variable {stride : Usize} {U : Nat}

/-- Both closures return the physical world and its remaining allowance.
A table carried into Reaches is charged once, at its actual size. -/
structure QueryStage (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx)
    (S : Start) (P : Nat) (rt : Rate) (fee U cells : Nat)
    (pi : eval.outcome.Place) (π : Place) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop where
  rest : Rest C ctx nodes c S W heap ps
  same : W.ctx = ctx
  kind : W.kind = .Widening
  keyed : Keyed c W
  place : PlaceRep nodes heap pi π
  size : owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps ≤ cells

variable {cells : Nat} {e : Entry} {es : List Entry}

theorem QueryStage.advance
    (start : QueryStage C ctx nodes c S P rt fee U cells pi π W heap ps)
    {w : eval.query.world.World} {h : eval.heap.Heap} {ps1 ps2 : List Place} {k : Nat}
    (step : CloseCalls.WStep nodes c W heap ps w h ps1)
    (goes : Goes C ctx nodes c S P rt (fee + walkAdds C U) (readsAdds C U) k W heap ps w h ps2) :
    QueryStage C ctx nodes c S P rt fee U (cells + k) pi π w h ps1 := by
  obtain rfl := places_unique goes.rest.rep.table step.rep.table
  exact ⟨goes.rest,step.ctx.trans start.same,step.kind.trans start.kind,goes.keyed start.keyed,
    heapExtends_place step.heap start.place,goes.size.trans (Nat.add_le_add_right start.size _)⟩

theorem QueryStage.length
    (start : QueryStage C ctx nodes c S P rt fee U cells pi π W heap ps) :
    heap.cells.val.length ≤ cells :=
  le_trans (by unfold held; omega) ((held_le_owes W heap ps).trans start.size)

abbrev ClosureReturn := core.result.Result query.machine.Closed storage.Stop ×
  eval.query.world.World × eval.heap.Heap

def Traversed (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (fee U cells : Nat) (pi : eval.outcome.Place) (π : Place)
    (k : query.machine.Closure) (visited : Place → Prop) (direct : Result ClosureReturn)
    (r : core.result.Result query.machine.Closed storage.Stop ×
      eval.query.world.World × eval.heap.Heap × M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      direct = ok (r.1,r.2.1,r.2.2.1) ∧
      ∃ cl ps, r.1 = .Ok cl ∧ cl.givens.val.length ≤ P ∧
        QueryStage C ctx nodes c S P rt fee U cells pi π r.2.1 r.2.2.1 ps ∧
        WfHeap nodes r.2.2.1 ∧ ClosedOver c ctx.request.values.val r.2.2.1 ps k visited cl) ∨
     (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
       ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
         m.grants (prior ++ before) bytes = false))

abbrev PendingReturn := core.result.Result
  (query.machine.Closed × Option query.machine.Requireds) storage.Stop ×
  eval.query.world.World × eval.heap.Heap

/-- Pending traversal retains the solver and the extension of the input
world. The next stage can use the original memo at the returned heap. -/
def PendingTraversed (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (fee U cells : Nat) (pi : eval.outcome.Place) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (direct : Result PendingReturn)
    (r : core.result.Result (query.machine.Closed × Option query.machine.Requireds) storage.Stop ×
      eval.query.world.World × eval.heap.Heap × M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      direct = ok (r.1,r.2.1,r.2.2.1) ∧
      ∃ result qs, r.1 = .Ok result ∧ result.1.givens.val.length ≤ P ∧
        QueryStage C ctx nodes c S P rt fee U cells pi π r.2.1 r.2.2.1 qs ∧
        WfHeap nodes r.2.2.1 ∧ ClosedOver c ctx.request.values.val r.2.2.1 qs .Pending
          (Visited c π) result.1 ∧ CloseCalls.WStep nodes c W heap ps r.2.1 r.2.2.1 qs ∧
        Retained nodes c π r.2.1 r.2.2.1 qs result.2 ∧
        ∀ ms, result.2 = some ms → ms.made.val.length ≤ P) ∨
     (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
       ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
         m.grants (prior ++ before) bytes = false))

theorem ClosureHost.traverse_pending
    (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (start : QueryStage C ctx nodes c S P rt fee U cells pi e.place W heap ps)
    (total : TotalLaw c es) (root : e ∈ es) (hm : Late.MadeP (wide c) c.ann S e.place)
    (ready : WideReady C ctx nodes c S P)
    {keySize : Usize} (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (parts : NodesWithin nodes c.prog needLen bound)
    (room : cells + pendingCost c e.place P C.insts ≤ stepRoom)
    (space : 18 * (cells + pendingCost c e.place P C.insts +
      unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    query.machine.try_viable_pending (query.machine.ClosureBuffer.Blanket host)
      (query.machine.RequiredBuffer.Blanket host) W heap pi state ⦃ r =>
      PendingTraversed m live prior C ctx nodes c S P rt fee U (cells + pendingCost c e.place P C.insts)
        pi e.place W heap ps (query.machine.viable_pending W heap pi) r ⦄ := by
  have size := start.size
  refine spec_mono (b.checked_pending hU V calls globals start.rest start.kind start.keyed
    total root start.place hm ready keys bytes fresh parts (by omega) (by omega) active pass) ?_
  rintro ⟨res,t,g,next⟩ ⟨writes,fit,ans⟩
  refine ⟨writes,fit,?_⟩
  rcases ans with ⟨here,paid,direct,cl,ps1,eq,count,step,closed,retained⟩ | refusal
  case inr => exact .inr refusal
  have work := (pending_goes_made total root hU V ready start.rest start.kind start.keyed
    start.place hm).out direct
  obtain ⟨made,-,ps2,goes⟩ := work.2 cl eq
  rw [start.same] at closed
  exact .inl ⟨here,paid,direct,cl,ps1,eq,count,start.advance step goes,step.wf,closed,step,retained,made⟩

theorem ClosureHost.traverse_reaches
    (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (start : QueryStage C ctx nodes c S P rt fee U cells pi e.place W heap ps)
    (total : TotalLaw c es) (root : e ∈ es) (hm : Late.MadeP (wide c) c.ann S e.place)
    (room : cells + closeAdds P ≤ stepRoom)
    (space : 18 * (cells + closeAdds P + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    query.machine.try_close (query.machine.ClosureBuffer.Blanket host) W heap pi .Reaches state ⦃ r =>
      Traversed m live prior C ctx nodes c S P rt fee U (cells + closeAdds P)
        pi e.place .Reaches (Closes (c.widening c.ann) e.place .Reaches)
        (query.machine.close W heap pi .Reaches) r ⦄ := by
  have size := start.size
  refine spec_mono (b.close_result hU V calls globals start.rest start.kind start.keyed
    total root start.place hm .Reaches (by omega) (by omega) active pass) ?_
  rintro ⟨res,t,g,next⟩ ⟨writes,fit,ans⟩
  refine ⟨writes,fit,?_⟩
  rcases ans with ⟨here,paid,direct,cl,ps1,eq,count,step,closed⟩ | refusal
  case inr => exact .inr refusal
  have work := (close_goes hU V start.rest start.kind start.keyed
    start.place hm .Reaches).out direct
  obtain ⟨-,ps2,goes⟩ := work.2 cl eq
  rw [start.same] at closed
  exact .inl ⟨here,paid,direct,cl,ps1,eq,count,start.advance step goes,step.wf,closed⟩

end Lemma.Ir.Execution
