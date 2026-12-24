module
public import Proofs.Query.QueryStart
public import Proofs.Query.QueryPipeline
public import Proofs.Query.GlobalVisitBudget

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

open QueryContract QueryTop

open QueryGraph

theorem OutputRoom.of_input {memo : outcome.Memo} {es : List Entry}
    (hin : QueryInputs ctx heap c memo es pi π)
    (units : UnitDiscovery host m live ctx c.prog)
    {cells : Nat} (fits : cells ≤ heap.cells.val.length + queryCost c π)
    (space : 18 * (heap.cells.val.length + queryCost c π + 1) + 1 ≤ bound) :
    OutputRoom host m live bound ctx c cells ((c.widening c.ann).places c.ann π.frame.start) := by
  have hctx := hin.rep
  have hwf := hin.wf
  have hD : ctx.program.definitions.val.length = c.prog.definitions.length := hctx.1.1.length_eq
  have hM := members_le hctx.1 hwf.2.2.2.2
  have hA := apps_le (A := c.ann) hctx.1 hwf.2.2.2.2 (Encode.partsBelow_of_wf hwf.1.1)
  have hX := Nat.mul_le_mul_right (c.prog.definitions.length + 1)
    (Nat.mul_le_mul_left 3 (Nat.add_le_add hM hA))
  unfold queryCost traversalCost at space fits
  dsimp only at space fits
  refine ⟨units,by omega,by omega,?_,by omega⟩
  unfold reachLimit
  rw [hD]
  omega

noncomputable def queryReserve (c : Ctx) (π : Place) : Nat :=
  let C := capsOf c (c.widening c.ann) π.frame.start
  unitAdds C (walkAdds C (c.prog.unitWork c.ann))

set_option maxHeartbeats 1300000 in
theorem ClosureHost.query_entry
    (b : ClosureHost host m live word entry place flag record row stride bound)
    (out : OutputStorage host m live bound)
    {way dense keySize : Usize} (slots : SlotsAt query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1)) (entries : FreshHost outcome.Entry host m live dense)
    (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {es : List Entry} {memo : outcome.Memo}
    (hin : QueryInputs ctx heap c memo es pi π) (memoSize : es.length ≤ bound)
    (units : UnitDiscovery host m live ctx c.prog)
    (calls : VisitCalls host m live (capsOf c (c.widening c.ann) π.frame.start) ctx
      ctx.program.exprs.nodes.val c π.frame.start ((c.widening c.ann).places c.ann π.frame.start)
      (queryRate c π.frame.start) bound)
    (globals : ClosureGlobals host m live (capsOf c (c.widening c.ann) π.frame.start) ctx
      ctx.program.exprs.nodes.val c π.frame.start ((c.widening c.ann).places c.ann π.frame.start)
      (queryRate c π.frame.start) 1 (c.prog.unitWork c.ann) bound)
    (parts : 2 + 2 * c.prog.mostParts ≤ bound)
    (room : 64 * (heap.cells.val.length + queryCost c π) < 2 ^ Usize.numBits)
    (space : 18 * (heap.cells.val.length + queryCost c π + queryReserve c π + 1) + 1 ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_query host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.query ctx heap memo pi) r ⦄ := by
  obtain ⟨e,he,rfl⟩ := hin.entry
  obtain ⟨index,W,found,atTarget,init,start,V,hU,hm,ready,fit⟩ := query_start hin room
  have enough := usize_max_lt room
  unfold Full at enough
  unfold queryReserve at space
  dsimp only at space
  have buffers := OutputRoom.of_input (bound := bound) hin units fit (by omega)
  have edges := query_edge_limit c e.place.frame.start heap.cells.val.length
  refine b.pipeline out slots wayBytes entries keys bytes fresh found atTarget hin rfl memoSize
    (edges.trans (by omega))
    (Lemma.Machine.run_room_ok hin.rep hin.representable) init hU V calls globals start
    hin.total he hm ready ?_ (by omega) (by omega) buffers active paid
  exact fun i n x hn hx hp => (needs_within _ _ i n x hn hx hp).trans parts

end Lemma.Ir.Execution
