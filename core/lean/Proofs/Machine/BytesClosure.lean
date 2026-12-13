module
public import Proofs.Machine.BytesPlanShared
public import Proofs.Machine.BytesPassHistory
public import Proofs.Machine.BytesKeyWalk
public import Proofs.Machine.BytesGlobalMemo
public import Proofs.Machine.BytesGraphBuild
public import Proofs.Query.GraphSize
public import Proofs.Query.QueryClose

/-! The two closure loops and their results before graph construction. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Closure
open Lemma.Link.QueryMust Lemma.Link.QueryClose Lemma.Link.QueryTop Lemma.Link.QueryWorld

namespace Lemma.Machine

structure ClosedBytes (cl : eval.query.machine.Closed) : Prop where
  limits : GlobalBytes.CloseLimits cl
  contexts : VecFits cl.contexts.val.length bContext
  places : VecFits cl.places.val.length bIdSet
  members : ∀ s ∈ cl.places.val, SetRoom s
  edges : VecFits cl.edges.val.length bEdge
  givens : VecFits cl.givens.val.length bGivenAt

structure ClosureBytes (M : eval.query.machine.Machine) : Prop where
  out : ClosedBytes M.out
  nodes : IndexRoom M.nodes
  classes : IndexRoom M.classes
  edgeIndex : IndexRoom M.edge_index
  work : VecFits M.work.val.length pairBytes

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- At every loop invariant, the pending work as well as the persistent
closure. The sets at each node contain distinct ids in the physical table. -/
theorem closureBytes {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (repr : c.Representable)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (plan : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap) :
    WorldBytes W heap ∧ ClosureBytes M ∧
      ∀ cl, ClosedRep ctx.request.values.val heap ps cl a → ClosedBytes cl := by
  have edges := close_edges_query hs ht he inv
  have counts : CloseCounts c.prog A L.rows (c.widening A L) e.place T M a :=
    ⟨visitOrigin_card hs ht he inv.world.run, closeInvL_entries hs ht he inv, edges⟩
  have ns := closeInvL_nodes inv counts (RoomCount.run_roots_query hs ht he inv.world.run).2.2.2
  have gs := closeCounts_givens inv counts
  have work := closeCounts_work inv counts
  obtain ⟨n,g,d,-⟩ := RoomCount.close_terms_lt hs.planned.hroom
  have world := worldBytes inv.world hn repr plan
  have pc := (world_counts inv.world).2.1
  have bytes := (RoomCount.queryRoom_terms Λ.P Λ.A Λ.N).2.2.1.trans plan
  unfold roomCap bRecord at bytes
  have small : ps.length ≤ 2 ^ 56 := by omega
  have nm : a.nodes ≤ 2 ^ 56 := by omega
  have em : M.out.edges.val.length ≤ 2 ^ 56 := by omega
  have members (cl) (rep : ClosedRep ctx.request.values.val heap ps cl a) :
      ∀ s ∈ cl.places.val, SetRoom s := by
    intro s mem
    obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
    obtain ⟨xs,rep,ids⟩ := rep.places i s hi
    apply setRoom_of_count rep
    rw [← rep.1, List.length_map]
    apply QueryAStep.idSet_len_le rep
    intro j hj
    obtain ⟨π,-,hp⟩ := QuerySearch.forall₂_mem_left ids hj
    exact (List.getElem?_eq_some_iff.mp hp).1.trans_le small
  obtain ⟨D,dc,covered⟩ := closeInvL_metDc inv counts.canon
  obtain ⟨entries,cap,assigned⟩ := counts.ents
  have total := RoomCount.pcount_le_meets inv.mach inv.world.wf inv.world.rep.table.2.1
    dc covered entries cap assigned inv.nodeBases
  have result (cl) (rep : ClosedRep ctx.request.values.val heap ps cl a) : ClosedBytes cl := by
    have met : (cl.places.val.map fun s => s.items.val.length).sum = pcount a := by
      unfold pcount
      rw [← rep.placesLen]
      refine sum_map_range _ _ _ fun i s atI => ?_
      obtain ⟨xs,set,ids⟩ := rep.places i s atI
      rw [← ids.length_eq, QueryTable.idSetRep_length set]
    refine ⟨⟨?_,?_,?_,met.le.trans (total.trans g)⟩,?_,?_,members cl rep,?_,?_⟩
    · rw [rep.nodes]
      exact ns.trans n
    · rw [rep.edges.length_eq, ← inv.mach.out.edges.length_eq]
      exact em
    · rw [rep.givens.length_eq, ← inv.mach.out.givens.length_eq]
      exact gs.trans g
    · rw [rep.nodes]
      unfold VecFits isizeMax bContext
      omega
    · rw [rep.placesLen]
      unfold VecFits isizeMax bIdSet
      omega
    · rw [rep.edges.length_eq, ← inv.mach.out.edges.length_eq]
      unfold VecFits isizeMax bEdge
      omega
    · rw [rep.givens.length_eq, ← inv.mach.out.givens.length_eq]
      unfold VecFits isizeMax bGivenAt
      omega
  refine ⟨world,⟨result _ inv.mach.out,indexRoom_of_count ((RoomCount.nodes_entries_le inv.mach).trans nm),
    indexRoom_of_count ((RoomCount.classes_entries_le inv.mach).trans nm),
    indexRoom_of_count ((RoomCount.edge_index_entries_le inv.mach).trans em),?_⟩,result⟩
  · unfold VecFits isizeMax pairBytes
    omega

/-- The actual two calls, including the inherited world and the final heap
returned by known_graph. The closure machine and its output share a semantic
description but the result is checked on the actual vectors. -/
def QueryBuffers (ctx : eval.context.Ctx) (base : eval.heap.Heap) (place : eval.outcome.Place)
    (rows : Usize) (gn gk : eval.query.graph.KeyGraph) (last : eval.heap.Heap) : Prop :=
  PrefixBytes last ∧
  ∃ depth W0 cl1 W1 h1 cl2 W2 h2 W3,
    GlobalBytes.EntryDepthBuffers ctx rows depth ∧
    eval.query.world.World.new ctx .Widening rows depth = .ok W0 ∧
    eval.query.machine.close W0 base place .Pending = .ok (cl1,W1,h1) ∧
    eval.query.graph.needed_graph h1 cl1 = .ok gn ∧
    eval.query.machine.close W1 h1 place .Reaches = .ok (cl2,W2,h2) ∧
    eval.query.graph.known_graph W2 h2 cl2 = .ok (gk,W3,last) ∧
    WorldBytes W1 h1 ∧ ClosedBytes cl1 ∧ WorldBytes W2 h2 ∧ ClosedBytes cl2 ∧
    WfHeap ctx.program.exprs.nodes.val h1 ∧ WfHeap ctx.program.exprs.nodes.val h2 ∧
    HeapExtends base h1 ∧ HeapExtends h1 h2 ∧ HeapExtends h2 last ∧
    GraphStart ctx.program.exprs.nodes.val h1 cl1 ∧
    GraphStart ctx.program.exprs.nodes.val h2 cl2 ∧ W3 = W2 ∧
    ∃ w L ps1 ps2 a1 a2,
      ClosedRep ctx.request.values.val h1 ps1 cl1 a1 ∧ ClosedRep ctx.request.values.val h2 ps2 cl2 a2 ∧
      (∃ entry, PlaceRep ctx.program.exprs.nodes.val base place entry ∧
        GlobalBytes.RetainedPass ctx w entry W0 base place .Pending W1 h1 cl1 ps1 ∧
        GlobalBytes.RetainedPass ctx w entry W1 h1 place .Reaches W2 h2 cl2 ps2 ∧
        GlobalBytes.PrivatePass ctx w entry W0 base place .Pending W1 h1 cl1 ps1 ∧
        GlobalBytes.PrivatePass ctx w entry W1 h1 place .Reaches W2 h2 cl2 ps2 ∧
        GlobalBytes.CreatedPass ctx w entry W0 base place .Pending W1 h1 cl1 ps1 ∧
        GlobalBytes.CreatedPass ctx w entry W1 h1 place .Reaches W2 h2 cl2 ps2) ∧
      GlobalBytes.KeyCalls ctx w base L ∧
      GlobalBytes.CanonStart W0 ∧ GlobalBytes.CanonHistory W0 ∧
      GlobalBytes.PrivateCalls ctx.program.exprs.nodes.val w base L.rows ∧
      NeededStorage h1 cl1 a1 gn ∧ KnownStorage ctx.program.exprs.nodes.val W2 w L h2 cl2 a2 gk last

end Lemma.Machine
