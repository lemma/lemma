module
public import Proofs.Machine.BytesWorld
public import Proofs.Query.GraphSize
public import Proofs.Query.RoomLedgerGraph

/-! Initial graph construction shared by Needed, Reach and Known.
The class paths and the destination-specific entry suffixes fit in the
joint renaming allowance. This argument stops before member insertions. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Ir.Closure Lemma.Link.QueryMust Lemma.Link.QueryClose Lemma.Link.QueryTop
open Lemma.Link.RoomLedger Lemma.Link.QueryGraph Lemma.Link.HeapSpec

namespace Lemma.Machine

/-- A pattern and a triple of ids each occupy three machine words. -/
structure BuilderBytes (b : eval.query.graph.GraphBuilder) : Prop where
  keys : IndexRoom b.keys
  patterns : VecFits b.pats.val.length 24
  patIndex : IndexRoom b.pat_index
  edges : VecFits b.edges.val.length 24
  edgeIndex : IndexRoom b.edge_index
  ends : SetRoom b.ends

theorem contextBuilderBytes {a : AClosed} {es b} (built : CtxBuilt a es b) (pre : es <+: a.edges)
    (nodes : a.nodes ≤ 2 ^ 61 / 48) (slots : (runSlots (edgeRuns a)).card ≤ 2 ^ 61 / 96)
    (edges : a.edges.length ≤ 2 ^ 61 / 32) : BuilderBytes b := by
  have suf : (runSlots (es.map chainRun)).card ≤ (runSlots (edgeRuns a)).card := by
    obtain ⟨suffix,eq⟩ := pre
    unfold edgeRuns
    rw [← eq,List.map_append,runSlots_append]
    exact Finset.card_le_card Finset.subset_union_left
  have charge := runCharge_prefix (pre.map chainRun)
  change runCharge (es.map chainRun) ≤ (runSlots (edgeRuns a)).card + (a.edges.map chainRun).length at charge
  rw [List.length_map] at charge
  have keys := built.keys
  have pats := built.pats
  have raw := built.edges
  have tables := builderRep_tables built.rep
  have index (t : eval.table.KeyTable) (len : t.entries.val.length ≤ 2 ^ 56 + 2 ^ 61 / 96) :
      IndexRoom t := by
    unfold IndexRoom VecFits keyEntryBytes slotBytes isizeMax
    constructor <;> omega
  refine ⟨index _ (by omega),?_,index _ (tables.pat_entries.trans (by omega)),?_,
    index _ (tables.edge_entries.trans (by omega)),setRoom_of_count built.rep.ends (Nat.zero_le _)⟩
  all_goals unfold VecFits isizeMax; omega

/-- Active even on the extended heap used by Known after Reach. -/
def GraphStart (nodes : List ir.program.Node) (base : eval.heap.Heap)
    (cl : eval.query.machine.Closed) : Prop :=
  ∀ heap, HeapExtends base heap → WfHeap nodes heap → HeapBytes heap →
    (∃ start atNodes b, eval.query.graph.GraphBuilder.new = .ok start ∧
      eval.query.graph.contexts heap start cl = .ok (atNodes,b) ∧
      VecFits atNodes.val.length idBytes ∧ BuilderBytes b) ∧
    (∀ x ∈ cl.edges.val, ∃ segs, eval.cells.path_segments heap x.path = .ok segs ∧
      VecFits segs.val.length segBytes) ∧
    ∀ x ∈ cl.givens.val, ∃ own, eval.query.graph.own_parts heap x = .ok own ∧
      VecFits own.val.length segBytes ∧ ∀ y ∈ cl.contexts.val,
        ∃ root, eval.cells.path_segments heap y.base = .ok root ∧
          VecFits (root.val.length + own.val.length) segBytes

theorem graphStart {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind cl} (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (word : Usize.max = 2 ^ 64 - 1)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind)
    (rep : ClosedRep ctx.request.values.val heap ps cl a) (labels : ∀ g ∈ a.givens, g.label < nameLimit) :
    GraphStart nodes heap cl ∧ ∀ es b, es <+: a.edges → CtxBuilt a es b → BuilderBytes b := by
  have edges := close_edges_query hs ht he inv
  have ns := closeInvL_nodes_of_canon inv (visitOrigin_card hs ht he inv.world.run)
    (RoomCount.run_roots_query hs ht he inv.world.run).2.2.2
  rw [inv.mach.out.edges.length_eq] at edges
  obtain ⟨n,-,d,-⟩ := RoomCount.close_terms_lt hs.planned.hroom
  have ne := ns.trans n
  have de := edges.trans d
  have slots : (runSlots (edgeRuns a)).card ≤ 2 ^ 61 / 96 := by
    have parts := terminal_route_slots hs ht he inv [] 0
    simp [givenRuns,memberSuffixes] at parts
    have count := (RoomCount.queryRoom_terms c.prog A L.rows).1.trans hs.planned.hroom
    simp only [bCell,roomCap,Hcells,Bren,routeRoom,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm (Hren c.prog A L.rows) 2] at count
    unfold routeRoom at parts
    omega
  have every := fun es b pre built => contextBuilderBytes (es := es) (b := b) built pre ne slots de
  refine ⟨?_,every⟩
  intro h ext wf bytes
  have rep' := closedRep_mono ext rep
  obtain ⟨t,et,hcore⟩ := sem
  have room : a.nodes + runCharge (edgeRuns a) + 2 ≤ Usize.max := by
    unfold runCharge
    rw [show (edgeRuns a).length = a.edges.length by simp [edgeRuns]]
    omega
  have size := QueryWorld.cells_le_of_bytes bytes
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,hb,hrep,hn,hk,hke,hp,he⟩ := spec_imp_exists graphBuilder_new_spec
    obtain ⟨⟨av,b2⟩,call,atNodes,built⟩ := spec_imp_exists
      (contexts_spec wf rep' hcore.graph room hrep hn hk hke hp he)
    have len : av.val.length = a.nodes := by simpa using congrArg List.length atNodes
    exact ⟨b,av,b2,hb,call,by unfold VecFits idBytes isizeMax; omega,every _ _ (List.prefix_refl _) built⟩
  · intro x mem
    obtain ⟨edge,-,er⟩ := QuerySearch.forall₂_mem_left rep'.edges mem
    obtain ⟨segs,call,-,len⟩ := spec_imp_exists (Encode.path_segments_spec h wf x.path _ er.2.1)
    have := Lists.path_lt er.2.1
    exact ⟨segs,call,by unfold VecFits segBytes isizeMax; omega⟩
  · intro x mem
    obtain ⟨g,found,gr⟩ := QuerySearch.forall₂_mem_left rep'.givens mem
    have path := (QueryCanon.pathRep_length_le wf gr.2.2.1).trans_lt (Lists.path_lt gr.2.2.1)
    obtain ⟨own,call,rel⟩ := spec_imp_exists (own_parts_spec wf gr (labels g found) (by omega))
    have len := rel.length_eq
    simp only [ownKey,List.length_append,List.length_singleton] at len
    refine ⟨own,call,by unfold VecFits segBytes isizeMax; omega,?_⟩
    intro y mem
    obtain ⟨i,get⟩ := List.getElem?_of_mem mem
    have base := (rep'.ctx i y get).1
    obtain ⟨root,read,-,bound⟩ := spec_imp_exists (Encode.path_segments_spec h wf y.base _ base)
    have := Lists.path_lt base
    exact ⟨root,read,by unfold VecFits segBytes isizeMax; omega⟩

end Lemma.Machine
