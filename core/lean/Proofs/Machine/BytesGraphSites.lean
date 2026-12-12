module
public import Proofs.Machine.BytesGraphFinish

/-! Local vectors of the two traversals of site edges. The stack in
site_definitions can contain duplicates. Only a marked source pays once. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Closure
open Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Link.QueryTop Lemma.Link.HeapSpec
open Lemma.Link.QueryClose Lemma.Link.QueryWorld Lemma.Link.RoomUnit
open Lemma.eval.query.graph Lemma.eval.table

namespace Lemma.Machine

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
  {W : eval.query.world.World} {w : World} {L : Limits} {ps : List Place}
  {a : AClosed} {ends : Ends}

theorem graphRoomOf {n width} (le : n ≤ graphLimit) (small : width ≤ 40) : GraphRoom n width :=
  graphRoom (graphFit le small) small

abbrev SiteEdges := alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))

structure SiteStorage (W : eval.query.world.World) (edges : SiteEdges) : Prop where
  call : site_edges W.ctx = ok edges
  count : edgeCount edges.val ≤ 2 ^ 21
  headers : GraphRoom edges.val.length 24
  pairs : ∀ v ∈ edges.val, GraphRoom v.val.length 24
  definitions : ∃ flags, site_definitions W.ctx edges.deref = ok flags ∧
    flags.val.length = edges.val.length ∧ GraphRoom flags.val.length 1
  stack : GraphRoom (1 + edgeCount edges.val) idBytes
  loop : ∀ s st, SInv edges.val edges.val.length W.ctx.program.root.val s st →
    st.length ≤ 1 + edgeCount edges.val ∧ GraphRoom st.length idBytes

theorem siteStorage (env : CEnv nodes W w L heap ps) : ∃ edges, SiteStorage W edges := by
  have V := vEnv_of_w env.wc env.wh env.rep.2.1
  obtain ⟨edges,call,len,okE,allE,-,count⟩ := spec_imp_exists
    (site_edges_spec W.ctx w.ctx.prog w.ctx.ann V.tables V.prog V.app (by have := V.room; omega))
  obtain ⟨flags,eq,sz,-⟩ := spec_imp_exists (site_definitions_spec W.ctx w.ctx.prog w.ctx.ann
    edges.deref V.prog.1.length_eq V.prog.2.2.1.1 (by simpa using len)
    (by simpa using okE) (by simpa using allE) (by simp; have := V.room; omega))
  have cat := site_edge_catalogues env.set.planned
  rw [app_entries_eq w.ctx.ann V.prog V.tables (Encode.partsBelow_of_wf env.wh.wfProg.1)] at count
  have small : w.ctx.prog.definitions.length ≤ largest :=
    Nat.le_of_not_gt fun h => env.set.planned.hsmall (.inl h)
  unfold largest at cat small
  have cap : edgeCount edges.val ≤ 2 ^ 21 := by omega
  have limit : 1 + edgeCount edges.val ≤ graphLimit := by unfold graphLimit; omega
  refine ⟨edges,call,cap,graphRoomOf (by unfold graphLimit; omega) (by decide),?_,
    ⟨flags,eq,sz.trans len.symm,graphRoomOf (by unfold graphLimit; omega) (by decide)⟩,
    graphRoomOf limit (by decide),?_⟩
  · intro v hv
    have le : v.val.length ≤ edgeCount edges.val := List.le_sum_of_mem (List.mem_map_of_mem hv)
    exact graphRoomOf (by omega) (by decide)
  · rintro s st ⟨hs,-,-,-,-,le⟩
    have bound := le.trans (Nat.add_le_add_left (markW_le edges.val s hs) 1)
    exact ⟨bound,graphRoomOf (bound.trans limit) (by decide)⟩

/-- At every edge boundary the work stack holds a subset of the at table.
Bnd includes the root insertion in addition to the charged edge inspections. -/
def WalkBuffers (start out : GraphBuilder) (A : Built) (root : Nat) (edges : SiteEdges)
    (leads : alloc.vec.Vec Bool) (rows depth : Nat) (sel : Nat → Nat → Prop) : Prop :=
  let steps := wsum edges (box edges depth)
  steps ≤ 2 ^ 30 ∧ GraphRoom (1 + steps) 24 ∧
  (∃ ta tf t s R Es, WC start A 0 root edges leads rows sel out ta tf R Es ∧
    Bnd start out ta tf s ∧ s ≤ steps ∧ KeyTable.new = ok t ∧
    IndexHistory t ta ∧ IndexHistory t tf) ∧
  ∀ P cur b ta tf st R Es s, WQ start A 0 root edges leads rows sel P cur b ta tf st R Es →
    Bnd start b ta tf s → s ≤ steps →
    st.length ≤ 1 + steps ∧ GraphRoom st.length 24 ∧
      ∃ t, KeyTable.new = ok t ∧ IndexHistory t ta ∧ IndexHistory t tf

theorem walkBuffers {start out A root edges leads rows depth sel}
    (word : Usize.max = 2 ^ 64 - 1) (cap : wsum edges (box edges depth) ≤ 2 ^ 30)
    (run : QueryGraphKnown.WalkOut start A 0 root edges leads rows depth sel out) :
    WalkBuffers start out A root edges leads rows depth sel := by
  have limit : 1 + wsum edges (box edges depth) ≤ graphLimit := by unfold graphLimit; omega
  obtain ⟨ta,tf,R,Es,s,wc,-,-,-,bound,le,-⟩ := run
  obtain ⟨t,new,atPath,afterPath⟩ := wc.history
  have nat := bound.2.2.2.2.1
  have nft := bound.2.2.2.2.2
  refine ⟨cap,graphRoomOf limit (by decide),⟨ta,tf,t,s,R,Es,wc,bound,le,new,
    indexHistory word new atPath (by omega),indexHistory word new afterPath (by omega)⟩,?_⟩
  intro P cur b u v st rs es k q sizes paid
  obtain ⟨first,init,path1,path2⟩ := q.wc.history
  obtain ⟨-,-,-,-,nu,nv⟩ := sizes
  have len := q.st_len
  exact ⟨by omega,graphRoomOf (by omega) (by decide),first,init,
    indexHistory word init path1 (by omega),indexHistory word init path2 (by omega)⟩

structure ConsultLimits (c : Ctx) (L : Limits) (a : AClosed) : Prop where
  depth : (walkSites c a.givens).Nonempty → Room.rhoU c.prog c.ann L.rows + 1 ≤ 512
  emitted : ∀ k ∈ emittedPool c L a, k.length ≤ 2 ^ 19

def SiteVisit (W : eval.query.world.World) (c : Ctx) (L : Limits) (ends : Ends)
    (v : Consultation) : Prop :=
  let g := v.givenAt
  (∃ D m, c.prog.definitions[g.definition]? = some D ∧ D.member g.label = some m) →
    g.opens = true → keyGet v.walked g.definition g.label 0 = none →
    ∃ (du lu : Usize), ∃ units edges leads start,
      du.val = g.definition ∧ lu.val = g.label ∧ nameable_units W.ctx du lu = ok units ∧
      SiteStorage W edges ∧ leads_to_units edges.deref units.deref = ok leads ∧
      GraphRoom leads.val.length 1 ∧ site_walk W.ctx start 0#usize units.deref W.rows_limit ends = ok v.out ∧
      ((units.deref.val = [] ∨ leads.val[W.ctx.program.root.val]? = some false) ∨
        ∃ A, WalkBuffers start v.out A c.prog.root edges leads L.rows
          (min L.rows (Room.rhoU c.prog c.ann L.rows)) (EndsSel c.prog ends))

theorem siteVisit {v : Consultation} {edges} (word : Usize.max = 2 ^ 64 - 1)
    (limits : ConsultLimits w.ctx L a) (sites : SiteStorage W edges)
    (mem : v.givenAt ∈ a.givens) (site : ConsultSite W w.ctx L v.givenAt ends v.walked v.out) :
    SiteVisit W w.ctx L ends v := by
  intro hd op fresh
  obtain ⟨du,lu,units,e,leads,start,d,l,names,call,flags,wf,run,branch⟩ := site hd op fresh
  rw [sites.call, Result.ok.injEq] at call
  subst e
  have flagRoom : GraphRoom leads.val.length 1 := by
    rw [wf.1]
    exact graphRoom (VecFits.mono sites.headers.1 le_rfl (by decide)) (by decide)
  refine ⟨du,lu,units,edges,leads,start,d,l,names,sites,flags,flagRoom,run,?_⟩
  rcases branch with skip | ⟨active,A,walk⟩
  · exact .inl skip
  have depth := limits.depth ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨v.givenAt,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨op,active⟩⟩,rfl⟩)⟩
  refine .inr ⟨A,walkBuffers word ?_ walk⟩
  rw [wsum_box]
  exact (Nat.mul_le_mul ((Nat.add_le_add_right (Nat.min_le_right ..) 1).trans depth)
    sites.count).trans (by decide)

end Lemma.Machine
