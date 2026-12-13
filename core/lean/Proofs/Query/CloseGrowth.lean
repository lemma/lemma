module
public import Proofs.Query.SupplySpace
public import Proofs.Query.CanonTrace
public import Proofs.Steps.GivenAccess

/-! The writes of the widening machine. A route can allocate a node,
then attempt an edge, then meet an id. Keep the boundaries between them,
including inserts returning false. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.QueryWorld
open Lemma.Link.HeapSpec
open Lemma.eval.query.machine Lemma.eval.query.table

namespace Lemma.Link.QueryClose

/-- Each constructor describes one mutation, even when both branches
leave the same logical length. Only pop can shorten a vector. -/
inductive Writes : Machine → Machine → Prop where
  | refl {m} : Writes m m
  | trans {m n p} : Writes m n → Writes n p → Writes m p
  | pop {m : Machine} {v : alloc.vec.Vec (Usize × Usize)} {i node c} :
      m.work.val = v.val ++ [(node,c)] →
      alloc.vec.Vec.resize (BuiltinClone (Usize × Usize)) m.work i (0#usize,0#usize) = ok v →
      Writes m {m with work := v}
  | meet {m : Machine} {node c : Usize} {s t : IdSet} {b work} :
      m.out.places.val[node.val]? = some s → s.insert c = ok (b,t) →
      (if b then m.work.push (node,c) else ok m.work) = ok work →
      Writes m {m with work, out := {m.out with places := m.out.places.set node t}}
  | contexts {m : Machine} {x cs} : m.out.contexts.push x = ok cs →
      Writes m {m with out := {m.out with contexts := cs}}
  | places {m : Machine} {s pl} : IdSet.new = ok s → m.out.places.push s = ok pl →
      Writes m {m with out := {m.out with places := pl}}
  | node {m : Machine} {c n b t} : m.nodes.insert (c,0#usize,0#usize) n = ok (b,t) →
      Writes m {m with nodes := t}
  | classRoot {m : Machine} {c n b t} : m.classes.insert (c,0#usize,0#usize) n = ok (b,t) →
      Writes m {m with classes := t}
  | edge {m : Machine} {f p t b kt} {edges : alloc.vec.Vec Edge} :
      m.edge_index.insert (f,p,t) m.out.edges.len = ok (b,kt) →
      edges.val = (if b then m.out.edges.val ++ [⟨f,p,t⟩] else m.out.edges.val) →
      Writes m {m with edge_index := kt, out := {m.out with edges}}
  | given {m : Machine} {x v} : m.out.givens.push x = ok v →
      Writes m {m with out := {m.out with givens := v}}

def PlaceCopy (h : eval.heap.Heap) (q : eval.outcome.Place) (v : alloc.vec.Vec eval.heap.Seg) : Prop :=
  place_segments h q = ok v ∧ ∃ i path, eval.cells.frame_instance h q.frame = ok i ∧
    eval.cells.instance_path h i = ok path ∧ SegmentSpace h path v

theorem placeCopy {nodes h q π} (wf : WfHeap nodes h) (rep : PlaceRep nodes h q π)
    (bound : h.cells.val.length ≤ 2^55) :
    place_segments h q ⦃ v => PlaceCopy h q v ∧ List.Forall₂ SegRep v.val π.frame.instance.path ⦄ := by
  obtain ⟨i,frame,inst⟩ := spec_imp_exists (gv_frame_instance rep.1)
  obtain ⟨p,path,hp⟩ := spec_imp_exists (gv_instance_path inst)
  obtain ⟨v,read,space,rel⟩ := spec_imp_exists (segmentSpace wf hp bound)
  have eq : place_segments h q = ok v := by
    unfold place_segments
    rw [frame, bind_ok, path, bind_ok, read]
  rw [eq,spec_ok]
  exact ⟨⟨eq,i,p,frame,path,space⟩,rel⟩

/-- Normalization, site and key_rows each construct their own segment buffers. -/
def RootCopies (h : eval.heap.Heap) (root : Usize) (h1 : eval.heap.Heap) : Prop :=
  ∃ one site rows, Normalized h root one h1 ∧ SegmentSpace h1 one site ∧ SegmentSpace h1 root rows

theorem rootCopies {nodes h h1 k} {one : Usize} {root : Usize}
    (wf : WfHeap nodes h) (rep : PathRep h root.val k) (ext : HeapExtends h h1)
    (wf1 : WfHeap nodes h1) (rep1 : ∃ K, PathRep h1 one.val K)
    (call : eval.query.canon.zero_to_one h root = ok (one,h1))
    (cap : h1.cells.val.length ≤ 2^55) : RootCopies h root h1 := by
  obtain ⟨K,hK⟩ := rep1
  obtain ⟨site,_,s,_⟩ := spec_imp_exists (segmentSpace wf1 hK cap)
  obtain ⟨rows,_,r,_⟩ := spec_imp_exists (segmentSpace wf1 (pathRep_mono ext rep) cap)
  exact ⟨one,site,rows,normalized wf rep (ext.1.length_le.trans cap) call,s,r⟩

def RegionWork (m : Machine) (w : eval.query.world.World) (h : eval.heap.Heap)
    (c : Usize) (n : Machine) (last : eval.heap.Heap) : Prop :=
  Writes m n ∧ ((m = n ∧ last = h) ∨ ∃ p v len slice mid root,
    w.table.place c = ok p ∧ PlaceCopy h p v ∧ eval.query.canon.innermost_root v.deref = ok len ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice eval.heap.Seg)
      v {«end» := len} = ok slice ∧ eval.query.canon.path_of h slice = ok (root,mid) ∧
    RootCopies mid root last)

/-- Before the ledger closes, copies are conditional on the post-heap bound.
After it closes each occurrence has its bound discharged. -/
def ClassWork (paid : Bool) (m : Machine) (h : eval.heap.Heap) (root : Usize)
    (n : Machine) (last : eval.heap.Heap) : Prop :=
  Writes m n ∧ ((if paid then True else last.cells.val.length ≤ 2^55) →
    (m = n ∧ last = h) ∨ (∃ v, SegmentSpace h root v) ∧ RootCopies h root last)

def EdgePut (m : Machine) (f p t : Usize) (n : Machine) : Prop :=
  Writes m n ∧ ∃ added kt edges,
    m.edge_index.insert (f,p,t) m.out.edges.len = ok (added,kt) ∧
    (if added then m.out.edges.push ⟨f,p,t⟩ else ok m.out.edges) = ok edges ∧
    n = {m with edge_index := kt, out := {m.out with edges}}

def EdgeWork (paid : Bool) (m : Machine) (w : eval.query.world.World) (h : eval.heap.Heap)
    (src path dst : Usize) (n : Machine) (last : eval.heap.Heap) : Prop :=
  ∃ f t a mid b,
    m.class_node w h src = ok (f,a,w,mid) ∧ ClassWork paid m h src a mid ∧
    a.class_node w mid dst = ok (t,b,w,last) ∧ ClassWork paid a mid dst b last ∧
    EdgePut b f path t n ∧ HeapExtends mid last

def RouteWork (m : Machine) (world : eval.query.world.World) (h : eval.heap.Heap) (node : Usize) (p : eval.outcome.Place)
    (n : Machine) : Prop :=
  Writes m n ∧ ∃ x v, m.out.contexts.val[node.val]? = some x ∧ PlaceCopy h p v ∧
    (node ≠ 0#usize → ∃ base, SegmentSpace h x.base base) ∧
    ∃ len c w h1, eval.query.canon.innermost_root v.deref = ok len ∧
      canonical_of world h p = ok (c,w,h1) ∧
      ((len = x.base_len ∧ m.meet node c = ok n) ∨
        (len ≠ x.base_len ∧ ∃ slice path mid t a last b,
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice eval.heap.Seg)
            v {start := x.base_len, «end» := len} = ok slice ∧
          eval.query.canon.path_of h1 slice = ok (path,mid) ∧
          m.node_of w mid c = ok (t,a,w,last) ∧ RegionWork m w mid c a last ∧
          EdgePut a node path t b ∧ b.meet t c = ok n ∧ Writes b n))

def GivenWork (m : Machine) (W : eval.query.world.World) (h : eval.heap.Heap) (node : Usize)
    (p : eval.outcome.Place) (n : Machine) (last : eval.heap.Heap) : Prop :=
  Writes m n ∧ ((m = n ∧ last = h) ∨ ∃ x v mid rel parts l fb before opn,
    m.out.contexts.val[node.val]? = some x ∧ PlaceCopy h p v ∧
    eval.query.canon.path_of h (Slice.drop v.slice x.base_len) = ok (rel,mid) ∧
    SegmentSpace mid rel parts ∧ eval.query.canon.has_zero mid rel = ok false ∧
    W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given l fb) ∧
    (if node = 0#usize then ∃ k, eval.cells.path_push mid rel (.Label l) = ok (k,before)
     else before = mid) ∧ SupplySpace W before p.frame l (opn,W,last))

end Lemma.Link.QueryClose
