module
public import Proofs.Query.CloseGrowth
public import Proofs.Query.PrivateEnsure

/-! Indexed prefixes of the four global loops and the ordinary read loop.
The inputs are the actual vectors, so equal ids or edges at different
indices give different steps. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.QueryWorld Lemma.eval.query.machine
open Lemma.Machine (GraphRoom)

namespace Lemma.Link.QueryClose

abbrev CloseIds := alloc.vec.Vec Usize
abbrev MetPairs := alloc.vec.Vec (Usize × Usize)
abbrev ClassEdges := alloc.vec.Vec (Usize × Usize × Usize)

inductive OwnScan (node : Usize) (ids : List Usize) (m : Machine)
    (w : eval.query.world.World) (h : eval.heap.Heap) :
    Nat → Machine → eval.query.world.World → eval.heap.Heap → Prop where
  | start : OwnScan node ids m w h 0 m w h
  | next {i a v hv id q b x hx n y hy} :
      OwnScan node ids m w h i a v hv → ids[i]? = some id → v.table.place id = ok q →
      a.follows v hv q = ok (b,x,hx) → PrivateKeep v hv x hx →
      (if b then a.route x hx node q = ok (n,y,hy) ∧ RouteWork a x hx node q n ∧ PrivateKeep x hx y hy
       else n = a ∧ y = x ∧ hy = hx) →
      OwnScan node ids m w h (i+1) n y hy

theorem OwnScan.writes {node ids m w h i n y hy} (scan : OwnScan node ids m w h i n y hy) :
    Writes m n := by
  induction scan with
  | start => exact .refl
  | next _ _ _ _ _ branch ih =>
    split at branch
    · exact ih.trans branch.2.1.1
    · exact branch.1.symm ▸ ih

inductive GlobalScan (m : Machine) (ids : List Usize) (w : eval.query.world.World)
    (h : eval.heap.Heap) :
    Nat → eval.query.world.World → eval.heap.Heap → MetPairs → CloseIds → Prop where
  | start : GlobalScan m ids w h 0 w h (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
  | next {i v hv met needed id q b x hx last pairs roots} :
      GlobalScan m ids w h i v hv met needed → ids[i]? = some id → v.table.place id = ok q →
      m.follows v hv q = ok (b,x,hx) → PrivateKeep v hv x hx →
      (if b then ∃ segs len slice root,
        PlaceCopy hx q segs ∧ eval.query.canon.innermost_root segs.deref = ok len ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice eval.heap.Seg)
          segs {«end» := len} = ok slice ∧
        eval.query.canon.path_of hx slice = ok (root,last) ∧
        met.push (root,id) = ok pairs ∧
        ((root = 0#usize ∨ root ∈ needed.val) ∧ roots = needed ∨
          root ≠ 0#usize ∧ root ∉ needed.val ∧ needed.push root = ok roots)
       else last = hx ∧ pairs = met ∧ roots = needed) →
      pairs.val.length ≤ i+1 → roots.val.length ≤ pairs.val.length →
      GlobalScan m ids w h (i+1) x last pairs roots

/-- Each row scans the entire source edge vector, even if it adds nothing.
The source list for the next row includes all pushes of this row. -/
inductive NeedRow (edges : ClassEdges) (k : Usize) (initial : CloseIds) (start : Nat) :
    Nat → CloseIds → Prop where
  | first : NeedRow edges k initial start start initial
  | next {i v f path t root u} :
      NeedRow edges k initial start i v → edges.val[i]? = some (f,path,t) →
      v.val[k.val]? = some root →
      ((t ≠ root ∨ f = 0#usize ∨ f ∈ v.val) ∧ u = v ∨
        t = root ∧ f ≠ 0#usize ∧ f ∉ v.val ∧ v.push f = ok u) →
      v.val <+: u.val → NeedRow edges k initial start (i+1) u

inductive NeedScan (edges : ClassEdges) (initial : CloseIds) : Nat → CloseIds → Prop where
  | start : NeedScan edges initial 0 initial
  | next {k : Usize} {v u} : NeedScan edges initial k.val v →
      Machine.globals_loop1_loop0 edges v k 0#usize = ok u →
      NeedRow edges k v 0 edges.val.length u → v.val <+: u.val →
      NeedScan edges initial (k.val+1) u

inductive EdgeScan (paid : Bool) (edges : ClassEdges) (needed : CloseIds) (w : eval.query.world.World)
    (m : Machine) (h : eval.heap.Heap) : Nat → Machine → eval.heap.Heap → Prop where
  | start : EdgeScan paid edges needed w m h 0 m h
  | next {i a ha f p t n hn} :
      EdgeScan paid edges needed w m h i a ha → edges.val[i]? = some (f,p,t) →
      (if t ∈ needed.val then a.class_edge w ha f p t = ok (n,w,hn) ∧ EdgeWork paid a w ha f p t n hn
       else n = a ∧ hn = ha) → HeapExtends ha hn →
      EdgeScan paid edges needed w m h (i+1) n hn

theorem EdgeScan.writes {paid edges needed w m h i n hn}
    (scan : EdgeScan paid edges needed w m h i n hn) : Writes m n := by
  induction scan with
  | start => exact .refl
  | next _ _ branch _ ih =>
    split at branch
    · obtain ⟨_,_,_,_,_,_,_,first,_,second,put,_⟩ := branch
      exact ((ih.trans first.1).trans second.1).trans put.1
    · exact branch.1.symm ▸ ih

inductive MeetScan (paid : Bool) (met : MetPairs) (w : eval.query.world.World) (m : Machine)
    (h : eval.heap.Heap) : Nat → Machine → eval.heap.Heap → Prop where
  | start : MeetScan paid met w m h 0 m h
  | next {i a ha root id node b n hn} :
      MeetScan paid met w m h i a ha → met.val[i]? = some (root,id) →
      a.class_node w ha root = ok (node,b,w,hn) → ClassWork paid a ha root b hn →
      b.meet node id = ok n → Writes b n → HeapExtends ha hn →
      MeetScan paid met w m h (i+1) n hn

theorem MeetScan.writes {paid met w m h i n hn} (scan : MeetScan paid met w m h i n hn) : Writes m n := by
  induction scan with
  | start => exact .refl
  | next _ _ _ cls _ put _ ih => exact (ih.trans cls.1).trans put

theorem EdgeScan.pay {edges needed w m h i n hn}
    (scan : EdgeScan false edges needed w m h i n hn) (bound : hn.cells.val.length ≤ 2^55) :
    EdgeScan true edges needed w m h i n hn := by
  induction scan with
  | start => exact .start
  | next _ slot branch ext ih =>
    refine .next (ih (ext.1.length_le.trans bound)) slot ?_ ext
    split at branch
    · rename_i mem
      rw [ite_eq_left mem]
      obtain ⟨call,f,t,a,mid,b,src,c1,dst,c2,put,grow⟩ := branch
      exact ⟨call,f,t,a,mid,b,src,⟨c1.1,fun _ => c1.2 (grow.1.length_le.trans bound)⟩,
        dst,⟨c2.1,fun _ => c2.2 bound⟩,put,grow⟩
    · rename_i miss
      rw [ite_eq_right miss]
      exact branch

theorem MeetScan.pay {met w m h i n hn}
    (scan : MeetScan false met w m h i n hn) (bound : hn.cells.val.length ≤ 2^55) :
    MeetScan true met w m h i n hn := by
  induction scan with
  | start => exact .start
  | next _ slot call cls meet put ext ih =>
    exact .next (ih (ext.1.length_le.trans bound)) slot call ⟨cls.1,fun _ => cls.2 bound⟩ meet put ext

def GlobalWork (m : Machine) (w : eval.query.world.World) (h : eval.heap.Heap)
    (g : eval.query.world.Globals) (n : Machine) (v : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ h1 met needed all mid h2,
    GlobalScan m g.places.items.val w h g.places.items.val.length v h1 met needed ∧
    Machine.globals_loop1 g.edges needed 0#usize = ok all ∧
    NeedScan g.edges needed all.val.length all ∧
    EdgeScan true g.edges all v m h1 g.edges.val.length mid h2 ∧
    MeetScan true met v mid h2 met.val.length n hv ∧ hv.cells.val.length ≤ 2^55 ∧
    (∀ i, i ≤ g.places.items.val.length → GraphRoom i 16) ∧
    (∀ i, i ≤ all.val.length → GraphRoom i 8) ∧ needed.val <+: all.val

theorem GlobalWork.writes {m w h g n v hv} (work : GlobalWork m w h g n v hv) : Writes m n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,edges,met,_⟩ := work
  exact edges.writes.trans met.writes

end Lemma.Link.QueryClose
