module
public import Proofs.Query.CanonTrace
public import Proofs.Query.RenameTrace

/-! A scan of the current frame at each canonicalization turn. The
class lookup can suspend before either the push or the rename. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Ir Lemma.Ir.Room Lemma.Link.QueryCanon Lemma.Machine

namespace Lemma.Link.QueryWorld

abbrev CanonAnswer := core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap

def visitBody (id : Usize) (z : CState) :=
  let (p,a,t,r,b,i,j,pt,v,w,b1,c,d,e,f,g,x,y,rn,dt,q,gs,h,cur,swaps,start,more) := z
  eval.query.world.World.canonicalize_loop.body id p a t r b i j pt v w b1 c d e f g x y rn dt
    q gs h cur swaps start more

def BelowWork (h : eval.heap.Heap) (id root : Usize) : Prop :=
  ∃ nodes R, WfHeap nodes h ∧ Stands nodes h id.val ∧ PathRep h root.val R ∧
    h.cells.val.length ≤ 2^55 ∧ eval.query.canon.all_below h id root = ok true ∧ BelowRun h id root R true

def Chosen (work : RenameCheck) (V : eval.query.world.World) (h : eval.heap.Heap)
    (cur : eval.outcome.Place) (swaps : alloc.vec.Vec eval.query.canon.Swap)
    (root : Usize) (r : core.result.Result Usize eval.outcome.Place) : Prop :=
  match r with
  | .Err _ => True
  | .Ok val =>
    (val = root ∧ ∃ v, SegmentSpace h val v) ∨
    (val ≠ root ∧ BelowWork h cur.frame root ∧
      ∃ ss p rn h' v, swaps.push {a := root, b := val} = ok ss ∧ GraphRoom ss.val.length 16 ∧
        V.renamer.place h {a := root, b := val} cur = ok (p,rn,h') ∧
        work V.renamer h {a := root, b := val} cur.frame rn h' ∧ SegmentSpace h' val v)

def Scan (walk : RootWork) (work : RenameCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (cur : eval.outcome.Place) (swaps : alloc.vec.Vec eval.query.canon.Swap) (start : Usize) : Prop :=
  ∃ i path segs j o, eval.cells.frame_instance h cur.frame = ok i ∧ eval.cells.instance_path h i = ok path ∧
    SegmentSpace h path segs ∧ start + 1#usize = ok j ∧ eval.query.canon.first_root segs.deref j = ok o ∧
    match o with
    | none => True
    | some len => ∃ pre root hx r V hy,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice eval.heap.Seg)
        segs {«end» := len} = ok pre ∧
      eval.query.canon.path_of h pre = ok (root,hx) ∧ W.class_root hx root = ok (r,V,hy) ∧
      ClassTrace walk W hx root ∧ Chosen work V hy cur swaps root r

def Visit (walk : RootWork) (work : RenameCheck) (z : CState) : Prop :=
  ∃ W h cur swaps start more, z = ctup W h cur swaps start more ∧ GraphRoom swaps.val.length 16 ∧
    (more = true → Scan walk work W h cur swaps start)

def CanonRun (P : Program) (A : Annotations) (N : Nat) (W : eval.query.world.World)
    (h : eval.heap.Heap) (id : Usize) (q : CanonAnswer) : Prop :=
  ∃ cur, W.table.place id = ok cur ∧
    History (visitBody id) (fun z _ => Visit RootRun (RenameRun P A N) z)
      (ctup W h cur (alloc.vec.Vec.new _) 0#usize true) q

theorem readSegments {nodes h k v} {path : Usize} (hw : WfHeap nodes h) (hp : PathRep h path.val k)
    (bound : h.cells.val.length ≤ 2^55) (call : eval.cells.path_segments h path = ok v) :
    SegmentSpace h path v := by
  obtain ⟨u,eq,space,-⟩ := spec_imp_exists (segmentSpace hw hp bound)
  cases Result.ok_injective (eq.symm.trans call)
  exact space

end Lemma.Link.QueryWorld
