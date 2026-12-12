module
public import Proofs.Query.KeyWalk
public import Proofs.Query.RecallChain
public import Proofs.Machine.BytesCapacity

/-! The two segment buffers built by path_segments, and the optional
walk inside a class lookup. All trace arguments are physical ids. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger Lemma.Machine

namespace Lemma.Link.QueryWorld

theorem cells_budget {P : Program} {A N n} (plan : P.queryRoom A N ≤ roomCap)
    (bound : n ≤ Hcells P A N) : n ≤ 2^55 := by
  have cap := (RoomCount.queryRoom_terms P A N).1.trans plan
  unfold bCell roomCap at cap
  omega

def SegmentSpace (h : eval.heap.Heap) (path : Usize) (out : alloc.vec.Vec eval.heap.Seg) : Prop :=
  eval.cells.path_segments h path = ok out ∧
  ∃ back, eval.cells.path_segments_loop0 h (alloc.vec.Vec.new _) path = ok back ∧
    eval.cells.path_segments_loop1 back (alloc.vec.Vec.new _) back.len = ok out ∧
    GraphRoom back.val.length 16 ∧ GraphRoom out.val.length 16

theorem segmentSpace {nodes h k} {path : Usize} (wf : WfHeap nodes h) (hp : PathRep h path.val k)
    (bound : h.cells.val.length ≤ 2^55) :
    eval.cells.path_segments h path ⦃ v => SegmentSpace h path v ∧ List.Forall₂ SegRep v.val k ⦄ := by
  obtain ⟨v,call,rep,len⟩ := spec_imp_exists (Encode.path_segments_spec h wf path k hp)
  obtain ⟨back,first,-,count⟩ := spec_imp_exists (Encode.path_loop0_spec h wf path k hp)
  rw [call,spec_ok]
  refine ⟨⟨call,back,first,?_,graphRoom ?_ (by decide),graphRoom ?_ (by decide)⟩,rep⟩
  · unfold eval.cells.path_segments at call
    rw [first,bind_ok] at call
    exact call
  all_goals
    have := hp.lt
    unfold VecFits isizeMax
    omega

def Normalized (h : eval.heap.Heap) (root one : Usize) (h1 : eval.heap.Heap) : Prop :=
  eval.query.canon.zero_to_one h root = ok (one,h1) ∧
  ∃ raw out, SegmentSpace h root raw ∧ eval.query.canon.zero_to_one_loop raw 0#usize = ok out ∧
    out.val.length = raw.val.length ∧ GraphRoom out.val.length 16 ∧
    eval.query.canon.path_of h out.deref = ok (one,h1)

theorem normalized {nodes h k one h1} {root : Usize} (wf : WfHeap nodes h) (hp : PathRep h root.val k)
    (bound : h.cells.val.length ≤ 2^55)
    (call : eval.query.canon.zero_to_one h root = ok (one,h1)) : Normalized h root one h1 := by
  obtain ⟨v,read,space,rep⟩ := spec_imp_exists (segmentSpace wf hp bound)
  obtain ⟨out,run,after⟩ := spec_imp_exists (QueryCanon.zero_to_one_segments v k rep)
  have length : out.val.length = v.val.length := by simpa [rep.length_eq] using after.length_eq
  refine ⟨call,v,out,space,run,length,length.symm ▸ space.2.choose_spec.2.2.2,?_⟩
  unfold eval.query.canon.zero_to_one at call
  rw [read,bind_ok,run,bind_ok] at call
  exact call

abbrev RootWork := eval.query.world.World → eval.heap.Heap → Usize → WalkAnswer → Prop

def RootRun : RootWork := fun W h root q => KeyWalkRun AppRun RowRun MergeRun ListRun W h root false q

def ReachTrace (work : RootWork) (W : eval.query.world.World) (h : eval.heap.Heap)
    (root d : Usize) : Prop :=
  (∃ x, W.reached.get (root,0#usize,0#usize) = ok (some x)) ∨
  (W.reached.get (root,0#usize,0#usize) = ok none ∧
    ∃ target h1 q segs, eval.cells.make_instance h d root (alloc.vec.Vec.new _) = ok (target,h1) ∧
      W.walk h1 root false = ok q ∧ SegmentSpace h1 root segs ∧ work W h1 root q)

def TableWrite (old new : eval.table.KeyTable) (key : Usize × Usize × Usize) (value : Usize) : Prop :=
  ∃ added, old.insert key value = ok (added,new)

def ClassIndex (t : eval.table.KeyTable) : Prop :=
  t.entries.val.length ≤ 2^61 / 24 ∧ GraphRoom t.entries.val.length 32 ∧
    GraphRoom (max 16 (4 * t.entries.val.length)) 8

theorem classIndex {P : Program} {A N} {t : eval.table.KeyTable} (plan : P.queryRoom A N ≤ roomCap)
    (bound : t.entries.val.length ≤ Sw P A N) : ClassIndex t := by
  have cap := (RoomCount.queryRoom_terms P A N).2.2.2.trans plan
  unfold bClassEdge roomCap at cap
  refine ⟨by omega,graphRoom ?_ (by decide),graphRoom ?_ (by decide)⟩
  all_goals unfold VecFits isizeMax; omega

def ReachWrite (W V : eval.query.world.World) (root : Usize) : Prop :=
  V.reached = W.reached ∨ ∃ bit, TableWrite W.reached V.reached (root,0#usize,0#usize) bit

def ClassWrite (V : eval.query.world.World) (root d rows : Usize)
    (r : core.result.Result Bool eval.outcome.Place) : Prop :=
  match r with
  | .Err _ => True
  | .Ok found =>
    let key := (d,rows,if found then 1#usize else 0#usize)
    ∃ t x, TableWrite V.classes t key root ∧ ClassIndex t ∧ t.get key = ok (some x)

def ClassTrace (work : RootWork) (W : eval.query.world.World) (h : eval.heap.Heap)
    (root : Usize) : Prop :=
  ∃ one h1 d rows q siteSegs rowSegs,
    Normalized h root one h1 ∧ W.ctx.site h1 one = ok (some d) ∧ SegmentSpace h1 one siteSegs ∧
    eval.query.astep.key_rows h1 root = ok rows ∧ SegmentSpace h1 root rowSegs ∧
    W.root_reached h1 root d = ok q ∧ ReachTrace work W h1 root d ∧
    FundedReads (indices W) (W.classes,W.reached,q.2.1.renamer.memo,q.2.1.table.records.val) ∧
    ReachWrite W q.2.1 root ∧ q.2.1.classes = W.classes ∧
    ClassIndex W.reached ∧ ClassIndex q.2.1.reached ∧ ClassIndex W.classes ∧ ClassWrite q.2.1 root d rows q.1

end Lemma.Link.QueryWorld
