module
public import Proofs.Machine.BytesRawGather
public import Proofs.Steps.ListsBMerge
public import Proofs.Steps.GrowWalk

/-! Each width of sorted_positions builds a new order from scratch. The
two cursors of a merge count the pushes into this pass, including ties. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.orders

namespace Lemma.Machine.GlobalBytes

abbrev OrderCursor := alloc.vec.Vec Usize × Usize × Usize
abbrev orderMergeBody (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (order : alloc.vec.Vec Usize)
    (mid stop : Usize) (z : OrderCursor) :=
  sorted_positions_loop1_loop0_loop0.body h d vs order mid stop z.1 z.2.1 z.2.2

def MergeRun (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (order : alloc.vec.Vec Usize)
    (mid stop : Usize) (z : OrderCursor) (out : alloc.vec.Vec Usize) :=
  History (orderMergeBody h d vs order mid stop) (fun x _ =>
    x.1.val.length + mid.val = x.2.1.val + x.2.2.val ∧ x.1.val.length ≤ stop.val ∧
    GraphRoom x.1.val.length idBytes) z out ∧ out.val.length = stop.val

theorem mergeRun {h d vs order mid stop v start out}
    (cap : stop.val ≤ 2^30) (lo : start.val ≤ mid.val) (hi : mid.val ≤ stop.val)
    (size : v.val.length = start.val)
    (run : sorted_positions_loop1_loop0_loop0 h d vs order v mid stop start mid = ok out) :
    MergeRun h d vs order mid stop (v,start,mid) out := by
  refine historyOfCall (fun z : OrderCursor => z.2.1.val ≤ mid.val ∧ z.2.2.val ≤ stop.val ∧
      z.1.val.length + mid.val = z.2.1.val + z.2.2.val)
    (fun w => w.val.length = stop.val) run ⟨lo,hi,by simp [size]⟩ ?_
  rintro ⟨w,a,b⟩ ⟨left,right,used⟩ r body
  dsimp only at left right used
  refine ⟨⟨used,by dsimp only; omega,rawRoom (by dsimp only; omega) (by decide)⟩,?_⟩
  have advance {u : alloc.vec.Vec Usize} {x i j : Usize} (push : w.push x = ok u)
      (inc : i + 1#usize = ok j) : u.val.length = w.val.length+1 ∧ j.val = i.val+1 :=
    ⟨by simp [Replay.vec_push_ok_val push],by simpa using (usize_add_eq_ok.mp inc).2⟩
  dsimp only [orderMergeBody,sorted_positions_loop1_loop0_loop0.body] at body
  by_cases ha : a < mid <;> by_cases hb : b < stop <;> by_cases eq : b = stop <;>
    try (exfalso; scalar_tac)
  all_goals
    simp only [ha,hb,↓reduceIte] at body
    try simp only [eq,↓reduceIte] at body
    first
    | (cases Result.ok_injective body; scalar_tac)
    | (obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
       try
         iterate 4 obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
         split at body
       all_goals
         obtain ⟨u,push,body⟩ := (bind_eq_ok ..).mp body
         obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
         cases Result.ok_injective body
         obtain ⟨len,step⟩ := advance push inc
         scalar_tac)

abbrev passBody (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (n : Usize)
    (order : alloc.vec.Vec Usize) (width : Usize) (z : RawCursor Usize) :=
  sorted_positions_loop1_loop0.body h d vs n order width z.1 z.2

def PassVisit (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (n : Usize)
    (order : alloc.vec.Vec Usize) (z : RawCursor Usize)
    (r : ControlFlow (RawCursor Usize) (alloc.vec.Vec Usize)) :=
  z.1.val.length = z.2.val ∧ z.2.val ≤ n.val ∧ GraphRoom z.1.val.length idBytes ∧
  match r with
  | .done _ => True
  | .cont (v,stop) => ∃ mid, MergeRun h d vs order mid stop (z.1,z.2,mid) v

theorem mergePass {h d vs n order width out} (cap : n.val ≤ 2^30)
    (run : sorted_positions_loop1_loop0 h d vs n order width (alloc.vec.Vec.new _) 0#usize = ok out) :
    History (passBody h d vs n order width) (PassVisit h d vs n order) (alloc.vec.Vec.new _,0#usize)
      out ∧ out.val.length = n.val := by
  refine historyOfCall (fun z => z.1.val.length = z.2.val ∧ z.2.val ≤ n.val)
    (fun y => y.val.length = n.val) run (by simp) ?_
  rintro ⟨v,i⟩ ⟨size,le⟩ r body
  dsimp only at size le
  have room := rawRoom (show v.val.length ≤ 2^30 by omega) (show idBytes ≤ 16 by decide)
  dsimp only [passBody,sorted_positions_loop1_loop0.body] at body
  split at body
  · obtain ⟨x,sub,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨mid,get,body⟩ := (bind_eq_ok ..).mp body
    have m := spec_at (Merge.run_end_spec i width n x (usize_sub_eq_ok.mp sub).2 le) get
    obtain ⟨y,sub',body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨stop,get',body⟩ := (bind_eq_ok ..).mp body
    have e := spec_at (Merge.run_end_spec mid width n y (usize_sub_eq_ok.mp sub').2 (by omega)) get'
    obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have walk := mergeRun (by omega) (by omega) (by omega) size add
    exact ⟨⟨size,le,room,mid,walk⟩,walk.2,by dsimp only; omega⟩
  cases Result.ok_injective body
  exact ⟨⟨size,le,room,trivial⟩,by scalar_tac⟩

abbrev initialOrder (n : Usize) (z : RawCursor Usize) :=
  sorted_positions_loop0.body n z.1 z.2
abbrev widthBody (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (z : RawCursor Usize) :=
  sorted_positions_loop1.body h d vs vs.len z.1 z.2

def WidthVisit (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (z : RawCursor Usize)
    (r : ControlFlow (RawCursor Usize) (alloc.vec.Vec Usize)) :=
  z.1.val.length = vs.val.length ∧ GraphRoom z.1.val.length idBytes ∧
  match r with
  | .done _ => True
  | .cont (y,_) => History (passBody h d vs vs.len z.1 z.2) (PassVisit h d vs vs.len z.1)
      (alloc.vec.Vec.new _,0#usize) y

def OrderPath (h : eval.heap.Heap) (d : Bool) (vs : Slice Usize) (v : alloc.vec.Vec Usize) :=
  sorted_positions h d vs = ok v ∧ ∃ first,
    CountedPushPath (initialOrder vs.len) vs.val.length idBytes (alloc.vec.Vec.new _) first ∧
    History (widthBody h d vs) (WidthVisit h d vs) (first,1#usize) v ∧ v.val.length = vs.val.length

theorem orderPath {h d vs v} (cap : vs.val.length ≤ 2^30)
    (call : sorted_positions h d vs = ok v) : OrderPath h d vs v := by
  refine ⟨call,?_⟩
  unfold sorted_positions at call
  obtain ⟨first,build,run⟩ := (bind_eq_ok ..).mp call
  have initial : CountedPushPath (initialOrder vs.len) vs.val.length idBytes (alloc.vec.Vec.new _) first := by
    refine pushPathOf (by simpa) (by decide) build ?_
    intro u i r body
    dsimp only [initialOrder,sorted_positions_loop0.body] at body
    split at body
    · obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  refine ⟨first,initial,?_⟩
  refine historyOfCall (fun z => z.1.val.length = vs.val.length)
    (fun y => y.val.length = vs.val.length) run (by simpa using initial.2.1) ?_
  rintro ⟨order,width⟩ len r body
  dsimp only at len
  have room := rawRoom (len.le.trans cap) (show idBytes ≤ 16 by decide)
  dsimp only [widthBody,sorted_positions_loop1.body] at body
  split at body
  · obtain ⟨y,merge,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨half,-,body⟩ := (bind_eq_ok ..).mp body
    have walk := mergePass (by simpa using cap) merge
    split at body
    · obtain ⟨w,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨⟨len,room,walk.1⟩,by simpa using walk.2⟩
    cases Result.ok_injective body
    exact ⟨⟨len,room,walk.1⟩,by simpa using walk.2⟩
  cases Result.ok_injective body
  exact ⟨⟨len,room,trivial⟩,len⟩

end Lemma.Machine.GlobalBytes
