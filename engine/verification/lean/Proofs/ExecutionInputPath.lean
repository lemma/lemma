module
public import Specification.Ir.InputStorage
public import Proofs.ExecutionCells

/-! The table of request paths. Every accepted segment is either a hit
in the current heap or one new cell. Capacity can exceed length. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {cell word : Usize} {h : heap.Heap}

structure InputHeap (bits : Nat) (h : heap.Heap) : Prop extends RequestPaths h where
  root : PathRep h 0 []
  size : 4 * h.cells.val.length < 2 ^ (bits - 1)

structure PathHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (cell word : Usize) : Prop where
  width : m.bits = Usize.numBits
  cellSize : 4 ≤ cell.val ∧ cell.val ≤ 96
  wordSize : word.val ≤ 8
  storage : ∀ {s events h} (parent : Usize) (part : heap.Seg), live s events →
    Passed m events → InputHeap m.bits h → parent.val < h.cells.val.length →
    ∃ (g : Growth) (capacity : Nat), h.find (.PathPush parent part) = ok none →
      g.At host m live cell s events h.cells ∧
      4 * g.capacity h.cells.val.length < 2 ^ (m.bits - 1) ∧
      IndexCapacity capacity host m live word h (events ++ g.push cell.val h.cells.val.length)

theorem InputHeap.room (data : InputHeap m.bits h) (width : m.bits = Usize.numBits) :
    h.cells.val.length + 2 ≤ Usize.max := by
  have size := data.size
  have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have bits : m.bits = 32 ∨ m.bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases bits with eq | eq <;> rw [eq] at size lim <;> omega

theorem Passed.layout {n : Nat} (passed : Passed m prior)
    (event : Event.allocate n ∈ prior) : n < 2 ^ (m.bits - 1) := by
  obtain ⟨before,after,eq⟩ := List.append_of_mem event
  have success := passed before _ after eq
  by_contra bad
  simp [Event.check,bad] at success

/-- Only the immediate successor must fit. In particular a very long
sequence of hits never needs a bound on the number of segments visited. -/
theorem path_space {g : Growth} {capacity : Nat} {parent : Usize} {part : heap.Seg}
    (miss : h.find (.PathPush parent part) = ok none)
    (spare : 4 * g.capacity h.cells.val.length < 2 ^ (m.bits - 1))
    (stride : 4 ≤ cell.val)
    (passed : Passed m (prior ++ pathEvents capacity g cell word h parent part)) :
    4 * (h.cells.val.length + 1) < 2 ^ (m.bits - 1) := by
  by_cases need : g.capacity h.cells.val.length < h.cells.val.length + 1
  · have grew : Event.allocate ((h.cells.val.length+1) * cell.val) ∈
        prior ++ pathEvents capacity g cell word h parent part := by
      simp [pathEvents,bareEvents,cellStorage,miss,okOpt,Growth.push,appendEvents,need]
    have fits := passed.layout grew
    have := Nat.mul_le_mul_left (h.cells.val.length+1) stride
    omega
  · omega

def inputSegment : heap.Seg → Segment
  | .Position i => .position i.val
  | .Label i => .label i.val
  | .Application i => .application i.val

theorem inputSegment_rep {s : heap.Seg} (named : Key.Named [inputSegment s]) :
    SegRep s (inputSegment s) := by
  have a := named _ (List.mem_singleton_self _)
  cases s with
  | Position i => exact WordRep.of_val i
  | Label | Application => exact ⟨rfl,a⟩


/-- The state and event history of each completed path insertion, including
hits that share the same cell. The first state already includes any earlier
request storage. -/
inductive InputTrail (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (cell word : Usize)
    (initial : M) (start : List Event) (base : heap.Heap) :
    M → List Event → heap.Heap → Prop where
  | startAt : InputTrail host m live cell word initial start base initial start base
  | advance {s events h next out id} (parent : Usize) (part : heap.Seg)
      (g : Growth) (capacity : Nat) :
    InputTrail host m live cell word initial start base s events h →
    (h.find (.PathPush parent part) = ok none →
      g.At host m live cell s events h.cells ∧
      4 * g.capacity h.cells.val.length < 2 ^ (m.bits - 1) ∧
      IndexCapacity capacity host m live word h (events ++ g.push cell.val h.cells.val.length)) →
    h.try_path_push host parent part s = ok (.Ok id,out,next) →
    InputTrail host m live cell word initial start base next
      (events ++ pathEvents capacity g cell word h parent part) out

variable {base : heap.Heap} {initial : M} {start : List Event}

theorem InputTrail.prefix (trail : InputTrail host m live cell word initial start base state prior h) :
    start <+: prior := by
  induction trail with
  | startAt => exact List.prefix_refl _
  | advance _ _ _ _ _ _ _ ih => exact ih.trans (List.prefix_append _ _)

theorem InputHeap.step (access : PathHost host m live cell word)
    (data : InputHeap m.bits h) (alive : live state prior) (paid : Passed m prior)
    (trail : InputTrail host m live cell word initial start base state prior h)
    {parent : Usize} {key : Key} (atKey : PathRep h parent.val key)
    {part : heap.Seg} (named : Key.Named [inputSegment part]) :
    h.try_path_push host parent part state ⦃ r => match r.1 with
      | .Err reason => CellStop m prior (h.cells.val.length+1) reason
      | .Ok id => InputHeap m.bits r.2.1 ∧ HeapExtends h r.2.1 ∧
        r.2.1.cells.val.length ≤ h.cells.val.length+1 ∧
        PathRep r.2.1 id.val (key ++ [inputSegment part]) ∧
        ∃ events, InputTrail host m live cell word initial start base r.2.2 events r.2.1 ∧
          live r.2.2 events ∧ Passed m events ⦄ := by
  have room := data.room access.width
  obtain ⟨id,out,ordinary,ext,-,size,⟨c,atId,view⟩,hit,-⟩ :=
    heap_intern_spec h (.PathPush parent part) data.valid (fun bad => False.elim bad)
      room trivial (by simpa [draftParts] using atKey.lt) trivial trivial
  have path : PathRep out id.val (key ++ [inputSegment part]) :=
    (pathRep_iff_view atId view).mpr ⟨key,_,rfl,pathRep_mono ext atKey,inputSegment_rep named⟩
  have valid := data.toRequestPaths.push parent part atKey.lt room
  have call : cells.path_push h parent part = ok (id,out) := ordinary
  rw [call,spec_ok] at valid
  obtain ⟨g,capacity,storage⟩ := access.storage parent part alive paid data atKey.lt
  obtain ⟨next,⟨success,alive',paid'⟩ | ⟨reason,failure,stop⟩⟩ :=
    bare_same (d := .PathPush parent part) access.width alive paid trivial ordinary
      (fun miss => (storage miss).2.2) (fun miss => (storage miss).1)
  · change h.try_path_push host parent part state = ok (.Ok id,out,next) at success
    rw [success,spec_ok]
    refine ⟨⟨valid.1,pathRep_mono ext data.root,?_⟩,ext,size,path,_,
      .advance parent part g capacity trail storage success,alive',paid'⟩
    obtain ⟨found,find,post⟩ := spec_imp_exists (find_spec h (.PathPush parent part) data.valid.inv.index)
    cases found with
    | some idx =>
      obtain ⟨x,whereX,asPart⟩ := post
      rw [hit ⟨idx.val,x,whereX,asPart⟩]
      exact data.size
    | none =>
      have fits := path_space (g := g) (capacity := capacity) (word := word)
        find (storage find).2.1 access.cellSize.1 paid'
      change 4 * out.cells.val.length < 2 ^ (m.bits - 1)
      omega
  · change h.try_path_push host parent part state = ok (.Err reason,h,next) at failure
    rw [failure,spec_ok]
    exact ⟨prior,_,List.prefix_refl _,paid,stop,
      fun room => bare_layout room access.cellSize.2 access.wordSize⟩

end Lemma.Ir.Execution
