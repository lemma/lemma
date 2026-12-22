module
public import Specification.Ir.MeasuredStorage
public import Proofs.ExecutionStrict

/-! A measured amount can reserve two chunks. Publishing either fresh
header is invisible to the ordinary insertion, even when both are new. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state next : M} {prior : List Event} {header stride cell word count : Usize}
    {a b : Nat} {h : heap.Heap} {ds : Slice (Usize × I64)}
    {number : heap.NumberDraft}

/-- A range request uses the actual capacity of its last chunk or a
new header and a single fresh buffer. -/
inductive PayloadWrites (bound length size : Nat) : List Event → Prop where
  | empty : PayloadWrites bound length size []
  | range {T : Type} {chunks : alloc.vec.Vec (alloc.vec.Vec T)}
      {a b} {header stride count : Usize}
      (headerSize : header.val ≤ 24) (itemSize : stride.val ≤ size)
      (few : chunks.val.length ≤ bound) (len : count.val ≤ length) :
      PayloadWrites bound length size (rangeWrites a b header stride chunks count)

theorem PayloadWrites.layout {bits bound length size events}
    (record : PayloadWrites bound length size events)
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 length * size < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | empty => simp [Addressable]
  | range hs ss few len =>
    refine range_layout ?_ ?_
    · have := Nat.mul_le_mul (Nat.add_le_add_right few 1) hs
      omega
    · exact lt_of_le_of_lt (Nat.mul_le_mul (max_le_max (le_refl _) len) ss) items

abbrev MeasuredCost (bound length : Nat) :=
  MeasuredWrites (PayloadWrites bound length 16) (PayloadWrites bound 2048 4) (Collection bound 0 4)

theorem MeasuredCost.layout {bits bound length events}
    (record : MeasuredCost bound length events)
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 length * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | hit => simp [Addressable]
  | dimensionOnly ds => exact ds.layout cells items
  | magnitudeOnly ds ns => exact (ds.layout cells items).append (ns.layout cells (by omega))
  | insert ds ns cs =>
    exact ((ds.layout cells items).append (ns.layout cells (by omega))).append (cs.layout cells (by omega))

def attachDimension (h : heap.Heap)
    (buffer : Option (alloc.vec.Vec (Usize × I64))) : Result heap.Heap := do
  match buffer with
  | none => ok h
  | some row =>
    let rows ← h.dims.push row
    ok {h with dims := rows}

def attachWords (h : heap.Heap) (buffer : Option (alloc.vec.Vec U32)) : Result heap.Heap := do
  match buffer with
  | none => ok h
  | some row =>
    let rows ← h.words.push row
    ok {h with words := rows}

theorem attach_dimension {buffer} {start : heap.Heap}
    (ready : ChunkReady host state start.dims ds.len a b next buffer)
    (same : h.dims = start.dims) (room : start.dims.val.length < Usize.max) (num : heap.NumberDraft) :
    ∃ withDims, attachDimension h buffer = ok withDims ∧ withDims.words = h.words ∧
      withDims.insert_new (.Amount num (.Dimension ds)) =
        h.insert_new (.Amount num (.Dimension ds)) := by
  rw [← same] at ready room
  cases ready with
  | keep => exact ⟨h,rfl,rfl,rfl⟩
  | add fresh =>
    obtain ⟨rows,insert,_⟩ := spec_imp_exists (alloc.vec.Vec.push_spec h.dims
      (alloc.vec.Vec.new (Usize × I64)) room)
    refine ⟨{h with dims := rows},by simp [attachDimension,insert],rfl,?_⟩
    have put := fresh_same (BuiltinCopy (Usize × I64))
      (left := ds) (right := Array.to_slice (Std.Array.empty (Usize × I64)))
      (by simp) fresh room insert
    have placed : heap.Heap.place {h with dims := rows} (.Amount num (.Dimension ds)) =
        h.place (.Amount num (.Dimension ds)) := by
      cases num with
      | Small x =>
        simp only [heap.Heap.place,heap.Heap.put_number,bind_ok,uncurry,heap.Heap.put_measure,
          lift_ok,put]
      | Large neg n d =>
        simp only [heap.Heap.place,heap.Heap.put_number,Std.bind_assoc]
        congr 1
        funext q
        cases q
        simp only [uncurry,bind_ok,heap.Heap.put_measure,lift_ok,put]
    simp only [heap.Heap.insert_new,placed]

theorem attach_words {buffer} {start : heap.Heap}
    (ready : ChunkReady host state start.words count a b next buffer)
    (same : h.words = start.words) (room : start.words.val.length < Usize.max)
    {d : heap.Draft} (range : WordRange d count) :
    ∃ withWords, attachWords h buffer = ok withWords ∧ withWords.insert_new d = h.insert_new d := by
  rw [← same] at ready room
  cases ready with
  | keep => exact ⟨h,rfl,rfl⟩
  | add fresh =>
    obtain ⟨rows,insert,_⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec h.words (alloc.vec.Vec.new U32) room)
    exact ⟨{h with words := rows},by simp [attachWords,insert],add_before_insert range fresh room insert⟩


/-- The compact form needs no new words. For the large form the
reservation covers both magnitudes in their original order. -/
inductive ReservedMagnitude (host : storage.Storage M) (h : heap.Heap) (d : heap.Draft) :
    Option (alloc.vec.Vec U32) → Prop where
  | none : ReservedMagnitude host h d none
  | words {buffer initial finish count a b} : WordRange d count →
      ChunkReady host initial h.words count a b finish buffer → ReservedMagnitude host h d buffer

theorem StrictHost.measured_space (buf : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {bound : Nat} {id : Usize} {out : heap.Heap}
    (few : ChunksFew h) (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    (intern : h.intern (.Amount number (.Dimension ds)) = ok (id,out))
    (miss : h.find (.Amount number (.Dimension ds)) = ok none)
    {before after : M} {dimensions words}
    (ready : ChunkReady host before h.dims ds.len a b after dimensions)
    (digits : ReservedMagnitude host h (.Amount number (.Dimension ds)) words) :
    ∃ writes, Collection bound 0 4 writes ∧ ∃ t,
      (∃ h1 h2 h3, h.try_cell_space host state = ok (.Ok (),h1,t) ∧
        attachDimension h1 dimensions = ok h2 ∧ attachWords h2 words = ok h3 ∧
        h3.insert_new (.Amount number (.Dimension ds)) = ok (id,out) ∧
        live t (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_cell_space host state = ok (.Err reason,h,t) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨growth,cap,physical⟩ :=
    buf.magnitudes.bare (h := h) (.Amount number (.Dimension ds)) here paid room
  have space := cell_space_same (g := growth) (capacity := cap) (cell := buf.cell) (word := buf.word) width here paid intern miss
    (by simpa using physical.slots miss)
    (by simpa using physical.cells miss state (by simpa using here))
  have charge : Collection bound 0 4 (newCellEvents cap growth buf.cell buf.word h) := by
    have base := Collection.bare (length := 0) (size := 4) (cap := cap) (g := growth)
      (d := .Amount number (.Dimension ds)) buf.magnitudes.cellSize buf.magnitudes.wordSize small
    simpa [bareEvents,cellStorage,miss,okOpt,newCellEvents] using base
  obtain ⟨t,⟨h1,reserve,grew,write,alive,grants⟩ | refusal⟩ := space
  · have same : h1.dims = h.dims ∧ h1.words = h.words := by
      rcases grew with rfl | grow
      · exact ⟨rfl,rfl⟩
      obtain ⟨_,rfl⟩ := grow_index_only grow
      exact ⟨rfl,rfl⟩
    obtain ⟨h2,push,keep,eq⟩ := attach_dimension ready same.1
      (by have := few.2.2.1; omega) number
    refine ⟨_,charge,t,.inl ?_⟩
    cases digits with
    | none => exact ⟨h1,h2,h2,reserve,push,rfl,eq.trans write,alive,grants⟩
    | words range prepared =>
      obtain ⟨h3,more,eq'⟩ := attach_words prepared (keep.trans same.2)
        (by have := few.2.1; omega) range
      exact ⟨h1,h2,h3,reserve,push,more,eq'.trans (eq.trans write),alive,grants⟩
  · exact ⟨_,charge,t,.inr refusal⟩

end Lemma.Ir.Execution
