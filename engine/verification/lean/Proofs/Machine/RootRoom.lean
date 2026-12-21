module
public import Proofs.Machine.Work
public import Proofs.Encode.Exists
public import Proofs.Memo.Storage
public import Specification.Ir.EvalStorage

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Machine

/-- Each distinct root member has an entry whose frame carries its label.
This accounts for frames even when two members use the same expression. -/
theorem rootMembers_le_entries {c : Ctx} {E : List Entry}
    (setup : Setup c c.ann) (law : EvalLaw c E) : rootMembers c ≤ E.length := by
  unfold rootMembers
  cases hd : c.prog.definitions[c.prog.root]? with
  | none => exact Nat.zero_le _
  | some d =>
    have labels := (setup.planned.htyped.2.2 _ _ hd).1.1
    have distinct := labels.map (f := @some Nat) (fun _ _ h => Option.some.inj h)
    have smaller : ((d.members.map (·.label)).map some).Subperm
        (E.map (fun e => e.place.frame.owner)) := by
      refine distinct.subperm ?_
      intro o ho
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ho
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
      obtain ⟨e,he,eq⟩ := law.2.1 _ ⟨d,m,hd,hm,rfl⟩
      exact List.mem_map.mpr ⟨e,he,by rw [eq]; rfl⟩
    simpa using smaller.length_le

/-- Before the last frame the heap holds the distinct request paths, the
root instance and at most one frame per earlier member. The 96 byte cell
charge also covers the chunk headers and either hash index. -/
theorem root_cells_fit {c : Ctx} {E : List Entry} {bits : Nat}
    (setup : Setup c c.ann) (law : EvalLaw c E)
    (width : bits = Usize.numBits) (work : 64 * machineWork c E < 2 ^ bits) :
    (c.requestPaths + rootMembers c + 1) * 96 < 2 ^ (bits - 1) := by
  have platform : bits = 32 ∨ bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  have half : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have base : 96 < 2 ^ (bits - 1) := by
    rcases platform with h | h <;> rw [h] <;> decide
  have roots := rootMembers_le_entries setup law
  unfold machineWork answerWork Ctx.requestWork at work
  omega

/-- A cell insertion and the empty argument range fit separately. Reuse
of existing capacity can remove any of these requests. -/
theorem root_storage_layout {c : Ctx} {E : List Entry} {bits : Nat}
    (setup : Setup c c.ann) (law : EvalLaw c E)
    (width : bits = Usize.numBits) (work : 64 * machineWork c E < 2 ^ bits)
    {cells chunks slots cell word chunk : Nat}
    (cellSize : cell ≤ 96) (wordSize : word ≤ 8) (headSize : chunk ≤ 24)
    (paths : cells ≤ c.requestPaths + rootMembers c) (heads : chunks ≤ cells)
    (args g : Growth) (capacity : Nat) (last found : Option Nat) :
    Addressable bits (cellStorage (emptyArgumentStorage args chunk chunks last)
      g cell word cells slots capacity (Lemma.Bytes.grownSlots slots) found) := by
  have room := root_cells_fit setup law width work
  have dense : (cells + 1) * cell < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) cellSize) room
  have index : 4 * (cells + 1) * word < 2 ^ (bits - 1) := by
    have := Nat.mul_le_mul_left (4 * (cells + 1)) wordSize
    omega
  unfold cellStorage
  split
  · simp [Addressable]
  apply Addressable.append
  · unfold emptyArgumentStorage
    split
    · simp [Addressable]
    exact args.push_layout (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) room)
  · apply Addressable.append (g.push_layout dense)
    split
    · have h := Lemma.Bytes.grownSlots_le slots
      have small := lt_of_le_of_lt (Nat.mul_le_mul_right word
        (show Lemma.Bytes.grownSlots slots ≤ 4 * (cells + 1) by omega)) index
      unfold bufferEvents
      split <;> simp [Addressable,small]
    · simp [Addressable]

theorem root_slots_bounds (slots count : Nat) (positive : 0 < slots) :
    2 * count ≤ rootSlots slots count ∧ slots ≤ rootSlots slots count ∧
      rootSlots slots count ≤ max slots (4 * count) := by
  rw [rootSlots]
  split
  · have := root_slots_bounds (2 * slots) count (by omega)
    omega
  · omega
termination_by 2 * count - slots
decreasing_by omega

/-- The outstanding target is unchanged when an insertion uses existing
slots or doubles the live index. Thus every intermediate size fits the
reservation and the final one uses the whole requested length. -/
theorem root_slots_step {used slots next total : Nat}
    (pos : 0 < slots) (more : used < total) (small : 4 * total ≤ Usize.max)
    (step : Lemma.Bytes.SlotsAdd used slots next) :
    rootSlots slots total = rootSlots next total ∧ next ≤ rootSlots slots total := by
  rcases step with ⟨_,rfl⟩ | ⟨lt,rfl⟩
  · exact ⟨rfl,(root_slots_bounds _ total pos).2.1⟩
  rw [Lemma.Bytes.grownSlots_of_le (by omega)]
  have same : rootSlots slots total = rootSlots (2 * slots) total := by
    rw [rootSlots,ite_eq_left ⟨pos,by omega⟩]
  exact ⟨same,by rw [same]; exact (root_slots_bounds _ _ (by omega)).2.1⟩

theorem root_slots_final {slots total : Nat} (fits : 2 * total ≤ slots) :
    rootSlots slots total = slots := by
  rw [rootSlots,ite_eq_right (by omega)]

/-- Each slot expansion follows the same sequence of doublings as
one insertion at a time. Neither unused capacity nor an already large
index creates a fresh allocation demand. -/
theorem root_heap_layout_for {c : Ctx} {bits paths cell chunk word : Nat}
    (room : (paths + rootMembers c + 1) * 96 < 2 ^ (bits - 1))
    (cellSize : cell ≤ 96) (headSize : chunk ≤ 24) (wordSize : word ≤ 8)
    (available headers capacity slots : Nat) (positive : 0 < slots) (backed : slots ≤ capacity) :
    Addressable bits (rootHeapStorage available headers capacity cell chunk word paths (rootMembers c) slots) := by
  have dense : (paths + rootMembers c + 1) * cell < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) cellSize) room
  have index : 4 * (paths + rootMembers c + 1) * word < 2 ^ (bits - 1) := by
    have := Nat.mul_le_mul_left (4 * (paths + rootMembers c + 1)) wordSize
    omega
  have header : chunk < 2 ^ (bits - 1) := by omega
  unfold rootHeapStorage
  refine Addressable.append (Addressable.append ?_ ?_) ?_
  · unfold appendEvents
    split <;> simp [Addressable,dense]
  · unfold appendEvents
    split <;> simp [Addressable,header]
  · unfold bufferEvents
    split
    · have := root_slots_bounds slots (paths + rootMembers c + 1) positive
      have small := lt_of_le_of_lt (Nat.mul_le_mul_right word
        (show rootSlots slots (paths + rootMembers c + 1) ≤ 4 * (paths + rootMembers c + 1)
          by omega)) index
      simp [Addressable,small]
    · simp [Addressable]

theorem root_heap_layout {c : Ctx} {E : List Entry} {bits : Nat}
    (setup : Setup c c.ann) (law : EvalLaw c E)
    (width : bits = Usize.numBits) (work : 64 * machineWork c E < 2 ^ bits)
    {paths cell chunk word : Nat} (cellSize : cell ≤ 96)
    (headSize : chunk ≤ 24) (wordSize : word ≤ 8) (inputs : paths ≤ c.requestPaths)
    (available headers capacity slots : Nat) (positive : 0 < slots) (backed : slots ≤ capacity) :
    Addressable bits (rootHeapStorage available headers capacity cell chunk word paths (rootMembers c) slots) := by
  have room := root_cells_fit setup law width work
  have dense := lt_of_le_of_lt (Nat.mul_le_mul_right 96
    (Nat.add_le_add_right (Nat.add_le_add_right inputs (rootMembers c)) 1)) room
  exact root_heap_layout_for (c := c) (bits := bits) (paths := paths) dense
    cellSize headSize wordSize available headers capacity slots positive backed

/-- The extra heap conditions disappear for encoded requests. The same
work bound suffices for both physical root layout and evaluation. -/
theorem root_return_room {c : Ctx} {E : List Entry} {bits paths : Nat}
    (setup : Setup c c.ann) (law : EvalLaw c E)
    (width : bits = Usize.numBits) (work : 64 * machineWork c E < 2 ^ bits)
    (size : paths ≤ c.requestPaths) :
    (paths + rootMembers c + 1) * 96 < 2 ^ (bits - 1) ∧
    64 * workFromCells c E paths < 2 ^ bits := by
  have := root_cells_fit setup law width work
  unfold workFromCells
  omega

/-- The representation witness has no unrelated heap cells. Its initial
paths and each subsequent root write fit under the same evaluation charge. -/
theorem encode_root_room {c : Ctx} {E : List Entry}
    (setup : Setup c c.ann) (law : EvalLaw c E) (fits : c.Fits)
    (work : 64 * machineWork c E < 2 ^ Usize.numBits) :
    ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap c d.heap ∧
      PlanSized d.program d.annotations c.prog c.ann ∧
      d.heap.cells.val.length = c.requestPaths ∧
      (d.heap.cells.val.length + rootMembers c + 1) * 96 < 2 ^ (Usize.numBits - 1) := by
  have req := lt_of_le_of_lt (Nat.mul_le_mul_left 64 (requestWork_le c E)) work
  obtain ⟨d,rep,init,sized,count⟩ :=
    Encode.encodeRequest_of_plan Encode.exists_planData c fits req
  exact ⟨d,rep,init,sized,count,by rw [count]; exact root_cells_fit setup law rfl work⟩

end Lemma.Machine
