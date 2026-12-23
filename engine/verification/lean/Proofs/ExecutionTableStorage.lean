module
public import Proofs.ExecutionTableRanges
public import Proofs.ExecutionConflict

/-! Storage for a table cell and its two lookup indexes. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Merge

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}

structure TableHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    extends ConflictHost host m live where
  pairs : Usize
  pairSize : pairs.val ≤ 16
  positions : SlotsAt (Usize × Usize) host m live pairs
  registry : Usize
  registrySize : registry.val ≤ 168
  indexes : SlotsAt keyed.KeyedIndex host m live registry
  chunkHeader : Usize
  headerBytes : chunkHeader.val ≤ 24
  record : Usize
  recordBytes : record.val ≤ 24
  rowChunks : ∀ {s events} (h : heap.Heap) (count : Usize), live s events → Passed m events →
    ∃ a b, ChunkHost a b chunkHeader record host m live s events h.rows count
  idChunks : ∀ {s events} (h : heap.Heap) (count : Usize), live s events → Passed m events →
    ∃ a b, ChunkHost a b chunkHeader word host m live s events h.ids count

abbrev TableCost (bound n values word : Nat) :=
  TableWrites (ConflictCost (max n values) word) (PayloadWrites bound n 24) (PayloadWrites bound values 8)
    (fun xs => ∃ (g : Growth) (k size : Nat), k ≤ bound ∧ size ≤ 168 ∧ xs = g.push size k)
    (Collection bound 0 4) (MergeWrites (bound + 1))

private theorem map_room {bound limit work : Nat}
    (room : (bound + 1) * 168 < limit) (items : max 65536 work * 24 < limit) :
    (bound + 2) * 96 < limit ∧ 16 * 8 < limit := by
  constructor <;> omega

theorem table_layout {bits bound n values word writes work}
    (c : TableCost bound n values word writes) (width : word ≤ 8)
    (rows : n ≤ work) (ids : values ≤ work)
    (room : (bound + 1) * 168 < 2 ^ (bits - 1))
    (steps : (work + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 24 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  have build {xs} (h : ConflictCost (max n values) word xs) :=
    conflict_layout h width (max_le rows ids) steps (by clear * - room items steps rows ids; omega)
  have column {xs} (h : PayloadWrites bound n 24 xs) :=
    h.layout (bits := bits) (by clear * - room items steps rows ids; omega) (by clear * - room items steps rows ids; omega)
  have fields {xs} (h : PayloadWrites bound values 8 xs) :=
    h.layout (bits := bits) (by clear * - room items steps rows ids; omega) (by clear * - room items steps rows ids; omega)
  have registry {xs} (h : ∃ (g : Growth) (k size : Nat), k ≤ bound ∧ size ≤ 168 ∧ xs = g.push size k) :
      Addressable bits xs := by
    obtain ⟨g,k,size,few,small,rfl⟩ := h
    exact g.push_layout (lt_of_le_of_lt (Nat.mul_le_mul (by omega) small) room)
  have cell {xs} (h : Collection bound 0 4 xs) :=
    h.layout (bits := bits) (by clear * - room items steps rows ids; omega) (by clear * - room items steps rows ids; omega)
  have mapping {xs} (h : MergeWrites (bound + 1) xs) :=
    h.layout (bits := bits) (map_room room items).1 (map_room room items).2
  cases c with
  | hit => simp [Addressable]
  | lookup a => exact build a
  | rowData a b => exact (build a).append (column b)
  | fieldData a b c => exact ((build a).append (column b)).append (fields c)
  | registrySlot a b c d => exact (((build a).append (column b)).append (fields c)).append (registry d)
  | cellSlot a b c d e =>
    exact ((((build a).append (column b)).append (fields c)).append (registry d)).append (cell e)
  | publish a b c d e f =>
    exact (((((build a).append (column b)).append (fields c)).append (registry d)).append
      (cell e)).append (mapping f)

end Lemma.Ir.Execution
