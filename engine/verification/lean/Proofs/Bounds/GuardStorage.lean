module
public import Proofs.Bounds.GuardSolver
public import Proofs.Bounds.GuardTraffic
public import Proofs.Table.Slots

/-! The ordinary 64-fold index allowance covers the scans, the candidate
merges and their table growth. Checked allocation layout is separate
from index arithmetic. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Aeneas.Std Lemma.Link Lemma.eval Lemma.Size QueryTable QueryRequired

variable {c : Ctx} {es : List Entry} {d : Region c} {π : Place}
  {h g : heap.Heap} {ms : query.machine.Requireds} {initial : Nat}

/-- A common capacity for a probe scan, active votes, and a candidate
set merged with one further row. -/
noncomputable def guardLimit (initial : Nat) (c : Ctx) (π : Place) :=
  3 * (initial + requiredCost c π)

structure GuardRoom {c : Ctx} (initial : Nat) (d : Region c) (es : List Entry)
    (π : Place) (h : heap.Heap) (ms : query.machine.Requireds) : Prop where
  outside : ms.sets.val.length + 1 ≤ initial + requiredCost c π
  traffic : activeTraffic d es ≤ requiredCost c π
  probes : h.cells.val.length + probeCells d es es.length + 1 ≤ guardLimit initial c π
  candidates : ∀ n ≤ h.cells.val.length + probeCells d es es.length,
    n + n ≤ guardLimit initial c π
  parts : c.prog.mostParts ≤ guardLimit initial c π
  heap : guardLimit initial c π ≤ heapRoom
  index : guardLimit initial c π + 2 ≤ Usize.max
  slots : max 16 (4 * guardLimit initial c π) ≤ Usize.max

theorem guard_room (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π)
    (kept : h.cells.val.length + (ms.sets.val.length + 1) ≤ initial + requiredCost c π)
    (room : 64 * (initial + requiredCost c π) < 2 ^ Usize.numBits) :
    GuardRoom initial d es π h ms := by
  have work := active_budget setup law start cover
  have parts := inspection_budget c π
  have cap := usize_max_lt room
  unfold Full at cap
  have big : 16 ≤ Usize.max := by scalar_tac
  constructor <;> first | omega | (unfold guardLimit; omega)

theorem GuardRoom.candidate_space (room : GuardRoom initial d es π h ms)
    (growth : g.cells.val.length ≤ h.cells.val.length + probeCells d es es.length) :
    g.cells.val.length + g.cells.val.length ≤ guardLimit initial c π :=
  room.candidates _ growth

/-- Prefixes of candidate insertion retain distinct path IDs. A repeated
key can be offered from many rows but occupies just one position. -/
theorem GuardRoom.candidate_index (room : GuardRoom initial d es π h ms)
    (growth : g.cells.val.length ≤ h.cells.val.length + probeCells d es es.length)
    {s : query.table.IdSet} {xs : List Nat} (ids : IdSetRep s xs)
    (paths : ∀ n ∈ xs, ∃ k, PathRep g n k) :
    s.items.val.length + g.cells.val.length + 2 ≤ Usize.max ∧
    max 16 (4 * s.index.entries.val.length) ≤ Usize.max := by
  have count := ids_length_le ids.2.1 paths
  have enough := room.candidate_space growth
  have entries := idSetRep_entries ids
  have slot := room.slots
  have index := room.index
  rw [idSetRep_length ids]
  omega

end Lemma.Ir.Execution.Conditions
