module
public import Specification.Ir.LazyStorage
public import Proofs.ExecutionWords
public import Proofs.Reasons.BinderHost

/-! Storage for a vector of lazy operands. Its elements are built left
to right. No allocation of the permanent range is needed on a hit. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word count : Usize}
    {g : Growth} {capacity a b : Nat} {h out : heap.Heap} {d : heap.Draft} {id : Usize}
    {region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)}

structure Collector (T : Type) (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T))
    (cell word header stride : Usize) (size : Nat) : Prop where
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  headerSize : header.val ≤ 24
  itemSize : stride.val ≤ size
  fresh : FreshHost T host m live stride
  bare : ∀ {s events} {h : heap.Heap} (d : heap.Draft), live s events → Passed m events →
    h.cells.val.length + 2 ≤ Usize.max → ∃ g cap,
    CellRoom cap g cell word host m live s events h d []
  payload : ∀ {s events} {h : heap.Heap} {d count} {ops : heap.Payload T},
    PayloadLaw ops region d count (region h) → live s events → Passed m events →
    h.cells.val.length + 2 ≤ Usize.max → ∃ g cap a b,
    (h.find d = ok none → ChunkHost a b header stride host m live s events (region h) count) ∧
    CellRoom cap g cell word host m live s events h d (rangeWrites a b header stride (region h) count)

/-- Storage writes during collection. A refusal can occur
before the last element, including during an index enlargement. -/
inductive Collection (bound length size : Nat) : List Event → Prop where
  | empty : Collection bound length size []
  | start {stride : Nat} (small : stride ≤ size) :
      Collection bound length size (freshEvents length stride)
  | bare {h : heap.Heap} {d g cap} {cell word : Usize}
      (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8)
      (le : h.cells.val.length ≤ bound) :
      Collection bound length size (bareEvents cap [] g cell word h d)
  | finish {T : Type} {chunks : alloc.vec.Vec (alloc.vec.Vec T)}
      {h : heap.Heap} {d g cap a b} {header stride cell word count : Usize}
      (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8)
      (headerSize : header.val ≤ 24) (itemSize : stride.val ≤ size)
      (le : h.cells.val.length ≤ bound) (few : chunks.val.length ≤ h.cells.val.length)
      (len : count.val = length) :
      Collection bound length size (bareEvents cap (rangeWrites a b header stride chunks count)
        g cell word h d)
  | append {xs ys} : Collection bound length size xs → Collection bound length size ys →
      Collection bound length size (xs ++ ys)

theorem Collection.mono {bound limit length size events}
    (record : Collection bound length size events) (le : bound ≤ limit) :
    Collection limit length size events := by
  induction record with
  | empty => exact .empty
  | start small => exact .start small
  | bare cs ws fits => exact .bare cs ws (fits.trans le)
  | finish cs ws hs ss fits few len => exact .finish cs ws hs ss (fits.trans le) few len
  | append _ _ left right => exact .append left right

theorem Collection.layout {bits bound length size events}
    (record : Collection bound length size events)
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 length * size < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | start small =>
    have ok := lt_of_le_of_lt (Nat.mul_le_mul (le_max_right _ length) small) items
    unfold freshEvents
    split <;> simp [Addressable,ok]
  | bare cs ws le => exact bare_layout (by omega) cs ws
  | @finish T chunks h d g cap a b header stride cell word count cs ws hs ss le few len =>
    have simple := bare_layout (capacity := cap) (draft := d) (g := g) (h := h)
      (bits := bits) (by omega) cs ws
    unfold bareEvents cellStorage at simple ⊢
    split
    · simp [Addressable]
    next miss =>
      rw [ite_eq_right miss,List.nil_append] at simple
      refine Addressable.append (range_layout ?_ ?_) simple
      · have := Nat.mul_le_mul (Nat.add_le_add_right few 1) hs
        omega
      · rw [len]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ss) items
  | append _ _ left right => exact Addressable.append left right

end Lemma.Ir.Execution
