module
public import Proofs.ExecutionArithmetic
public import Proofs.ExecutionQuantifierStorage

/-! A sum starts by interning its zero. A product starts from an
existing value. Each arithmetic step consumes one row. Only the last
accumulator and a possible failure reach the heap. -/
@[expose] public section

open Aeneas Aeneas.Std Lemma.Link

namespace Lemma.Ir.Execution

theorem FoldApplication.layout {bits stride events}
    (call : FoldApplication stride (2 * measureLimit) events)
    (size : stride ≤ 16) (width : bits = Usize.numBits) : Addressable bits events := by
  cases call with
  | start receipt => exact receipt.layout size width
  | next bound input op =>
    have room := arithmetic_dimensions width
    exact (input.layout size (by omega) room).append (op.layout size bound room)

theorem FoldPrefix.layout {bits stride n events}
    (cost : FoldPrefix stride (2 * measureLimit) n events)
    (size : stride ≤ 16) (width : bits = Usize.numBits) : Addressable bits events := by
  induction cost with
  | empty => simp [Addressable]
  | take call _ rest => exact (call.layout size width).append rest

/-- A rejected intermediate result can occupy one cell before the
source is written. On a hit or an immediate failure no new cell is needed. -/
inductive FoldExit (bound : Nat) : List Event → Prop where
  | result {events} : ArithmeticValue bound events → FoldExit bound events
  | failure {n xs ys} : n ≤ bound + 1 → ArithmeticValue bound xs →
      StrictWrites n 0 ys → FoldExit bound (xs ++ ys)

theorem FoldExit.empty {bound : Nat} : FoldExit bound [] := .result (.inl .empty)

def FoldCost (stride bound count : Nat) (events : List Event) : Prop :=
  ∃ steps tail, FoldPrefix stride (2 * measureLimit) count steps ∧
    FoldExit bound tail ∧ events = steps ++ tail

theorem FoldCost.last {stride bound count events} (exit : FoldExit bound events) :
    FoldCost stride bound count events := ⟨[],_,.empty,exit,rfl⟩

theorem FoldCost.prepend {stride bound count events writes}
    (head : FoldApplication stride (2 * measureLimit) events)
    (tail : FoldCost stride bound count writes) :
    FoldCost stride bound (count + 1) (events ++ writes) := by
  obtain ⟨xs,ys,first,last,rfl⟩ := tail
  exact ⟨_,ys,.take head first,last,(List.append_assoc ..).symm⟩

theorem FoldCost.layout {bits stride bound count work events}
    (cost : FoldCost stride bound count events)
    (size : stride ≤ 16) (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1)) : Addressable bits events := by
  obtain ⟨xs,ys,first,last,rfl⟩ := cost
  refine (first.layout size width).append ?_
  cases last with
  | result value => exact value.layout width le (by omega)
  | failure growth value fault =>
    have := arithmetic_dimensions width
    exact (value.layout width le (by omega)).append
      (fault.layout (work := work + 1) (by omega) (by omega) cells (by omega))

inductive AggregateWrites (bound count : Nat) : List Event → Prop where
  | empty {xs} : StrictWrites bound 2 xs → AggregateWrites bound count xs
  | zero {xs} : ArithmeticValue bound xs → AggregateWrites bound count xs
  | sum {stride n xs ys} : stride ≤ 16 → n ≤ bound + 1 → ArithmeticValue bound xs →
      FoldCost stride n count ys → AggregateWrites bound count (xs ++ ys)
  | product {stride xs} : stride ≤ 16 → FoldCost stride bound (count - 1) xs →
      AggregateWrites bound count xs

inductive FoldStepWrites (bound limit : Nat) : List Event → Prop where
  | initial {xs} : SelectionWrites bound limit xs → FoldStepWrites bound limit xs
  | finish {xs ys n} : n ≤ limit → SelectionWrites bound limit xs → AggregateWrites bound n ys →
      FoldStepWrites bound limit (xs ++ ys)

theorem FoldStepWrites.layout {bits bound limit work events}
    (cost : FoldStepWrites bound limit events)
    (width : bits = Usize.numBits) (start : bound ≤ limit) (le : limit ≤ work)
    (cells : (work + 5) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) : Addressable bits events := by
  have within := start.trans le
  cases cost with
  | initial reads => exact reads.layout start le (by omega) items
  | finish _ reads charges =>
    refine (reads.layout start le (by omega) items).append ?_
    cases charges with
    | empty cost =>
      clear width
      have enough : 32 < 2 ^ (bits - 1) := by omega
      exact cost.layout within enough (by omega) items
    | zero cost => exact cost.layout width within (by omega)
    | sum size growth first rest =>
      exact (first.layout width within (by omega)).append
        (rest.layout (work := work + 1) size width (by omega) cells)
    | product size rest => exact rest.layout size width within (by omega)

end Lemma.Ir.Execution
