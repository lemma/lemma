module
public import Proofs.ExecutionStrict
public import Proofs.Steps.OrderCalls

/-! A completed scan reserves reads and outcomes for its prefix. Strict
operators also reserve one thunk per row. Sorting and filtering propagate
all causes or return at most as many thunks as they read. -/

@[expose] public section

namespace Lemma.Ir.Execution

inductive BodyWrites (bound limit : Nat) : List Event → Prop where
  | none : BodyWrites bound limit []
  | scan {writes} : Collection (bound + 2) 0 8 writes → BodyWrites bound limit writes
  | buffer {stride n} : stride ≤ 16 → n ≤ limit + 1 →
      BodyWrites bound limit (freshEvents n stride)
  | result {writes} : JunctionWrites bound 0 writes → BodyWrites bound limit writes
  | append {xs ys} : BodyWrites bound limit xs → BodyWrites bound limit ys →
      BodyWrites bound limit (xs ++ ys)

theorem BodyWrites.layout {bits bound limit work writes}
    (c : BodyWrites bound limit writes) (start : bound ≤ limit) (le : limit ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 8 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  induction c with
  | none => simp [Addressable]
  | scan cost =>
    have room := Nat.add_le_add_right (start.trans le) 3
    have ok : (bound + 2 + 1) * 96 < 2 ^ (bits - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right 96 (room.trans (Nat.le_succ _))) cells
    exact cost.layout ok
      (lt_of_le_of_lt (Nat.mul_le_mul_right 8 (max_le_max le_rfl (Nat.zero_le work))) items)
  | @buffer stride n small len =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul len small)
      (show (limit + 1) * 16 < 2 ^ (bits - 1) by clear items; omega)
    unfold freshEvents
    split <;> simp [Addressable,fits]
  | result cost =>
    exact cost.layout (start.trans le) (by clear items; omega) (by clear items; omega)
      (by assumption)
  | append _ _ left right => exact Addressable.append left right

open Lemma.Link.Merge

theorem sort_layout {n stride writes bits work}
    (c : SortWrites n stride writes) (size : stride ≤ 8) (le : n ≤ work)
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  induction c with
  | empty => simp [Addressable]
  | positions few =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul (few.trans le) size)
      (show work * 8 < 2 ^ (bits - 1) by omega)
    unfold freshEvents
    split <;> simp [Addressable,fits]
  | compare cost => exact comparison_layout cost (by omega)
  | append _ _ left right => exact Addressable.append left right

inductive SelectionWrites (bound limit : Nat) : List Event → Prop where
  | bodies {writes} : BodyWrites bound limit writes → SelectionWrites bound limit writes
  | operands {n writes} : n ≤ limit → StrictWrites bound n writes → SelectionWrites bound limit writes
  | sort {n stride writes} : n ≤ limit → stride ≤ 8 → SortWrites n stride writes →
      SelectionWrites bound limit writes
  | keep {n writes} : n ≤ limit → Collection bound n 8 writes → SelectionWrites bound limit writes
  | append {xs ys} : SelectionWrites bound limit xs → SelectionWrites bound limit ys →
      SelectionWrites bound limit (xs ++ ys)

theorem SelectionWrites.layout {bits bound limit work writes}
    (c : SelectionWrites bound limit writes) (start : bound ≤ limit) (le : limit ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  induction c with
  | bodies body => exact body.layout start le cells (by omega)
  | operands n writes => exact writes.layout (start.trans le) (by omega) (by omega) items
  | sort n size writes => exact sort_layout writes size (n.trans le) items
  | keep n writes => exact writes.layout (by omega) (by omega)
  | append _ _ left right => exact Addressable.append left right

end Lemma.Ir.Execution
