module
public import Specification.Ir.SuppliedUnitStorage
public import Proofs.ExecutionUnitCost
public import Proofs.ExecutionRows

/-! A supplied value can name a long path repeatedly. The checked
path count includes one possible pending member per factor. There
can also be one size read per factor. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev OperandCost (bound : Nat) (events : List Event) : Prop :=
  ∃ n ≤ 2 * stepRoom, StrictWrites bound n events

abbrev FactorCost (bound : Nat) :=
  FactorWrites (OperandCost bound) (Collection bound 0 8)
    (fun events => ∃ n ≤ bound, StrictWrites n (6 * bound) events)

abbrev NamedAmountCost (bits bound n : Nat) :=
  AmountWrites n (FactorCost bound)
    (fun writes => ∃ before paths, before + n ≤ bound ∧ paths + n ≤ stepRoom ∧
      UnitCost bits before n paths writes)

abbrev SuppliedUnitCost (bits bound : Nat) :=
  MeasuredInputWrites
    (fun events => ∃ n ≤ stepRoom, NamedAmountCost bits bound n events)
    (OperandCost bound)
    (fun events => ∃ n ≤ bound, ∃ k ≤ 2 * stepRoom, StrictWrites n k events)
    (RowCost bound)

private theorem read_layout {bits n} (width : bits = Usize.numBits) (few : n ≤ 2 * stepRoom) :
    n * 16 < 2 ^ (bits - 1) := by
  have lim : Usize.max = 2 ^ bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have sizes : bits = 32 ∨ bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases sizes with eq | eq <;> rw [eq] at lim ⊢ <;> omega

variable {bits bound work : Nat} {events : List Event}

theorem NamedAmountCost.prepend {n initial} (first : FactorCost bound initial)
    (rest : NamedAmountCost bits bound n events) :
    NamedAmountCost bits bound n (initial ++ events) := by
  cases rest with
  | paths part => exact .paths (first.append part)
  | columns part cols =>
    rw [← List.append_assoc]
    exact .columns (first.append part) cols
  | finish part cols last =>
    rw [← List.append_assoc,← List.append_assoc]
    exact .finish (first.append part) cols last

theorem OperandCost.layout (cost : OperandCost bound events)
    (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  obtain ⟨_,few,bill⟩ := cost
  exact bill.layout le (read_layout width few) (by omega) (by omega)

theorem FactorCost.layout (cost : FactorCost bound events)
    (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction cost with
  | empty => simp [Addressable]
  | read op => exact OperandCost.layout op width le cells items
  | intern slot => exact slot.layout (by omega) (by omega)
  | wrong cost =>
    obtain ⟨_,few,bill⟩ := cost
    exact bill.layout (few.trans le) (by omega) (by omega) (by omega)
  | append _ _ x y => exact Addressable.append x y

theorem SuppliedUnitCost.layout (cost : SuppliedUnitCost bits bound events)
    (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction cost with
  | empty => simp [Addressable]
  | convert amount =>
    obtain ⟨n,few,bill⟩ := amount
    have cols := read_layout width (n := n) (by omega)
    cases bill with
    | paths factors => exact FactorCost.layout factors width le cells items
    | columns factors columns =>
      exact (FactorCost.layout factors width le cells items).append (columns.layout cols)
    | finish factors columns conversion =>
      obtain ⟨h,paths,small,reads,part⟩ := conversion
      have total := small.trans le
      have stack := lt_of_le_of_lt (Nat.mul_le_mul_right 96 (Nat.add_le_add_right total 4)) cells
      have spans := lt_of_le_of_lt (Nat.mul_le_mul_right 16
        (max_le_max le_rfl (Nat.add_le_add_right total 1))) items
      have both := read_layout width (n := paths + 2 * n) (by omega)
      have final := UnitCost.layout part (le_refl h) both stack spans
      exact ((FactorCost.layout factors width le cells items).append (columns.layout cols)).append final
  | record op => exact OperandCost.layout op width le cells items
  | strict merge =>
    obtain ⟨_,few,_,short,bill⟩ := merge
    exact bill.layout (few.trans le) (read_layout width short) (by omega) (by omega)
  | store result => exact row_layout result le cells items
  | append _ _ x y => exact Addressable.append x y

end Lemma.Ir.Execution
