module
public import Proofs.ExecutionConvert
public import Proofs.ExecutionUnitPlaces
public import Proofs.ExecutionGather
public import Proofs.ExecutionStrictResult

/-! Storage charged to a single unit expression or supplied amount.
A request path can contribute more than one read per factor. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev UnitCost (bits bound count paths : Nat) :=
  UnitStepWrites (UnitColumnWrites count 5)
    (fun writes => ∃ stride ≤ 16, SizePlacesCost (bound + count) stride count writes)
    (fun writes => ∃ k ≤ paths + 2 * count, JunctionWrites bound k writes)
    (fun writes => ∃ h ≤ bound + count, ∃ k ≤ 2 * count, StrictWrites h k writes)
    (Addressable bits)
    (fun writes => ∃ h ≤ bound + count, ∃ stride ≤ 64, ∃ ks : List Int, ks.length = count ∧
      ∃ n length, max 65536 length * 16 < 2 ^ (bits - 1) ∧
        ConversionCost h stride n length ks writes)

theorem UnitColumnWrites.layout {bits count n writes}
    (record : UnitColumnWrites count n writes)
    (size : count * 16 < 2 ^ (bits - 1)) : Addressable bits writes := by
  induction record with
  | none => simp [Addressable]
  | column small _ ih =>
    apply Addressable.append _ ih
    have := lt_of_le_of_lt (Nat.mul_le_mul_left count small) size
    unfold freshEvents
    split <;> simp [Addressable, *]

theorem UnitCost.layout {bits bound count paths work writes}
    (record : UnitCost bits bound count paths writes) (le : bound ≤ work)
    (reads : (paths + 2 * count) * 16 < 2 ^ (bits - 1))
    (cells : (work + count + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + count + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  have small : count ≤ work + count + 4 := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have short : (work + 1) * 96 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_add_right work count) (by decide : 1 ≤ 4))) cells
  have heap : (bound + count + 1) * 96 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add_right le count) (by decide : 1 ≤ 4))) cells
  have slot : 65536 * 8 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (le_max_left _ _) (by decide : 8 ≤ 16)) items
  have chunk : max 65536 work * 8 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (max_le_max le_rfl ((Nat.le_add_right work count).trans
      (Nat.le_add_right _ _))) (by decide : 8 ≤ 16)) items
  have pair : 2 * count * 16 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) reads
  have span : (work + count + 3) * 96 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide : 3 ≤ 4) _)) cells
  have ids : max 65536 (work + count) * 16 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (max_le_max le_rfl (Nat.le_add_right _ _))) items
  have factors : count * 64 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul small (by decide : 64 ≤ 96)) cells
  have single : count * 16 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul small (by decide : 16 ≤ 96)) cells
  induction record with
  | operandsOnly cost => exact cost.layout single
  | frames cost =>
    obtain ⟨_,small,cost⟩ := cost
    exact SizePlacesCost.layout cost small single heap slot
  | reads cost =>
    obtain ⟨_,few,cost⟩ := cost
    exact cost.layout le (lt_of_le_of_lt (Nat.mul_le_mul_right 16 few) reads) short chunk
  | strict cost =>
    obtain ⟨_,atHeap,_,few,cost⟩ := cost
    exact cost.layout (atHeap.trans (Nat.add_le_add_right le _))
      (lt_of_le_of_lt (Nat.mul_le_mul_right 16 few) pair) span ids
  | dimensions cost => exact cost
  | arithmetic cost =>
    obtain ⟨_,atHeap,_,small,_,len,_,_,terms,cost⟩ := cost
    exact ConversionCost.layout cost (atHeap.trans (Nat.add_le_add_right le _)) small
      (len.symm ▸ factors) terms cells items
  | append _ _ x y => exact x.append y

end Lemma.Ir.Execution
