module
public import Proofs.Execution
public import Aeneas.Std.Scalar.CheckedOps.Add
public import Aeneas.Std.Scalar.CheckedOps.Mul

/-! Checked machine arithmetic at an execution prefix. -/

@[expose] public section

namespace Lemma.Ir.Execution
open Aeneas.Std

variable {m : Machine} {prior : List Event}

def IndexStep (m : Machine) (prior : List Event) (n : Nat) (result : Option Usize) : Prop :=
  match result with
  | some i => i.val = n ∧ Passed m (prior ++ [.index n])
  | none => ∀ rest, ResourceFailureAt m (prior ++ .index n :: rest) (.index n)

theorem Passed.index {n : Nat} {result : Option Usize} (h : Passed m prior)
    (width : m.bits = Usize.numBits)
    (checked : match result with
      | some z => n ≤ Usize.max ∧ z.val = n
      | none => Usize.max < n) :
    IndexStep m prior n result := by
  have limit : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have pos : 0 < 2 ^ m.bits := Nat.two_pow_pos _
  cases result with
  | some z =>
    change n ≤ Usize.max ∧ z.val = n at checked
    exact ⟨checked.2,h.push (by simp [Event.check,show n < 2 ^ m.bits by omega])⟩
  | none =>
    change Usize.max < n at checked
    intro rest
    exact ⟨prior,.index n,rest,rfl,by simp [Event.check,show ¬n < 2 ^ m.bits by omega],h⟩

theorem Passed.checked_add (h : Passed m prior) (width : m.bits = Usize.numBits) (x y : Usize) :
    IndexStep m prior (x.val + y.val) (x.checked_add y) := by
  apply h.index width
  have result := Usize.checked_add_bv_spec x y
  cases eq : x.checked_add y <;> rw [eq] at result
  · exact result
  · exact ⟨result.1,result.2.1⟩

theorem Passed.checked_mul (h : Passed m prior) (width : m.bits = Usize.numBits) (x y : Usize) :
    IndexStep m prior (x.val * y.val) (x.checked_mul y) := by
  apply h.index width
  have result := Usize.checked_mul_bv_spec x y
  cases eq : x.checked_mul y <;> rw [eq] at result
  · exact result
  · exact ⟨result.1,result.2.1⟩

/-- For an actual allocation, compute the layout before consulting the allocator.
The mathematical product still identifies the obstruction when multiplication overflows. -/
def checkedAllocation (m : Machine) (prior : List Event) (count stride : Usize) : Run Usize :=
  match count.checked_mul stride with
  | none => .stopped (.layout (count.val * stride.val))
  | some bytes =>
    if bytes.val < 2 ^ (m.bits - 1) then
      if m.grants prior bytes.val then .returned bytes else .stopped (.refused bytes.val)
    else .stopped (.layout bytes.val)

theorem Passed.checked_allocation (h : Passed m prior) (width : m.bits = Usize.numBits)
    (count stride : Usize) :
    let n := count.val * stride.val
    match checkedAllocation m prior count stride with
    | .returned bytes => bytes.val = n ∧ Passed m (prior ++ [.allocate n])
    | .stopped cause => ∀ rest, ResourceFailureAt m (prior ++ .allocate n :: rest) cause
    | .broken => False := by
  have product := Usize.checked_mul_bv_spec count stride
  dsimp only
  unfold checkedAllocation
  cases eq : count.checked_mul stride <;> rw [eq] at product
  · have tooBig : ¬ count.val * stride.val < 2 ^ (m.bits - 1) := by
      have bound : 2 ^ (m.bits - 1) ≤ (2 : Nat) ^ m.bits :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      have limit : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
      change Usize.max < count.val * stride.val at product
      omega
    intro rest
    exact ⟨prior,_,rest,rfl,by simp [Event.check,tooBig],h⟩
  · rename_i bytes
    have size : bytes.val = count.val * stride.val := product.2.1
    simp only [size]
    split_ifs with fit grant
    · exact ⟨size,h.push (by simp [Event.check,fit,grant])⟩
    · intro rest
      exact ⟨prior,_,rest,rfl,by simp [Event.check,fit,grant],h⟩
    · intro rest
      exact ⟨prior,_,rest,rfl,by simp [Event.check,fit],h⟩

end Lemma.Ir.Execution
