module
public import Proofs.Primitives.ApplyBinary

/-! `primitives::apply` is `Ir.Op.apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- Other numbers of operands have no result. -/
theorem apply_length (op : Ir.Op) (vs : List Ir.Value) (h1 : vs.length ≠ 1) (h2 : vs.length ≠ 2) :
    Ir.Op.apply δRust op vs = none := by
  match vs, h1, h2 with
  | [], _, _ => cases op <;> simp [Ir.Op.apply]
  | a :: b :: c :: rest, _, _ =>
    cases ha : Ir.view a <;> cases hb : Ir.view b <;> cases hc : Ir.view c <;>
      cases hr : rest.mapM Ir.view <;> cases op <;> simp [Ir.Op.apply, List.mapM_cons, ha, hb, hc, hr]

end Lemma.Proofs

namespace Lemma

open Lemma.Proofs

/-- What a result of the Rust stands for, with the result operand valid again: within the bound. -/
def primitives.Applied.RepValid : primitives.Applied → Option Ir.Res → Prop
  | .Done o, some (.ok v) => Operand.Valid o ∧ v = o.toValue
  | .Fault c, some (.error c') => c.Rep c'
  | .Undefined, none => True
  | _, _ => False

end Lemma

namespace Lemma.Proofs

theorem rep_valid {r : primitives.Applied} {x : Option Ir.Res} (h : r.Rep x)
    (hb : ∀ v, x = some (.ok v) → ValueBounded v) : r.RepValid x := by
  cases r with
  | Done o =>
    cases x with
    | none => exact h.elim
    | some y =>
      cases y with
      | error c => exact h.elim
      | ok v =>
        obtain ⟨hok, rfl⟩ := h
        exact ⟨⟨hok, primitives.Operand.bound_of_value hok (hb _ rfl)⟩, rfl⟩
  | Fault c =>
    cases x with
    | none => exact h.elim
    | some y =>
      cases y with
      | ok v => exact h.elim
      | error c' => exact h
  | Undefined =>
    cases x with
    | none => trivial
    | some y => exact h.elim

theorem primitives_apply_room (op : ir.syntax.Op) (operands : Slice primitives.Operand)
    (hv : ∀ o ∈ operands.val, o.Valid)
    (hl : ∀ o ∈ operands.val, 2 * o.dimension.val.length < Usize.max)
    (hb : ∀ v, Ir.Op.apply δRust op.toIr (operands.val.map primitives.Operand.toValue) =
      some (.ok v) → ValueBounded v) :
    primitives.apply op operands ⦃ r =>
      r.RepValid (Ir.Op.apply δRust op.toIr (operands.val.map primitives.Operand.toValue)) ⦄ := by
  unfold primitives.apply
  have hlen : (Slice.len operands).val = operands.val.length := Slice.len_val operands
  by_cases h1 : operands.val.length = 1
  · have hne : Slice.len operands = 1#usize := by
      apply UScalar.eq_of_val_eq; rw [hlen, h1]; rfl
    rw [ite_eq_left hne]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    step as ⟨o, ho⟩
    have : o = x := by
      rw [ho]; simp [hx]
    subst this
    refine spec_mono (unary_prim_spec op o (hv o (by simp [hx]))) ?_
    intro r hr
    apply rep_valid
    · simpa [hx] using hr
    · simpa [hx] using hb
  · by_cases h2 : operands.val.length = 2
    · have hne1 : ¬ Slice.len operands = 1#usize := fun h => h1 (by
        have := congrArg UScalar.val h; rw [hlen] at this; simpa using this)
      have hne : Slice.len operands = 2#usize := by
        apply UScalar.eq_of_val_eq; rw [hlen, h2]; rfl
      rw [ite_eq_right hne1, ite_eq_left hne]
      obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp h2
      step as ⟨o, ho⟩
      step as ⟨o1, ho1⟩
      have e1 : o = x := by rw [ho]; simp [hxy]
      have e2 : o1 = y := by rw [ho1]; simp [hxy]
      subst e1 e2
      have hx := hv o (by simp [hxy])
      have hy := hv o1 (by simp [hxy])
      have hlx := hl o (by simp [hxy])
      have hly := hl o1 (by simp [hxy])
      have hlen2 : o.dimension.val.length + o1.dimension.val.length < Usize.max := by
        omega
      refine spec_mono (binary_spec op o o1 hx hy hlen2 ?_) ?_
      · simpa [hxy] using hb
      · intro r hr
        apply rep_valid
        · simpa [hxy] using hr
        · simpa [hxy] using hb
    · have hne1 : ¬ Slice.len operands = 1#usize := fun h => h1 (by
        have := congrArg UScalar.val h; rw [hlen] at this; simpa using this)
      have hne2 : ¬ Slice.len operands = 2#usize := fun h => h2 (by
        have := congrArg UScalar.val h; rw [hlen] at this; simpa using this)
      rw [ite_eq_right hne1, ite_eq_right hne2]
      simp only [spec_ok]
      rw [apply_length _ _ (by simpa using h1) (by simpa using h2)]
      trivial

/-- **`primitives::apply` is `Op.apply`.** For operands that are valid (valid rationals, shaped
dimensions within plus or minus 2^40, empty for what is not a number), on which the specification
gives no value with an exponent beyond plus or minus 2^40 (the Rust has `Undefined` there), the
Rust ends and gives what the specification gives: nothing, the cause, or the value, again valid. -/
theorem primitives_apply (op : ir.syntax.Op) (operands : Slice primitives.Operand)
    (hv : ∀ o ∈ operands.val, o.Valid)
    (hl : ∀ o ∈ operands.val, o.dimension.val.length < 2 ^ 31)
    (hb : ∀ v, Ir.Op.apply δRust op.toIr (operands.val.map primitives.Operand.toValue) =
      some (.ok v) → ValueBounded v) :
    primitives.apply op operands ⦃ r =>
      r.RepValid (Ir.Op.apply δRust op.toIr (operands.val.map primitives.Operand.toValue)) ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
  apply primitives_apply_room op operands hv _ hb
  intro o ho
  have := hl o ho
  omega

end Lemma.Proofs
