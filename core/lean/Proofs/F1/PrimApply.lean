module
public import Proofs.Primitives.Apply
public import Proofs.Steps.PureHas
public import Proofs.F1.Operands

/-! Package F1: `primitives::apply` for operands whose dimensions have at most `nameLimit`
measures (`Proofs.primitives_apply` takes `2^31`), on a machine word that holds `2 * nameLimit`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem primitives_apply64 (op : ir.syntax.Op) (operands : Slice primitives.Operand)
    (h2 : 2 * nameLimit < Usize.max)
    (hv : ∀ o ∈ operands.val, o.Valid)
    (hl : ∀ o ∈ operands.val, o.dimension.val.length ≤ nameLimit)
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
  · by_cases h2' : operands.val.length = 2
    · have hne1 : ¬ Slice.len operands = 1#usize := fun h => h1 (by
        have := congrArg UScalar.val h; rw [hlen] at this; simpa using this)
      have hne : Slice.len operands = 2#usize := by
        apply UScalar.eq_of_val_eq; rw [hlen, h2']; rfl
      rw [ite_eq_right hne1, ite_eq_left hne]
      obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp h2'
      step as ⟨o, ho⟩
      step as ⟨o1, ho1⟩
      have e1 : o = x := by rw [ho]; simp [hxy]
      have e2 : o1 = y := by rw [ho1]; simp [hxy]
      subst e1 e2
      have hx := hv o (by simp [hxy])
      have hy := hv o1 (by simp [hxy])
      have hlx := hl o (by simp [hxy])
      have hly := hl o1 (by simp [hxy])
      have hlen2 : o.dimension.val.length + o1.dimension.val.length < Usize.max := by omega
      refine spec_mono (binary_spec op o o1 hx hy hlen2 ?_) ?_
      · simpa [hxy] using hb
      · intro r hr
        apply rep_valid
        · simpa [hxy] using hr
        · simpa [hxy] using hb
    · have hne1 : ¬ Slice.len operands = 1#usize := fun h => h1 (by
        have := congrArg UScalar.val h; rw [hlen] at this; simpa using this)
      have hne2 : ¬ Slice.len operands = 2#usize := fun h => h2' (by
        have := congrArg UScalar.val h; rw [hlen] at this; simpa using this)
      rw [ite_eq_right hne1, ite_eq_right hne2]
      simp only [spec_ok]
      rw [apply_length _ _ (by simpa using h1) (by simpa using h2')]
      trivial

end Lemma.Link.F1
