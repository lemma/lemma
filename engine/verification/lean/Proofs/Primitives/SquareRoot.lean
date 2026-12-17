module
public import Proofs.Primitives.Families
public import Proofs.Math.LinkQuadratic
public import Proofs.Math.ApproximateElementary

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem squareRoot_value {a : ℚ} (ha : 0 ≤ a) :
    (∃ q, Ir.squareRoot a = .ok (.num q) ∧ (q : ℝ) = Real.sqrt a) ∨
    (∃ x, Ir.squareRoot a = .ok (.radical x 0) ∧ x.value = Real.sqrt a ∧
      Irrational (Real.sqrt a)) := by
  rw [Ir.squareRoot, ite_eq_right (not_lt.mpr ha)]
  split
  next h => exact .inl ⟨_, rfl, h.choose_spec⟩
  next h =>
    refine .inr ⟨_, rfl, ?_, h⟩
    simp [Ir.Radical.value, Ir.Quadratic.value]

private theorem root_heq {d e : ℚ} (h : d = e) :
    HEq (Ir.Quadratic.root d) (Ir.Quadratic.root e) := by
  cases h
  rfl

theorem square_root_spec {a : math.rationals.Rational} (ha : Rational.Valid a) :
    primitives.square_root a ⦃ r => r.Rep (some (Ir.squareRoot (Rational.toQ a))) ⦄ := by
  obtain ⟨r, hr, h⟩ := spec_imp_exists (Approximate.square_root_classification ha)
  rw [primitives.square_root, hr, bind_ok, Ir.squareRoot]
  change Approximate.RootResult (Rational.toQ a) r at h
  unfold Approximate.RootResult at h
  cases r with
  | OutsideDomain =>
    change Rational.toQ a < 0 at h
    rw [ite_eq_left h]
    simp [primitives.Applied.Rep, primitives.Cause.Rep]
  | Rational q =>
    obtain ⟨hd,hq,eq⟩ := h
    have hex : ∃ k : ℚ, (k : ℝ) = Real.sqrt (Rational.toQ a) := ⟨_,eq⟩
    have he : hex.choose = Rational.toQ q := Rat.cast_injective (hex.choose_spec.trans eq.symm)
    rw [ite_eq_right (not_lt.mpr hd), dite_eq_left hex, he]
    exact plain_spec hq
  | Radical p =>
    obtain ⟨hd,_,_,hi⟩ := h
    have hn : Rational.toQ a ≠ 0 := by
      intro hz
      change Irrational (Real.sqrt (Rational.toQ a)) at hi
      simp [hz] at hi
    obtain ⟨x,hx,rep⟩ := Link.Quadratic.root_ok ha hd
    obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok rep.k.wf
    obtain ⟨c,hc,ec⟩ := rationals_is_zero_ok rep.basis.wf
    have bk := mt eb.mp (by rw [rep.k_eq]; exact one_ne_zero)
    have ck := mt ec.mp (by rwa [rep.basis_eq])
    change ¬ ∃ k : ℚ, (k : ℝ) = Real.sqrt (Rational.toQ a) at hi
    rw [ite_eq_right (not_lt.mpr hd), dite_eq_right hi]
    simp only [rational_clone_eq, bind_ok, hx, primitives.radical, hb, ite_eq_right bk,
      math.quadratic.radicand, hc, ite_eq_right ck, spec_ok, primitives.Applied.Rep]
    refine ⟨⟨⟨rep.c,rep.k,rep.basis,rep.basis_eq.symm ▸ rep.nonneg⟩, ?_, ?_⟩, ?_⟩
    · simpa using DimShape.nil
    · intro
      simp
    · simp [primitives.Operand.toValue, primitives.Sc.toIr, Ir.make, dimOf,
        math.quadratic.Quadratic.decode, rep.c_eq, rep.k_eq, rep.basis_eq, Ir.Quadratic.root]
      exact root_heq rep.basis_eq.symm

end Lemma.Proofs
