module
public import Proofs.Math.LinkQuadratic
public import Proofs.Math.ApproximateElementary

/-! Exact changes of square-root basis in Core. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Proofs.Approximate
open Lemma.math.quadratic

namespace Lemma.Link.Quadratic

variable {d e : ℚ} {x y : math.quadratic.Quadratic} {a : Ir.Quadratic d} {b : Ir.Quadratic e}

/-- A nonzero radical changes basis when the reduced ratio fits and has
a rational square root whose product with the coefficient fits. -/
abbrev canRebase (a : Ir.Quadratic d) (e : ℚ) : Prop := a.rebaseFits e

def Rebased (call : Result (Option math.quadratic.Quadratic)) (a : Ir.Quadratic d)
    (e : ℚ) : Prop :=
  (canRebase a e → ∃ z, call = ok (some z) ∧
    ∃ v : Ir.Quadratic e, Rep z v ∧ v.constant = a.constant ∧ v.value = a.value ∧ a.inBasis e = some v) ∧
  (¬canRebase a e → call = ok none)

private theorem constant_ok (ha : Rep x a) (hb : Rep y b)
    (hne : d ≠ e) (zero : a.coefficient = 0 ∨ d = 0) :
    Rebased (do let q ← rational x.constant y; ok (some q)) a e := by
  obtain ⟨z,hz,vz⟩ := rational_ok ha.c hb
  rw [ha.c_eq] at vz
  have hc : canRebase a e := zero.elim (fun h => .inr (.inl h))
    (fun h => .inr (.inr (.inl h)))
  refine ⟨fun _ => ⟨z,by simp only [hz,bind_ok],_,vz,rfl,?_,by simp [Ir.Quadratic.inBasis,hne,zero]⟩,fun h => (h hc).elim⟩
  rcases zero with h|h <;> simp [Ir.Quadratic.value,Ir.Quadratic.rational,h]

theorem rebase_ok (ha : Rep x a) (hb : Rep y b) :
    Rebased (rebase x y) a e := by
  obtain ⟨s,hs,vs⟩ := spec_imp_exists (rationals_same_spec ha.basis.wf hb.basis.wf)
  rw [Rational.eq_iff ha.basis.wf hb.basis.wf] at vs
  change s = true ↔ Rational.toQ x.radicand = Rational.toQ y.radicand at vs
  rw [ha.basis_eq,hb.basis_eq] at vs
  obtain ⟨c,hc,vc⟩ := rationals_is_zero_ok ha.k.wf
  obtain ⟨u,hu,vu⟩ := rationals_is_zero_ok ha.basis.wf
  obtain ⟨v,hv,vv⟩ := rationals_is_zero_ok hb.basis.wf
  rw [ha.k_eq] at vc
  rw [ha.basis_eq] at vu
  rw [hb.basis_eq] at vv
  simp only [rebase,hs,hc,hu,hv,bind_ok,vs,vc,vu,vv]
  split
  · subst e
    exact ⟨fun _ => ⟨x,rfl,a,ha,rfl,rfl,by simp [Ir.Quadratic.inBasis]⟩,fun h => (h (.inl rfl)).elim⟩
  rename_i hne
  split
  · exact constant_ok ha hb hne (.inl ‹_›)
  rename_i cn
  split
  · exact constant_ok ha hb hne (.inr ‹_›)
  rename_i dn
  split
  · rename_i ez
    simp [Rebased,canRebase,Ir.Quadratic.rebaseFits,cn,dn,ez]
  rename_i en
  obtain ⟨ratio,hr,vr⟩ := rationals_divide_ok ha.basis hb.basis (hb.basis_eq.symm ▸ en)
  rw [ha.basis_eq,hb.basis_eq] at vr
  simp only [hr,bind_ok,Rebased,canRebase,Ir.Quadratic.rebaseFits,hne,cn,dn,false_or]
  cases ratio with
  | TooLarge => simp [show ¬Ir.Fits (d / e) from vr]
  | Value r =>
    obtain ⟨valid,eq,fit⟩ := vr
    obtain ⟨k,hk,vk⟩ := spec_imp_exists (square_root_classification valid)
    change RootResult (Rational.toQ r) k at vk
    rw [eq] at vk
    simp only [hk,bind_ok,fit,true_and]
    cases k with
    | OutsideDomain => exact absurd vk (not_lt.mpr (div_nonneg ha.nonneg hb.nonneg))
    | Radical p =>
      have ir : Irrational √((d / e : ℚ) : ℝ) := vk.2.2.2
      exact ⟨fun h => by
        obtain ⟨_,k,ek,_⟩ := h
        exact (ir.ne_rat k ek.symm).elim, fun _ => rfl⟩
    | Rational f =>
      obtain ⟨_,vf,ef⟩ := vk
      change (Rational.toQ f : ℝ) = √((d / e : ℚ) : ℝ) at ef
      obtain ⟨p,hp,vp⟩ := rationals_multiply_ok ha.k vf
      rw [ha.k_eq] at vp
      simp only [rational_clone_eq,bind_ok,hp,← ef,Rat.cast_inj,exists_eq_left]
      cases p with
      | TooLarge => simp [combine, show ¬Ir.Fits (a.coefficient * Rational.toQ f) from vp]
      | Value t =>
        obtain ⟨vt,et,ft⟩ := vp
        have nn : 0 ≤ Rational.toQ f := by
          exact_mod_cast (show (0 : ℝ) ≤ Rational.toQ f by rw [ef]; positivity)
        have eqd : d = Rational.toQ f ^ 2 * e := by
          have sq : Rational.toQ f ^ 2 = d / e := by
            apply Rat.cast_injective (α := ℝ)
            rw [Rat.cast_pow,ef,Real.sq_sqrt (by exact_mod_cast div_nonneg ha.nonneg hb.nonneg)]
          rw [sq,div_mul_cancel₀ _ en]
        let z : Ir.Quadratic e := ⟨a.constant,a.coefficient * Rational.toQ f⟩
        have rz : a.rebase e (Rational.toQ f) = some z := by
          simp [Ir.Quadratic.rebase,eqd,abs_of_nonneg nn,z]
        have basis : a.inBasis e = some z := by
          unfold Ir.Quadratic.inBasis
          rw [ite_eq_right hne,ite_eq_right (not_or.mpr ⟨cn,dn⟩)]
          split
          · rename_i h
            have heq : h.2.2.choose = Rational.toQ f :=
              Rat.cast_injective (α := ℝ) (h.2.2.choose_spec.1.trans ef.symm)
            rw [heq]
          · rename_i h
            exact (h ⟨en,fit,_,ef,ft⟩).elim
        exact ⟨fun _ => ⟨_,rfl,z,⟨hb.basis,hb.nonneg,hb.basis_eq,ha.c,ha.c_eq,vt,et⟩,
          rfl, Ir.Quadratic.rebase_value rz,basis⟩,fun h => (h ⟨en,ft⟩).elim⟩

theorem sqrt_eight : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Exact reduction in the basis √2, including both coefficient budgets. -/
theorem eight_times_two (hx : Rep x (Ir.Quadratic.root 8)) (hy : Rep y (Ir.Quadratic.root 2)) :
    ∃ z p, rebase x y = ok (some z) ∧ multiply z y = ok (some p) ∧
      Rep p (Ir.Quadratic.rational (d := 2) 4) := by
  have can : canRebase (Ir.Quadratic.root 8) 2 := by
    refine .inr (.inr (.inr ⟨by norm_num, ?_, 2, ?_, ?_⟩))
    · unfold Ir.Fits
      decide +kernel
    · norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
    · unfold Ir.Fits
      decide +kernel
  obtain ⟨z,hz,⟨c,k⟩,vz,hc,eq,_⟩ := (rebase_ok hx hy).1 can
  change c = 0 at hc
  subst c
  simp [Ir.Quadratic.value,Ir.Quadratic.root,sqrt_eight] at eq
  have hk : k = 2 := by
    exact_mod_cast eq
  subst k
  obtain ⟨p,hp,vp⟩ := (multiply_ok vz hy).1 (by
    unfold productBudget Ir.Quadratic.productFits Ir.Fits
    decide +kernel)
  refine ⟨z,p,hz,hp,?_⟩
  norm_num [Ir.Quadratic.mul, Ir.Quadratic.root, Ir.Quadratic.rational] at vp ⊢
  exact vp

end Lemma.Link.Quadratic
