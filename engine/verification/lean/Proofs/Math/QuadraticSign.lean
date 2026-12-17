module
public import Proofs.Math.OrderWorkspace
public import Proofs.Math.LinkQuadratic
public import Proofs.Math.LinkRadicalOrder

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

theorem base_sign {a : math.rationals.Rational} {k : ℕ} (h : WorkNumber k a)
    (room : k + 1024 ≤ 50000000) :
    Correct (base.sign a) (Rational.value a) := by
  obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
  obtain ⟨o,ho,cmp⟩ := spec_imp_exists (work_compare_spec h (Operand.work vz) room)
  change Rational.value z = 0 at ez
  rw [ez] at cmp
  refine ⟨o,by simp only [base.sign, hz, bind_ok, ho], ?_⟩
  cases o <;> simp only [OrderOf] at cmp ⊢ <;> exact_mod_cast cmp

theorem first_work {v : math.quadratic.Quadratic} {k l : ℕ}
    (c : WorkNumber k v.constant) (b : WorkNumber l v.coefficient)
    (d : Rational.Valid v.radicand) (hd : 0 ≤ Rational.value v.radicand)
    (room : k + k + (l + l + 1024) + 1 + 1024 ≤ 50000000) :
    Correct (first.sign v) ((Rational.value v.constant : ℝ) +
      (Rational.value v.coefficient : ℝ) * √(Rational.value v.radicand : ℝ)) := by
  apply first_sign (by exact_mod_cast hd) _ (base_sign c (by clear * - room; omega)) (base_sign b (by clear * - room; omega))
  · obtain ⟨p,hp,vp,ep⟩ := c.mul c (by clear * - room; omega)
    obtain ⟨q,hq,vq,eq⟩ := b.mul b (by clear * - room; omega)
    obtain ⟨t,ht,vt,et⟩ := vq.mul (Operand.work d) (by clear * - room; omega)
    obtain ⟨r,hr,vr,er⟩ := vp.sub vt (le_trans (Nat.le_add_right _ (1 + 1024)) (by rw [← Nat.add_assoc]; exact room))
    have sign := base_sign vr room
    rw [er,et,eq,ep] at sign
    simpa only [hp,hq,ht,hr,bind_ok,Rat.cast_sub,Rat.cast_mul] using sign
  · obtain ⟨z,hz,ez⟩ := rationals_is_zero_ok d.wf
    change z = true ↔ Rational.value v.radicand = 0 at ez
    rw [hz]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [ez]

theorem quadratic_sign {v : math.quadratic.Quadratic} {d : ℚ} {q : Ir.Quadratic d}
    (h : Quadratic.Rep v q) : Correct (first.sign v) q.value := by
  have hd : 0 ≤ Rational.toQ v.radicand := by rw [h.basis_eq]; exact h.nonneg
  have sign := first_work (Operand.work h.c) (Operand.work h.k) h.basis hd (by decide)
  unfold Ir.Quadratic.value
  rw [← h.c_eq,← h.k_eq]
  have eq : (Real.sqrt (Rational.toQ v.radicand : ℝ)) = Real.sqrt (d : ℝ) := by rw [h.basis_eq]
  rw [← eq]
  exact sign

end Lemma.Link.RadicalOrder
