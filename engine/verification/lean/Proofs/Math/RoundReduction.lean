module
public import Proofs.Math.LinkRadicalRound

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.quadratic
open Lemma.Ir (Fits)

namespace Lemma.Link.Quadratic

abbrev R := math.rationals.Rational

/-- Availability accounts for every checked intermediate, even if a later
cancellation would put the result back in range. -/
def Rounded (call : Result (Option R)) (target : ℚ) (available : Prop) : Prop :=
  (available → ∃ z, call = ok (some z) ∧ Rational.Valid z ∧ Rational.toQ z = target) ∧
  (¬available → call = ok none)

theorem checked_step {q out : ℚ} {p : Prop} {e : math.rationals.Exact}
    (h : Exact.Is q e) (f : R → Result (Option R))
    (hf : ∀ z, Rational.Valid z → Rational.toQ z = q → Rounded (f z) out p) :
    Rounded (do
      let v ← rational_value e
      match v with
      | none => ok none
      | some z => f z) out (Fits q ∧ p) := by
  cases e with
  | TooLarge => simp only [rational_value,bind_ok]; exact ⟨fun hp => (h hp.1).elim, fun _ => rfl⟩
  | Value z =>
    simp only [rational_value,bind_ok]
    obtain ⟨hz,ez,hq⟩ := h
    have H := hf z hz ez
    exact ⟨fun hp => H.1 hp.2, fun hn => H.2 (fun hp => hn ⟨hq,hp⟩)⟩

theorem finish_product {n s : R} (vn : Rational.Valid n) (vs : Rational.Valid s) :
    Rounded (do
      let e ← math.rationals.multiply n s
      rational_value e) (Rational.toQ n * Rational.toQ s) (Fits (Rational.toQ n * Rational.toQ s)) := by
  obtain ⟨e,he,h⟩ := rationals_multiply_ok vn vs
  rw [he,bind_ok]
  cases e with
  | TooLarge => exact ⟨fun hp => (h hp).elim, fun _ => rfl⟩
  | Value z => exact ⟨fun _ => ⟨z,rfl,h.1,h.2.1⟩, fun hn => (hn h.2.2).elim⟩

theorem increment_product {n u s : R} (vn : Rational.Valid n) (vu : Rational.Valid u)
    (eu : Rational.toQ u = 1) (vs : Rational.Valid s) :
    Rounded (do
      let e ← math.rationals.add n u
      let v ← rational_value e
      match v with
      | none => ok none
      | some z =>
        let e' ← math.rationals.multiply z s
        rational_value e') ((Rational.toQ n + 1) * Rational.toQ s)
          (Fits (Rational.toQ n + 1) ∧ Fits ((Rational.toQ n + 1) * Rational.toQ s)) := by
  obtain ⟨e,he,h⟩ := rationals_add_ok vn vu
  rw [eu] at h
  rw [he,bind_ok]
  refine checked_step h (fun z => do
    let e' ← math.rationals.multiply z s
    rational_value e') ?_
  intro z vz ez
  simpa only [ez] using finish_product vz vs

variable {d : ℚ} {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}

/-- A decision at a rational threshold requires both the difference and its sign. -/
theorem threshold_step {q : R} {out : ℚ} {p : Prop} (hq : Rational.Valid q)
    (hx : Rep x a) (f : Bool → Result (Option R))
    (hf : ∀ b, (b = true ↔ (Rational.toQ q : ℝ) ≤ a.value) → Rounded (f b) out p) :
    Rounded (do
      let z ← rational q x
      let o ← less_or_equal z x
      match o with
      | none => ok none
      | some b => f b) out (compareBudget (Ir.Quadratic.rational (Rational.toQ q)) a ∧ p) := by
  classical
  obtain ⟨z,hz,vz⟩ := rational_ok hq hx
  simp only [hz, bind_ok, less_or_equal_ok vz hx, decision, Ir.Quadratic.rational_value, compareBudget]
  split
  next h =>
    simp only [bind_ok,h,true_and]
    exact hf _ (by simp)
  next h => simp [bind_ok,h,Rounded]

theorem wide_sum {n t : R} (vn : Rational.Valid n) (vt : WorkNumber (1024 + 1024 + 1024) t)
    (neg : Bool) :
    ∃ e, math.rationals.sum_signed n t neg = ok e ∧
      Exact.Is (if neg then Rational.toQ n - Rational.toQ t else Rational.toQ n + Rational.toQ t) e := by
  obtain ⟨e,he,h⟩ := spec_imp_exists (work_sum_signed_spec (Operand.work vn) vt (by decide) neg)
  refine ⟨e,he,?_⟩
  cases neg
  · rw [Bool.bne_false, ← vt.wf.value_eq] at h
    exact exactly_is h
  · have eq : signed (Rational.negativeOf t != true)
        ((Rational.numeratorOf t : ℚ) / Rational.denominatorOf t) = -Rational.value t := by
      rw [vt.wf.value_eq]
      cases Rational.negativeOf t <;> simp
    rw [eq, ← sub_eq_add_neg] at h
    exact exactly_is h

end Lemma.Link.Quadratic
