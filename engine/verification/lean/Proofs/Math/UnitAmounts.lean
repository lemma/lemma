module
public import Specification.Ir.Soundness

@[expose] public section

namespace Lemma.Ir

open Classical

theorem unitOut_val {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : unitOut c Φ names exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = names.length ∧ (∀ q ∈ qs, 0 < q) ∧
      ∃ p, unitProduct 1 (qs.zip exps) = .ok p ∧ v = .amt p (.dimension dim) := by
  unfold unitOut at h
  obtain ⟨qs, hq, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨qs, hq, hc.1, hc.2, ?_⟩
    cases hp : unitProduct 1 (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem unitProducts : UnitProducts := by
  intro c Φ names exps dim vs qs v hq h
  obtain ⟨qs', hq', _, hpos, hp⟩ := unitOut_val h
  rw [hq] at hq'
  cases hq'
  exact ⟨hpos, hp⟩

theorem suppliedOut_val {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = names.length ∧ (∀ q ∈ qs, 0 < q) ∧
      ∃ p, suppliedProduct n (qs.zip exps) = .ok p ∧
        v = .amt p (if exps = [] then .ratio else .dimension dim) := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨qs, hq, hc.1, hc.2, ?_⟩
    cases hp : suppliedProduct n (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem suppliedProducts : SuppliedProducts := by
  intro c Φ names n exps dim vs qs v hq h
  simp only [suppliedOut, hq, Option.bind_some] at h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨hc.2, ?_⟩
    cases hp : suppliedProduct n (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem unitProduct_eq (qs : List ℚ) (ks : List Int) (a p : ℚ)
    (h : unitProduct a (qs.zip ks) = .ok p) :
    p = a * ((qs.zip ks).map fun x => x.1 ^ x.2).prod := by
  induction qs generalizing ks a with
  | nil => simp [unitProduct] at h; simp [h]
  | cons q qs ih =>
    cases ks with
    | nil => simp [unitProduct] at h; simp [h]
    | cons k ks =>
      simp only [List.zip_cons_cons, unitProduct] at h
      split at h
      · split at h
        · rw [ih ks _ h]
          simp [mul_assoc]
        · contradiction
      · contradiction

/-- The value of a `unit` is the product of the powers of its sizes. -/
theorem unitOut_product {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value} (hl : names.length = exps.length)
    (h : unitOut c Φ names exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = exps.length ∧
      (∀ r ∈ qs, 0 < r) ∧ numOf v = some (((qs.zip exps).map fun p => p.1 ^ p.2).prod) := by
  obtain ⟨qs, hq, hn, hpos, p, hp, rfl⟩ := unitOut_val h
  refine ⟨qs, hq, hn.trans hl, hpos, ?_⟩
  rw [unitProduct_eq _ _ _ _ hp, one_mul]
  rfl

/-- The value of a supplied amount is its number times the product of the powers of its sizes. -/
theorem suppliedOut_product {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {v : Value}
    (hl : names.length = exps.length)
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = exps.length ∧ (∀ r ∈ qs, 0 < r) ∧
      numOf v = some (n * ((qs.zip exps).map fun p => p.1 ^ p.2).prod) := by
  obtain ⟨qs, hq, hn, hpos, p, hp, rfl⟩ := suppliedOut_val h
  refine ⟨qs, hq, hn.trans hl, hpos, ?_⟩
  unfold suppliedProduct at hp
  split at hp
  · rename_i u hu
    split at hp
    · cases hp
      rw [unitProduct_eq _ _ _ _ hu, one_mul]
      rfl
    · contradiction
  · contradiction

end Lemma.Ir
