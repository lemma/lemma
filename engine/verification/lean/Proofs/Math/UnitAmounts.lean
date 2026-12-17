module
public import Proofs.Math.UnitProduct

@[expose] public section

namespace Lemma.Ir

theorem unitProducts : UnitProducts := by
  intro c Φ names exps dim vs qs v hq h
  simp only [unitOut, hq] at h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨hc.2, ?_⟩
    cases hp : unitProduct 1 (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem suppliedProducts : SuppliedProducts := by
  intro c Φ names n exps dim vs qs v hq h
  simp only [suppliedOut, hq] at h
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

theorem unitProduct_real (qs : List ℚ) (ks : List Int) (a p : ℚ)
    (h : unitProduct a (qs.zip ks) = .ok p) :
    (p : ℝ) = a * (((qs.map Rat.cast).zip ks).map fun x : ℝ × Int => x.1 ^ x.2).prod := by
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
          simp [Rat.cast_zpow, mul_assoc]
        · contradiction
      · contradiction

theorem magnitudes_of_numOf {vs : List Value} {qs : List ℚ} (h : vs.mapM numOf = some qs) :
    vs.mapM Value.magnitude = some (qs.map Rat.cast) := by
  induction vs generalizing qs with
  | nil => simp at h; simp [← h]
  | cons v vs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, hr⟩ := Option.bind_eq_some_iff.mp hr
    have hv : v.magnitude = some (q : ℝ) := by
      cases v <;> simp_all [numOf, Value.magnitude, Value.countMagnitude]
    simp only [Option.pure_def, Option.some.injEq] at hr
    simp [← hr, hv, ih hrs]

private theorem real_sizes {vs : List Value} {qs : List ℚ}
    (hq : vs.mapM numOf = some qs) (hp : ∀ q ∈ qs, 0 < q) :
    vs.mapM Value.magnitude = some (qs.map Rat.cast) ∧
    ∀ x ∈ qs.map (Rat.cast : ℚ → ℝ), 0 < x := by
  refine ⟨magnitudes_of_numOf hq, ?_⟩
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  exact_mod_cast hp r hr

theorem unitOut_real {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value} (hl : names.length = exps.length)
    (h : unitOut c Φ names exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM Value.magnitude = some qs ∧ qs.length = exps.length ∧
      (∀ r ∈ qs, 0 < r) ∧ v.magnitude = some (((qs.zip exps).map fun p => p.1 ^ p.2).prod) := by
  cases eq : vs.mapM numOf with
  | none =>
    simp only [unitOut,eq,hl,↓reduceIte] at h
    simpa using symbolicAmount_value h
  | some qs =>
    obtain ⟨pos,p,hp,rfl⟩ := unitProducts c Φ names exps dim vs qs v eq h
    have length : qs.length = exps.length := by
      simp only [unitOut,eq] at h
      split at h
      · rename_i ok; exact ok.1.trans hl
      · contradiction
    obtain ⟨mapped,positive⟩ := real_sizes eq pos
    refine ⟨_,mapped,by simp [length],positive,?_⟩
    simpa [Value.magnitude] using unitProduct_real _ _ _ _ hp

theorem suppliedOut_real {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value} (hl : names.length = exps.length)
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM Value.magnitude = some qs ∧ qs.length = exps.length ∧
      (∀ r ∈ qs, 0 < r) ∧ v.magnitude = some ((n : ℝ) * ((qs.zip exps).map fun p => p.1 ^ p.2).prod) := by
  cases eq : vs.mapM numOf with
  | none =>
    simp only [suppliedOut,eq,hl,↓reduceIte] at h
    simpa using symbolicAmount_value h
  | some qs =>
    obtain ⟨pos,p,hp,rfl⟩ := suppliedProducts c Φ names n exps dim vs qs v eq h
    have length : qs.length = exps.length := by
      simp only [suppliedOut,eq] at h
      split at h
      · rename_i ok; exact ok.1.trans hl
      · contradiction
    obtain ⟨mapped,positive⟩ := real_sizes eq pos
    refine ⟨_,mapped,by simp [length],positive,?_⟩
    unfold suppliedProduct at hp
    split at hp
    · rename_i u hu
      split at hp
      · cases hp
        simp [Value.magnitude,unitProduct_real _ _ _ _ hu]
      · contradiction
    · contradiction

end Lemma.Ir
