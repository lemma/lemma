module
public import Proofs.Math.AlgebraicValue
public import Specification.Ir.UnitScale
public import Proofs.Math.UnitProductType

@[expose] public section

namespace Lemma.Ir

/-- An exact dimensionless factor with real magnitude r. -/
inductive ScaleRep : Sc → ℝ → Prop where
  | num (q : ℚ) : ScaleRep (.num q) q
  | radical (x : Radical) (h : x.within) : ScaleRep (.radical x) x.value

theorem Quadratic.scaleRep {d : ℚ} (x : Quadratic d) (h : x.within) :
    ScaleRep x.simplify x.value := by
  unfold simplify
  split
  · rename_i hz
    have eq : x.value = x.constant := by
      rcases hz with hz | hz <;> simp [value, hz]
    rw [eq]
    exact .num _
  · exact .radical (.single d x) h

theorem Radical.scaleRep (x : Radical) (h : x.within) : ScaleRep x.simplify x.value := by
  cases x with
  | single d y => exact y.scaleRep h
  | pair d e y =>
    simp only [simplify]
    split
    · rename_i hz
      have eq : y.value = y.constant.value := by
        rcases hz with hz | ⟨hc, hk⟩
        · simp [Biquadratic.value, hz]
        · simp [Biquadratic.value, Quadratic.value, hc, hk]
      rw [value, eq]
      exact y.constant.scaleRep h.1
    · exact .radical _ h

theorem reduction_value {x y : Sc} {a b : ℝ} {op : Op} {z : Radical}
    (hx : ScaleRep x a) (hy : ScaleRep y b) (h : reduction op x y = some z) :
    arithmeticValue op a b z.value := by
  cases hx with
  | num q =>
    cases hy with
    | num => contradiction
    | radical y fy =>
      cases y with
      | pair => contradiction
      | single e y =>
        have r := Quadratic.combine_value fy.1 (x := .rational q) (y := y) (op := op) h
        simpa [Quadratic.value, Quadratic.rational, Radical.value] using r
  | radical x fx =>
    cases hy with
    | num q =>
      cases x with
      | pair => contradiction
      | single d x =>
        have r := Quadratic.combine_value fx.1 (x := x) (y := .rational q) (op := op) h
        simpa [Quadratic.value, Quadratic.rational, Radical.value] using r
    | radical y fy =>
      cases x <;> cases y <;> simp only [reduction] at h
      · exact Quadratic.arithmetic_value fx.1 fy.1 h
      · contradiction
      · contradiction
      · split at h
        · subst op
          exact Biquadratic.product_value fx.1.1 fx.2.2.1 h
        · contradiction

theorem scaleOp_value {x y z : Sc} {a b : ℝ} {op : Op} (hop : op = .mul ∨ op = .div)
    (hx : ScaleRep x a) (hy : ScaleRep y b) (h : scaleOp op x y = .ok z) :
    ScaleRep z (if op = .div then a / b else a * b) := by
  by_cases hn : ∃ p q, x = .num p ∧ y = .num q
  · obtain ⟨p,q,rfl,rfl⟩ := hn
    cases hx; cases hy
    rcases hop with rfl | rfl
    · by_cases hf : Fits (p * q) <;> simp [scaleOp, hf] at h
      subst z; simpa using ScaleRep.num (p * q)
    · by_cases hz : q = 0
      · simp [scaleOp, hz] at h
      by_cases hf : Fits (p / q) <;> simp [scaleOp, hf, hz] at h
      subst z; simpa using ScaleRep.num (p / q)
  have he : ∃ r, reduction op x y = some r ∧ r.within ∧ z = r.simplify := by
    unfold scaleOp at h
    split at h
    · exact False.elim (hn ⟨_,_,rfl,rfl⟩)
    split at h
    · contradiction
    split at h
    · cases h; exact ⟨_,by assumption,by assumption,rfl⟩
    · contradiction
  obtain ⟨r, hr, hw, rfl⟩ := he
  have eq := reduction_value hx hy hr
  rcases hop with rfl | rfl
  · simpa [show r.value = a * b from eq] using r.scaleRep hw
  · have e : r.value = a / b := eq.2
    simpa [e] using r.scaleRep hw

theorem scalePow_value {x y z : Sc} {a b : ℝ} {n : Nat}
    (hx : ScaleRep x a) (hy : ScaleRep y b) (h : scalePow x y n = .ok z) :
    ScaleRep z (a * b ^ n) := by
  induction n using Nat.strong_induction_on generalizing x y a b with
  | ind n ih =>
    rw [scalePow] at h
    split at h
    · subst n; cases h; simpa using hx
    obtain ⟨u, hu, h⟩ := scale_bind h
    have hu' : ScaleRep u (a * b ^ (n % 2)) := by
      split at hu
      · rename_i he
        cases hu; simpa [he] using hx
      · have he : n % 2 = 1 := by omega
        simpa [he] using scaleOp_value (Or.inl rfl) hx hy hu
    have eq : a * b ^ n = a * b ^ (n % 2) * (b * b) ^ (n / 2) := by
      rw [mul_assoc, ← sq, ← pow_mul, ← pow_add, show n % 2 + 2 * (n / 2) = n by omega]
    rw [eq]
    split at h
    · rename_i he
      cases h; simpa [he] using hu'
    obtain ⟨v, hv, h⟩ := scale_bind h
    exact ih (n / 2) (by omega) hu' (scaleOp_value (Or.inl rfl) hy hy hv) h

theorem scalePower_value {x y z : Sc} {a b : ℝ} {k : Int}
    (hx : ScaleRep x a) (hy : ScaleRep y b) (h : scalePower x y k = .ok z) :
    ScaleRep z (a * b ^ k) := by
  unfold scalePower at h
  obtain ⟨v, hv, h⟩ := scale_bind h
  split at hv
  · have hrec : ScaleRep v b⁻¹ := by
      simpa using scaleOp_value (Or.inr rfl) (.num 1) hy hv
    have e : b ^ k = (b⁻¹) ^ k.natAbs := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, show -(k.natAbs : ℤ) = k by omega]
    rw [e]
    exact scalePow_value hx hrec h
  · cases hv
    rw [show b ^ k = b ^ k.natAbs by rw [← zpow_natCast, show (k.natAbs : ℤ) = k by omega]]
    exact scalePow_value hx hy h

theorem scaleProduct_value {x z : Sc} {a : ℝ} {vs : List Sc} {qs : List ℝ} {ks : List Int}
    (hx : ScaleRep x a) (hv : List.Forall₂ ScaleRep vs qs)
    (h : scaleProduct x (vs.zip ks) = .ok z) :
    ScaleRep z (a * ((qs.zip ks).map fun p => p.1 ^ p.2).prod) := by
  induction hv generalizing ks x a with
  | nil => simp [scaleProduct] at h; subst z; simpa using hx
  | cons hy _ ih =>
    cases ks with
    | nil => simp [scaleProduct] at h; subst z; simpa using hx
    | cons k ks =>
      simp only [List.zip_cons_cons, scaleProduct] at h
      obtain ⟨u, hu, h⟩ := scale_bind h
      simpa [mul_assoc] using ih (scalePower_value hx hy hu) h

theorem scaleFactor_value {v : Value} {x : Sc} (h : scaleFactor v = some x) :
    ∃ r, v.magnitude = some r ∧ 0 < r ∧ ScaleRep x r := by
  cases v with
  | num q =>
    simp [scaleFactor] at h
    exact ⟨_, rfl, Rat.cast_pos.mpr h.1, h.2 ▸ ScaleRep.num q⟩
  | amt q m =>
    cases m <;> simp [scaleFactor] at h
    exact ⟨_, rfl, Rat.cast_pos.mpr h.1, h.2 ▸ ScaleRep.num q⟩
  | radical y d =>
    simp only [scaleFactor] at h
    split at h
    · rename_i valid
      cases h
      exact ⟨_, rfl, valid.2, ScaleRep.radical y valid.1⟩
    · contradiction
  | _ => simp [scaleFactor] at h

theorem scaleFactors_value {vs : List Value} {xs : List Sc} (h : vs.mapM scaleFactor = some xs) :
    ∃ qs, vs.mapM Value.magnitude = some qs ∧ qs.length = vs.length ∧
      (∀ r ∈ qs, 0 < r) ∧ List.Forall₂ ScaleRep xs qs := by
  induction vs generalizing xs with
  | nil => simp at h; subst xs; exact ⟨[], rfl, rfl, by simp, .nil⟩
  | cons v vs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hr⟩ := Option.bind_eq_some_iff.mp hr
    cases hr
    obtain ⟨q, hq, hp, hrep⟩ := scaleFactor_value hx
    obtain ⟨qs, hqs, hl, hpos, hr⟩ := ih hy
    exact ⟨q :: qs, by simp [hq, hqs], by simp [hl], by simpa [hp] using hpos, .cons hrep hr⟩

theorem ScaleRep.scale_magnitude {x : Sc} {a : ℝ} (h : ScaleRep x a) (d : Dimension) :
    (scaleValue x d).magnitude = some a := by
  cases h with
  | num q => rfl
  | radical => rfl

theorem symbolicAmount_value {c : Ctx} {Φ : Frame} {n : Option ℚ} {ks : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : symbolicAmount c Φ n ks dim vs = some (.val v)) :
    ∃ qs, vs.mapM Value.magnitude = some qs ∧ qs.length = ks.length ∧
      (∀ r ∈ qs, 0 < r) ∧ v.magnitude = some ((n.getD 1 : ℚ) *
        ((qs.zip ks).map fun p => p.1 ^ p.2).prod : ℝ) := by
  unfold symbolicAmount at h
  split at h
  · rename_i hl
    obtain ⟨xs, hx, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨qs, hqs, hlen, hpos, hrep⟩ := scaleFactors_value hx
    refine ⟨qs, hqs, hlen.trans hl, hpos, ?_⟩
    split at h
    · rename_i z hz
      cases h
      apply ScaleRep.scale_magnitude
      unfold scaleAmount at hz
      obtain ⟨u, hu, hz⟩ := scale_bind hz
      have ha := scaleProduct_value (.num 1) hrep hu
      cases n with
      | none => cases hz; exact ha
      | some q =>
        simpa using scaleOp_value (Or.inl rfl) (.num q) ha hz
    · contradiction
  · contradiction

theorem symbolicAmount_failure {c : Ctx} {Φ : Frame} {n : Option ℚ} {ks : List Int}
    {dim : Dimension} {vs : List Value} {S : List Source} {hne}
    (h : symbolicAmount c Φ n ks dim vs = some (.violation S hne)) :
    ∃ xs op cause, vs.mapM scaleFactor = some xs ∧ scaleAmount n xs ks = .error (op, cause) ∧
      S = [⟨c.subject Φ, cause.requirement op vs⟩] := by
  unfold symbolicAmount at h
  split at h
  · obtain ⟨xs, hx, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · contradiction
    · rename_i e he
      cases h
      exact ⟨xs, e.1, e.2, hx, he, rfl⟩
  · contradiction

/-- A unit with a positive square-root scale has the original rational
magnitude when squared, including when the root is irrational. -/
theorem symbolicAmount_square_root (c : Ctx) (Φ : Frame) (d out : Dimension)
    (q : ℚ) (hq : 0 < q) (hw : (Quadratic.root q).within) :
    symbolicAmount c Φ none [2] out [.radical (.single q (.root q)) d] =
      some (.val (.amt q (.dimension out))) := by
  have h0 : Fits 0 := hw.2.2.1
  have h1 : Fits 1 := hw.2.2.2
  have hf : Fits q := hw.2.1
  have sq : scaleOp .mul (.radical (.single q (.root q))) (.radical (.single q (.root q))) =
      .ok (.num q) := by
    simp [scaleOp, reduction, Quadratic.arithmetic, Quadratic.inBasis, Quadratic.combine,
      Quadratic.productFits, Quadratic.root, Quadratic.mul, Radical.within, Quadratic.within,
      h0, h1, hf, hq.le, Radical.simplify, Quadratic.simplify]
  have prod : scaleOp .mul (.num 1) (.num q) = .ok (.num q) := by simp [scaleOp, hf]
  have pow : scalePow (.num 1) (.radical (.single q (.root q))) 2 = .ok (.num q) := by
    rw [scalePow]
    simp [Bind.bind, Except.bind, sq, show 2 / 2 = (1 : Nat) from rfl]
    rw [scalePow]
    simp [Bind.bind, Except.bind, prod, Pure.pure, Except.pure]
  simp [symbolicAmount, scaleFactor, Radical.within, hw, Radical.value, hq, scaleAmount,
    scaleProduct, scalePower, Bind.bind, Except.bind, Pure.pure, Except.pure, pow, scaleValue]

end Lemma.Ir
