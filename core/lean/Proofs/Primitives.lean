import Proofs.Approximations
import Proofs.Checking
import Proofs.Dates
import Proofs.Indices
import Proofs.Lists
import Proofs.Table

/-! The primitives (`core/src/evaluation/primitives.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request evaluation.primitives evaluation.outcomes evaluation.orders Specification

/-- A value that is an item of a kind. -/
def ValueOfKind (v : Value) (k : Specification.Kind) : Prop := ∃ i, v = .Item i ∧ KindIs i k

/-- An outcome of a kind: a value of the kind, or any veto. -/
def OfKind (o : Outcome) (k : Specification.Kind) : Prop := ∀ v, o = .Value v → ValueOfKind v k

@[simp] theorem amount_number : Specification.amount .Number = Val.number := rfl

@[simp] theorem amount_ratio : Specification.amount .Ratio = Val.ratio := rfl

theorem gives_value {k : Amount} {q : math.rationals.Rational} (hq : Operand q) :
    evaluation.outcomes.value k q
      ⦃ o => Gives (amountKind k) (.value (Specification.amount k (Rational.value q))) o ⦄ := by
  unfold evaluation.outcomes.value evaluation.outcomes.amount
  have hx := (exact_iff q).mpr hq
  cases k
  · simp only [Std.bind_ok, spec_ok]
    refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val, item, rational_eq]⟩
    injection hv with hv
    exact ⟨_, hv.symm, .number hx⟩
  · simp only [Std.bind_ok, spec_ok]
    refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val, item, rational_eq]⟩
    injection hv with hv
    exact ⟨_, hv.symm, .ratio hx⟩

theorem gives_boolean (b : Bool) :
    evaluation.outcomes.boolean b ⦃ o => Gives .Boolean (.value (.boolean b)) o ⦄ := by
  unfold evaluation.outcomes.boolean
  simp only [spec_ok]
  refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val, item]⟩
  injection hv with hv
  exact ⟨_, hv.symm, .boolean⟩

theorem gives_veto (T : Specification.Kind) (m : Message) :
    evaluation.outcomes.veto m ⦃ o => Gives T (.veto (.computation m)) o ⦄ := gives_item_veto _ m

/-- 8.3: a result of an approximate function. -/
theorem gives_approximated {k : Amount} {x : math.approximate.Approximation}
    (hx : ∀ y, x = .Value y → Exact y) : evaluation.primitives.approximated k x
      ⦃ o => Gives (amountKind k) (approximation (Specification.amount k) x) o ⦄ := by
  unfold evaluation.primitives.approximated
  cases x with
  | Value y =>
    have hg := gives_value (k := k) ((exact_iff y).mp (hx y rfl))
    rw [← rational_eq] at hg
    exact hg
  | _ => exact gives_veto _ _

theorem approximated_outcome {k : Amount} {x : Result math.approximate.Approximation}
    {y : Result math.approximate.Approximation}
    (hx : x ⦃ r => (∀ z, r = .Value z → Exact z) ∧
      ∀ kind, Specification.approximated kind y = approximation kind r ⦄) :
    (do let r ← x
        evaluation.primitives.approximated k r)
      ⦃ o => Gives (amountKind k) (Specification.approximated (Specification.amount k) y) o ⦄ := by
  step with hx as ⟨r, hr, hy⟩
  rw [hy]
  exact gives_approximated hr

theorem gives_exact {k : Amount} {q : ℚ} {e : math.rationals.Exact} (he : Exactly q e) :
    evaluation.primitives.exact k e ⦃ o => Gives (amountKind k) (Specification.exact (Specification.amount k) q) o ⦄ := by
  classical
  unfold evaluation.primitives.exact
  cases e with
  | Value r =>
    obtain ⟨hr, hv⟩ := he.operand
    have hf : Fits q := fits_iff.mpr (hv ▸ hr.fits)
    simp only [Specification.exact, ite_eq_left hf]
    rw [← hv]
    exact gives_value hr
  | TooLarge =>
    have hf : ¬ Fits q := fun h => he (fits_iff.mp h)
    simp only [Specification.exact, ite_eq_right hf]
    exact gives_veto _ _

theorem divide_outcome {k : Amount} {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    evaluation.primitives.divide k a b ⦃ o => Gives (amountKind k) (divided (Specification.amount k)
      (Rational.value a / Rational.value b) (Rational.value b)) o ⦄ := by
  classical
  unfold evaluation.primitives.divide
  step with is_zero_rational_spec hb.wf as ⟨z, hz⟩
  split_ifs with h
  · rw [divided, ite_eq_left (hz.mp h)]
    exact gives_veto _ _
  · have hne : Rational.value b ≠ 0 := fun hx => h (hz.mpr hx)
    rw [divided, ite_eq_right hne]
    step with divide_spec ha hb hne as ⟨e, he⟩
    exact gives_exact he

theorem modulo_outcome {k : Amount} {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    evaluation.primitives.modulo k a b ⦃ o => Gives (amountKind k) (divided (Specification.amount k)
      (Rational.value a - Rational.value b * ⌊Rational.value a / Rational.value b⌋)
      (Rational.value b)) o ⦄ := by
  classical
  unfold evaluation.primitives.modulo
  step with is_zero_rational_spec hb.wf as ⟨z, hz⟩
  split_ifs with h
  · rw [divided, ite_eq_left (hz.mp h)]
    exact gives_veto _ _
  · have hne : Rational.value b ≠ 0 := fun hx => h (hz.mpr hx)
    rw [divided, ite_eq_right hne]
    step with modulo_spec ha hb hne as ⟨e, he⟩
    exact gives_exact he

theorem is_positive_spec {a : math.rationals.Rational} (ha : Operand a) :
    evaluation.primitives.is_positive a ⦃ b => b = true ↔ 0 < Rational.value a ⦄ := by
  unfold evaluation.primitives.is_positive
  step with is_negative_spec ha.wf as ⟨n, hn⟩
  split_ifs with h
  · have := hn.mp h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact not_lt.mpr this.le
  · step with is_zero_rational_spec ha.wf as ⟨z, hz⟩
    have hge : ¬ Rational.value a < 0 := fun hx => h (hn.mpr hx)
    have h2 := not_lt.mp hge
    cases z with
    | true => simp [hz.mp rfl]
    | false =>
      have : Rational.value a ≠ 0 := fun hx => by simpa using hz.mpr hx
      simpa using lt_of_le_of_ne h2 this.symm

theorem nearest_eq (q : ℚ) : nearest q = roundAway q := rfl

theorem round_outcome {k : Amount} {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    evaluation.primitives.round k a b ⦃ o => Gives (amountKind k) (stepped (Specification.amount k) nearest
      (Rational.value a) (Rational.value b)) o ⦄ := by
  classical
  unfold evaluation.primitives.round
  step with is_positive_spec hb as ⟨z, hz⟩
  split_ifs with h
  · have h0 := hz.mp h
    rw [stepped, ite_eq_left h0]
    step with round_spec ha hb h0 as ⟨e, he⟩
    exact gives_exact he
  · rw [stepped, ite_eq_right (fun hx => h (hz.mpr hx))]
    exact gives_veto _ _

theorem floor_outcome {k : Amount} {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    evaluation.primitives.floor k a b ⦃ o => Gives (amountKind k) (stepped (Specification.amount k) Int.floor
      (Rational.value a) (Rational.value b)) o ⦄ := by
  classical
  unfold evaluation.primitives.floor
  step with is_positive_spec hb as ⟨z, hz⟩
  split_ifs with h
  · have h0 := hz.mp h
    rw [stepped, ite_eq_left h0]
    step with floor_spec ha hb h0 as ⟨e, he⟩
    exact gives_exact he
  · rw [stepped, ite_eq_right (fun hx => h (hz.mpr hx))]
    exact gives_veto _ _

theorem ceiling_outcome {k : Amount} {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    evaluation.primitives.ceiling k a b ⦃ o => Gives (amountKind k) (stepped (Specification.amount k) Int.ceil
      (Rational.value a) (Rational.value b)) o ⦄ := by
  classical
  unfold evaluation.primitives.ceiling
  step with is_positive_spec hb as ⟨z, hz⟩
  split_ifs with h
  · have h0 := hz.mp h
    rw [stepped, ite_eq_left h0]
    step with ceiling_spec ha hb h0 as ⟨e, he⟩
    exact gives_exact he
  · rw [stepped, ite_eq_right (fun hx => h (hz.mpr hx))]
    exact gives_veto _ _

/-- A primitive gives what the rules give for these values. -/
def Applies (op : Operator) (vs : List Val) (T : Specification.Kind) (o : Outcome) : Prop :=
  ∃ o', Specification.apply op vs = some o' ∧ Gives T o' o

theorem applies {op : Operator} {vs : List Val} {T : Specification.Kind} {o' : Out} {x : Result Outcome}
    (hx : x ⦃ o => Gives T o' o ⦄) (ha : Specification.apply op vs = some o') :
    x ⦃ o => Applies op vs T o ⦄ := spec_mono hx fun _ ho => ⟨o', ha, ho⟩

/-- The operators of an order on numbers. -/
theorem ordered_outcome {op : Operator} {a b : math.rationals.Rational} (ha : Operand a)
    (hb : Operand b) {r : Bool}
    (hr : Specification.holds op (compare (Rational.value a) (Rational.value b)) = some r) :
    evaluation.primitives.ordered op a b ⦃ o => Gives .Boolean (.value (.boolean r)) o ⦄ := by
  unfold evaluation.primitives.ordered
  step with compare_spec ha hb as ⟨o, ho⟩
  rw [← orderingOf_rational ho] at hr
  step with holds_order_spec hr as ⟨x, hx⟩
  rw [hx]
  exact gives_boolean r

theorem exact_outcome {k : Amount} {q : ℚ} {x : Result math.rationals.Exact}
    (hx : x ⦃ e => Exactly q e ⦄) :
    (do let e ← x
        evaluation.primitives.exact k e) ⦃ o => Gives (amountKind k) (Specification.exact (Specification.amount k) q) o ⦄ := by
  step with hx as ⟨e, he⟩
  exact gives_exact he

/-! ### The rules of the operators -/

/-- The operators whose values are no texts, dates, times or ranges, and that are no approximate
functions. -/
def IsPlain (op : Operator) : Prop :=
  op ∉ [Operator.Sqrt, .Sin, .Cos, .Tan, .Asin, .Acos, .Atan, .Log, .Exp, .Power, .Range, .Entry,
    .Lookup]

/-- A value that is no text, date, time or range. -/
def PlainVal : Val → Prop
  | .text _ => False
  | .date _ => False
  | .time _ => False
  | .range _ _ => False
  | _ => True

/-- The operators of 8.2 on numbers, ratios, booleans and lists. -/
theorem apply_plain {op : Operator} {vs : List Val} (hop : IsPlain op)
    (hvs : ∀ v ∈ vs, PlainVal v) : Specification.apply op vs = applyPlain op vs := by
  have h1 : approximates op vs = none := by
    unfold approximates
    split <;> simp [IsPlain] at hop ⊢
  have h2 : applyDates op vs = none := by
    unfold applyDates
    split <;> simp [IsPlain, PlainVal] at hop hvs ⊢
  have h3 : applyIndex op vs = none := by
    unfold applyIndex
    split <;> simp [IsPlain] at hop ⊢
  rw [Specification.apply, h1, h2, h3]
  cases applyPlain op vs <;> rfl

/-- The result of an operator on one amount. -/
def AmountResult (op : Operator) (k T : Specification.Kind) : Prop :=
  (T = k ∧ op ∈ [Operator.Add, .Subtract, .Modulo, .Multiply, .Divide, .Round, .Floor, .Ceiling,
    .Power]) ∨ (T = .Boolean ∧ op ∈ [Operator.Less, .AtMost, .Greater, .AtLeast, .Is])

theorem Row.same {op : Operator} {k T : Specification.Kind} (hk : Numeric k) (h : Row op [k, k] T) :
    AmountResult op k T := by
  unfold AmountResult
  rcases hk with rfl | rfl <;> cases h <;> simp_all <;> tauto

theorem plainVal_amount (k : Amount) (q : ℚ) : PlainVal (Specification.amount k q) := by
  cases k <;> trivial

theorem apply_amounts {op : Operator} {k l : Amount} {a b : ℚ} (hop : IsPlain op) :
    Specification.apply op [Specification.amount k a, Specification.amount l b] =
      applyPlain op [Specification.amount k a, Specification.amount l b] := by
  refine apply_plain hop fun v hv => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact plainVal_amount _ _

theorem apply_amount {op : Operator} {k : Amount} {a : ℚ} (hop : IsPlain op) :
    Specification.apply op [Specification.amount k a] = applyPlain op [Specification.amount k a] := by
  refine apply_plain hop fun v hv => ?_
  rw [List.mem_singleton.mp hv]
  exact plainVal_amount _ _

theorem arithmetic_spec {op : Operator} {k : Amount} {a b : math.rationals.Rational} {T : Specification.Kind}
    (ha : Operand a) (hb : Operand b) (hr : Row op [amountKind k, amountKind k] T) :
    evaluation.primitives.arithmetic op k a b ⦃ o =>
      Applies op [Specification.amount k (Rational.value a), Specification.amount k (Rational.value b)] T o ⦄ := by
  have hk : Numeric (amountKind k) := by cases k <;> simp [amountKind, Numeric]
  rcases Row.same hk hr with ⟨rfl, hop⟩ | ⟨rfl, hop⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact applies (exact_outcome (add_spec ha hb)) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.arithmetic])
    · exact applies (exact_outcome (subtract_spec ha hb)) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.arithmetic])
    · exact applies (modulo_outcome ha hb) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.arithmetic])
    · exact applies (exact_outcome (multiply_spec ha hb)) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain])
    · exact applies (divide_outcome ha hb) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain])
    · exact applies (round_outcome ha hb) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.arithmetic])
    · exact applies (floor_outcome ha hb) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.arithmetic])
    · exact applies (ceiling_outcome ha hb) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.arithmetic])
    · refine applies (approximated_outcome
        (approximate_power_spec ((exact_iff a).mpr ha) ((exact_iff b).mpr hb))) ?_
      rw [rational_eq, rational_eq]
      cases k <;> simp [Specification.apply, approximates]
  · have hord : ∀ r, Specification.holds op (compare (Rational.value a) (Rational.value b)) = some r →
        Specification.apply op [Specification.amount k (Rational.value a), Specification.amount k (Rational.value b)] =
          some (.value (.boolean r)) := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rw [apply_amounts (by rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [IsPlain])]
      rcases hop with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Specification.holds, Option.some.injEq] at hr <;> subst hr <;>
        cases k <;>
        simp [applyPlain, Specification.arithmetic, compare_lt_iff_lt, compare_gt_iff_gt]
    obtain ⟨r, hr⟩ : ∃ r,
        Specification.holds op (compare (Rational.value a) (Rational.value b)) = some r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hs := applies (ordered_outcome ha hb hr) (hord r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> exact hs

theorem Row.mixed {op : Operator} {k l : Amount} {T : Specification.Kind} (hkl : k ≠ l)
    (h : Row op [amountKind k, amountKind l] T) :
    (op = .Multiply ∧ T = .Number) ∨ (op ∈ [Operator.Divide, .Power] ∧ T = amountKind k) := by
  cases k <;> cases l <;> simp only [amountKind, ne_eq, not_true] at h hkl ⊢ <;>
    cases h <;> simp_all

theorem mixed_spec {op : Operator} {a b : math.rationals.Rational} {T : Specification.Kind} {k l : Amount}
    (hkl : k ≠ l)
    (ha : Operand a) (hb : Operand b) (hr : Row op [amountKind k, amountKind l] T) :
    evaluation.primitives.mixed op k a b ⦃ o =>
      Applies op [Specification.amount k (Rational.value a), Specification.amount l (Rational.value b)] T o ⦄ := by
  unfold evaluation.primitives.mixed
  rcases Row.mixed hkl hr with ⟨rfl, rfl⟩ | ⟨hop, rfl⟩
  · exact applies (T := amountKind .Number) (exact_outcome (multiply_spec ha hb)) (by
      rw [apply_amounts (by simp [IsPlain])]
      cases k <;> cases l <;> simp [applyPlain] at hkl ⊢)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact applies (divide_outcome ha hb) (by
        rw [apply_amounts (by simp [IsPlain])]
        cases k <;> cases l <;> simp [applyPlain] at hkl ⊢)
    · refine applies (approximated_outcome
        (approximate_power_spec ((exact_iff a).mpr ha) ((exact_iff b).mpr hb))) ?_
      rw [rational_eq, rational_eq]
      cases k <;> cases l <;> simp [Specification.apply, approximates] at hkl ⊢

theorem value_outcome {k : Amount} {q : ℚ} {x : Result math.rationals.Rational}
    (hx : x ⦃ r => Operand r ∧ Rational.value r = q ⦄) :
    (do let r ← x
        evaluation.outcomes.value k r) ⦃ o => Gives (amountKind k) (.value (Specification.amount k q)) o ⦄ := by
  step with hx as ⟨r, hr, hv⟩
  rw [← hv]
  exact gives_value hr

theorem Row.single {op : Operator} {k : Amount} {T : Specification.Kind} (h : Row op [amountKind k] T) :
    (op ∈ [Operator.Absolute, .Round, .Floor, .Ceiling] ∧ T = amountKind k) ∨
    (op = .ToNumber ∧ k = .Ratio ∧ T = .Number) ∨ (op = .ToRatio ∧ k = .Number ∧ T = .Ratio) ∨
    (op ∈ [Operator.Sqrt, .Sin, .Cos, .Tan, .Asin, .Acos, .Atan, .Log, .Exp] ∧ k = .Number ∧
      T = .Number) := by
  cases k <;> simp only [amountKind] at h ⊢ <;> cases h <;> simp_all

theorem single_spec {op : Operator} {a : math.rationals.Rational} {T : Specification.Kind} {k : Amount}
    (ha : Operand a) (hr : Row op [amountKind k] T) :
    evaluation.primitives.single op k a ⦃ o => Applies op [Specification.amount k (Rational.value a)] T o ⦄ := by
  unfold evaluation.primitives.single
  have hx := (exact_iff a).mpr ha
  rcases Row.single hr with ⟨hop, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hop, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · exact applies (value_outcome (absolute_operand ha)) (by
        rw [apply_amount (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.single])
    · simp only
      step with one_rational_spec as ⟨q, hq, hv⟩
      exact applies (round_outcome ha hq) (by
        rw [hv, apply_amount (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.single])
    · simp only
      step with one_rational_spec as ⟨q, hq, hv⟩
      exact applies (floor_outcome ha hq) (by
        rw [hv, apply_amount (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.single])
    · simp only
      step with one_rational_spec as ⟨q, hq, hv⟩
      exact applies (ceiling_outcome ha hq) (by
        rw [hv, apply_amount (by simp [IsPlain])]
        cases k <;> simp [applyPlain, Specification.single])
  · refine applies (T := amountKind .Number) (value_outcome (q := Rational.value a) ?_) (by
      rw [apply_amount (by simp [IsPlain])]
      simp [applyPlain])
    rw [rational_clone_eq]
    simpa using ha
  · refine applies (T := amountKind .Ratio) (value_outcome (q := Rational.value a) ?_) (by
      rw [apply_amount (by simp [IsPlain])]
      simp [applyPlain])
    rw [rational_clone_eq]
    simpa using ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_sqrt_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_sin_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_cos_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_tan_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_asin_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_acos_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_atan_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_log_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]
    · refine applies (T := amountKind .Number) (approximated_outcome (approximate_exp_spec hx)) ?_
      rw [rational_eq]
      simp [Specification.apply, approximates]

/-! ### Items -/

theorem KindIs.number_of {i : Item} (h : KindIs i .Number) : ∃ q, i = .Number q ∧ Exact q := by
  cases h with
  | number h => exact ⟨_, rfl, h⟩

theorem KindIs.ratio_of {i : Item} (h : KindIs i .Ratio) : ∃ q, i = .Ratio q ∧ Exact q := by
  cases h with
  | ratio h => exact ⟨_, rfl, h⟩

theorem KindIs.date_of {i : Item} (h : KindIs i .Date) :
    ∃ d, i = .Date d ∧ Calendar.ValidDate d := by
  cases h with
  | date h => exact ⟨_, rfl, h⟩

/-- Two values of one ordered kind. -/
theorem KindIs.comparable {a b : Item} {k : Specification.Kind} (ha : KindIs a k) (hb : KindIs b k)
    (hk : Ordered k) : Comparable a b := by
  cases ha with
  | number ha => cases hb with | number hb => exact .number ha hb
  | ratio ha => cases hb with | ratio hb => exact .ratio ha hb
  | date ha => cases hb with | date hb => exact .date ha hb
  | time => cases hb with | time => exact .time
  | boolean => simp [Ordered] at hk
  | text => simp [Ordered] at hk

theorem unary_spec {op : Operator} {v : Item} {t T : Specification.Kind} (hv : KindIs v t)
    (hr : Row op [t] T) : evaluation.primitives.unary op v ⦃ o => Applies op [item v] T o ⦄ := by
  unfold evaluation.primitives.unary
  cases hv with
  | boolean =>
    cases hr <;> simp [Numeric] at *
    exact applies (gives_boolean _) (by
      rw [apply_plain (by simp [IsPlain]) (by simp [PlainVal, item])]
      simp [applyPlain, item])
  | @number q hq =>
    rw [show item (.Number q) = Specification.amount .Number (Rational.value q) by
      simp [item, rational_eq]]
    exact single_spec ((exact_iff _).mp hq) hr
  | @ratio q hq =>
    rw [show item (.Ratio q) = Specification.amount .Ratio (Rational.value q) by
      simp [item, rational_eq]]
    exact single_spec ((exact_iff _).mp hq) hr
  | @text t =>
    cases hr <;> simp [Numeric] at *
    refine applies (text_length_spec (alloc.vec.Vec.deref t)) ?_
    simp [Specification.apply, approximates, applyDates, item]
  | @date d hd =>
    cases hr <;> simp [Numeric] at *
    refine applies (to_time_outcome hd) ?_
    simp [Specification.apply, approximates, applyDates, calendarOut, item]
  | time => cases hr <;> simp [Numeric] at *

/-- The kinds of which a row takes two values. -/
theorem Row.two {op : Operator} {t u T : Specification.Kind} (h : Row op [t, u] T) :
    (Numeric t ∧ Numeric u) ∨ (t = u ∧ T = .Boolean ∧
      (op = .Is ∨ op ∈ [Operator.Less, .AtMost, .Greater, .AtLeast] ∧ Ordered t)) := by
  cases h <;> simp_all [Numeric]

theorem ordered_some {op : Operator} (h : op = .Is ∨ op ∈ [Operator.Less, .AtMost, .Greater,
    .AtLeast]) (o : Option Ordering) : ∃ o', ordered op o = some o' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases o <;> exact ⟨_, rfl⟩

theorem binary_spec {op : Operator} {v w : Item} {t u T : Specification.Kind} (hv : KindIs v t)
    (hw : KindIs w u) (hr : Row op [t, u] T) :
    evaluation.primitives.binary op v w ⦃ o => Applies op [item v, item w] T o ⦄ := by
  unfold evaluation.primitives.binary
  have hn : ∀ q, item (.Number q) = Specification.amount .Number (Rational.value q) :=
    fun q => by simp [item, rational_eq]
  have hq : ∀ q, item (.Ratio q) = Specification.amount .Ratio (Rational.value q) :=
    fun q => by simp [item, rational_eq]
  rcases Row.two hr with ⟨ht, hu⟩ | ⟨rfl, rfl, hop⟩
  · rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · obtain ⟨a, rfl, ha⟩ := hv.number_of
      obtain ⟨b, rfl, hb⟩ := hw.number_of
      simp only [evaluation.primitives.number_first, hn]
      exact arithmetic_spec ((exact_iff _).mp ha) ((exact_iff _).mp hb) hr
    · obtain ⟨a, rfl, ha⟩ := hv.number_of
      obtain ⟨b, rfl, hb⟩ := hw.ratio_of
      simp only [evaluation.primitives.number_first, hn, hq]
      exact mixed_spec (by simp) ((exact_iff _).mp ha) ((exact_iff _).mp hb) hr
    · obtain ⟨a, rfl, ha⟩ := hv.ratio_of
      obtain ⟨b, rfl, hb⟩ := hw.number_of
      simp only [evaluation.primitives.ratio_first, hn, hq]
      exact mixed_spec (by simp) ((exact_iff _).mp ha) ((exact_iff _).mp hb) hr
    · obtain ⟨a, rfl, ha⟩ := hv.ratio_of
      obtain ⟨b, rfl, hb⟩ := hw.ratio_of
      simp only [evaluation.primitives.ratio_first, hq]
      exact arithmetic_spec ((exact_iff _).mp ha) ((exact_iff _).mp hb) hr
  · cases hv with
    | @boolean a => cases hw with
      | @boolean b =>
        have : op = .Is := by simpa [Ordered] using hop
        subst this
        simp only [evaluation.primitives.boolean_first, evaluation.primitives.booleans]
        exact applies (gives_boolean _) (by
          rw [apply_plain (by simp [IsPlain]) (by simp [PlainVal, item])]
          cases a <;> cases b <;> simp [applyPlain, item])
    | number ha => cases hw with
      | number hb =>
        simp only [evaluation.primitives.number_first, hn]
        exact arithmetic_spec ((exact_iff _).mp ha) ((exact_iff _).mp hb) hr
    | ratio ha => cases hw with
      | ratio hb =>
        simp only [evaluation.primitives.ratio_first, hq]
        exact arithmetic_spec ((exact_iff _).mp ha) ((exact_iff _).mp hb) hr
    | @text a => cases hw with
      | @text b =>
        have : op = .Is := by simpa [Ordered] using hop
        subst this
        exact applies (text_first_spec a b) (by simp [Specification.apply, approximates, applyDates, item])
    | @date a ha => cases hw with
      | @date b hb =>
        have hop' := hop.imp_right And.left
        obtain ⟨o', ho'⟩ := ordered_some hop' (compareVals (.date a) (.date b))
        refine applies (two_dates_spec ha hb ho') ?_
        rw [← ho']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hop'
        rcases hop' with rfl | rfl | rfl | rfl | rfl <;>
          simp [Specification.apply, approximates, applyDates, item, ho']
    | @time a ha => cases hw with
      | @time b hb =>
        by_cases his : op = .Is
        · subst his
          exact applies (same_times_spec a b) (by simp [Specification.apply, approximates, applyDates, item])
        · have hop' := hop.imp_right And.left
          obtain ⟨o', ho'⟩ := ordered_some hop' (compareVals (.time a) (.time b))
          refine applies (two_times_spec his ho') ?_
          rw [← ho']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hop'
          rcases hop' with rfl | rfl | rfl | rfl | rfl <;>
            simp [Specification.apply, approximates, applyDates, item, ho'] at his ⊢

/-- The operators that take items, but for `range` and `member`. -/
theorem two_items_eq {op : Operator} (h : op ≠ .Range) (h' : op ≠ .Member) (v w : Item) :
    evaluation.primitives.two_items op v w = evaluation.primitives.binary op v w := by
  cases op with
  | Range => exact absurd rfl h
  | Member => exact absurd rfl h'
  | _ => rfl

theorem Row.plain {op : Operator} {ks : List Specification.Kind} {T : Specification.Kind} (h : Row op ks T) :
    op ≠ .Range ∧ op ≠ .Member := by
  cases h <;> simp_all <;> constructor <;> rintro rfl <;> simp_all

/-- The operators that are not of indices. -/
def Unindexed (op : Operator) : Prop := op ≠ .Entry ∧ op ≠ .Lookup

theorem Row.unindexed {op : Operator} {ks : List Specification.Kind} {T : Specification.Kind}
    (h : Row op ks T) : Unindexed op := by
  constructor <;> rintro rfl <;> cases h <;> simp_all

theorem apply_few_eq {op : Operator} (hop : Unindexed op) (vs : Slice Value) :
    evaluation.primitives.apply op vs = evaluation.primitives.apply_few op vs := by
  cases op with
  | Entry => exact absurd rfl hop.1
  | Lookup => exact absurd rfl hop.2
  | _ => rfl

/-- `apply` on one value. -/
theorem apply_one_eq {op : Operator} (hop : Unindexed op) {vs : Slice Value} {v : Value}
    (h : vs.val = [v]) :
    evaluation.primitives.apply op vs = evaluation.primitives.apply_one op v := by
  have hlen : vs.val.length = 1 := by rw [h]; rfl
  have h1 : vs.len = 1#usize := by scalar_tac
  have h0 : Slice.index_usize vs 0#usize ⦃ x => x = v ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  obtain ⟨x, hx, rfl⟩ := spec_imp_exists h0
  rw [apply_few_eq hop]
  simp only [evaluation.primitives.apply_few, h1, ite_true, hx, Std.bind_ok]

/-- `apply` on two values. -/
theorem apply_two_eq {op : Operator} (hop : Unindexed op) {vs : Slice Value} {v w : Value}
    (h : vs.val = [v, w]) :
    evaluation.primitives.apply op vs = evaluation.primitives.apply_two op v w := by
  have hlen : vs.val.length = 2 := by rw [h]; rfl
  have h1 : ¬ vs.len = 1#usize := by scalar_tac
  have h0 : Slice.index_usize vs 0#usize ⦃ x => x = v ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  have h2 : Slice.index_usize vs 1#usize ⦃ x => x = w ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  obtain ⟨x, hx, rfl⟩ := spec_imp_exists h0
  obtain ⟨y, hy, rfl⟩ := spec_imp_exists h2
  rw [apply_few_eq hop]
  simp only [evaluation.primitives.apply_few, h1, ite_false, hx, hy, Std.bind_ok]

/-! ## Rows of the operator table -/

/-- 8: `apply` on values of the kinds the operator takes. -/
theorem apply_spec (U : Universe) (op : Operator) (vs : Slice Value) {ts : List Specification.Kind}
    {T : Specification.Kind} (hv : List.Forall₂ ValueOfKind vs.val ts) (hr : Row op ts T) :
    evaluation.primitives.apply op vs ⦃ o => WfOutcome U o ∧ OfKind o T ∧
      Specification.apply op (vs.val.map val) = some (out o) ⦄ := by
  have fin : ∀ o, Applies op (vs.val.map val) T o → WfOutcome U o ∧ OfKind o T ∧
      Specification.apply op (vs.val.map val) = some (out o) := by
    rintro o ⟨o', h1, h2⟩
    exact ⟨h2.notMissing U, h2.typed, by rw [h1, h2.out]⟩
  have hlen : ts.length = 1 ∨ ts.length = 2 := by cases hr <;> simp
  have hl := hv.length_eq
  rcases hlen with h | h
  · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp h
    obtain ⟨v, hvs⟩ := List.length_eq_one_iff.mp (hl.trans h)
    rw [apply_one_eq (Row.unindexed hr) hvs]
    rw [hvs] at hv fin
    cases hv with
    | cons hv _ =>
      obtain ⟨i, rfl, hi⟩ := hv
      rw [hvs]
      exact spec_mono (unary_spec hi hr) fin
  · obtain ⟨t, u, rfl⟩ := List.length_eq_two.mp h
    obtain ⟨v, w, hvs⟩ := List.length_eq_two.mp (hl.trans h)
    rw [apply_two_eq (Row.unindexed hr) hvs]
    rw [hvs] at hv fin
    cases hv with
    | cons hv hv' =>
      cases hv' with
      | cons hw _ =>
        obtain ⟨i, rfl, hi⟩ := hv
        obtain ⟨j, rfl, hj⟩ := hw
        rw [hvs]
        have hp := Row.plain hr
        refine spec_mono ?_ fin
        simp only [evaluation.primitives.apply_two, evaluation.primitives.item_first, two_items_eq hp.1 hp.2]
        exact binary_spec hi hj hr

/-! ## Lists (7.10) -/

/-- `++` gives the elements of both lists. -/
theorem append_outcome_spec (vs : Slice Value) {a b : alloc.vec.Vec Element}
    (hvs : vs.val = [.List a, .List b]) (hl : a.val.length + b.val.length ≤ Usize.max) :
    evaluation.primitives.apply .Append vs ⦃ o => ∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
      r.val = a.val ++ b.val ∧ Specification.apply .Append (vs.val.map val) = some (out o) ⦄ := by
  rw [apply_two_eq (by simp [Unindexed]) hvs, hvs]
  simp only [evaluation.primitives.apply_two, evaluation.primitives.list_first,
    evaluation.primitives.append_lists]
  have hs := append_spec (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) (by simpa using hl)
  step with hs as ⟨r, hr⟩
  rw [deref_val, deref_val] at hr
  refine ⟨r, rfl, hr, ?_⟩
  rw [apply_plain (by simp [IsPlain]) (by simp [PlainVal, val])]
  simp [applyPlain, val, out, hr]

/-- `top` gives the first elements of a list, or a veto. -/
theorem top_outcome_spec (vs : Slice Value) {a : alloc.vec.Vec Element} {q : math.rationals.Rational}
    (hvs : vs.val = [.List a, .Item (.Number q)]) (hq : Exact q)
    (hl : a.val.length ≤ 1048576) :
    evaluation.primitives.apply .Top vs ⦃ o =>
      (∀ v, o = .Value v → ∃ r : alloc.vec.Vec Element, v = .List r ∧ r.val <+: a.val) ∧
      (∀ U, WfOutcome U o) ∧ Specification.apply .Top (vs.val.map val) = some (out o) ⦄ := by
  rw [apply_two_eq (by simp [Unindexed]) hvs, hvs]
  simp only [evaluation.primitives.apply_two, evaluation.primitives.list_first,
    evaluation.primitives.top_of, evaluation.primitives.top_item]
  have hs := top_spec (alloc.vec.Vec.deref a) q hq (by simpa using hl)
  refine spec_mono hs fun o ho => ?_
  rw [deref_val] at ho
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨h3, fun U ks hks => ?_, ?_⟩
  · rcases h2 with ⟨r, rfl, -⟩ | rfl <;> simp at hks
  · rw [apply_plain (by simp [IsPlain]) (by simp [PlainVal, val, item])]
    simp [applyPlain, val, item, h1]

/-! ## Bases (7.11) -/

/-- The base of an item. -/
def baseItem : Item → Item
  | .Measure m => .Number m.magnitude
  | i => i

/-- The base of a value (3.1). -/
def baseValue : Value → Value
  | .Item i => .Item (baseItem i)
  | v => v

theorem val_baseValue (v : Value) : val (baseValue v) = Specification.base (val v) := by
  cases v with
  | Item i => cases i <;> rfl
  | List es => rfl

theorem baseValue_map (vs : List Value) :
    (vs.map baseValue).map val = (vs.map val).map Specification.base := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun v _ => val_baseValue v

theorem base_value_spec (v : Value) : evaluation.measures.base v ⦃ r => r = baseValue v ⦄ := by
  unfold evaluation.measures.base
  cases v with
  | Item i =>
    cases i <;>
      simp [evaluation.measures.base_item, item_clone, rational_clone_eq, baseValue, baseItem]
  | List es => simp [value_clone, baseValue]

/-- The bases of values. -/
theorem bases_spec (vs : Slice Value) :
    evaluation.measures.bases vs ⦃ r => r.val = vs.val.map baseValue ⦄ := by
  have hmax : vs.val.length ≤ Usize.max := vs.property
  have hloop := build_loop_spec (Slice.len vs) (fun a i => evaluation.measures.add_base a vs i)
    (fun i a => a.val = (vs.val.take i).map baseValue) (alloc.vec.Vec.new Value) (by simp) (by
      intro a i hi ha
      have hi' : i.val < vs.val.length := by simpa using hi
      have hl : a.val.length < Usize.max := by
        rw [ha]
        simp only [List.length_map, List.length_take]
        omega
      unfold evaluation.measures.add_base vectors.pushed
      step as ⟨v, hv⟩
      have hg : vs.val[i.val]? = some v := by rw [List.getElem?_eq_getElem hi', hv]
      step with base_value_spec v as ⟨w, hw⟩
      step as ⟨r, hr⟩
      rw [hr, ha, take_next hg, hw]
      simp) (fun a i => evaluation.measures.bases_loop.body vs a i) (fun _ _ => rfl)
  unfold evaluation.measures.bases evaluation.measures.bases_loop
  refine spec_mono hloop fun r hr => ?_
  rw [hr]
  simp

/-- The operators that read the bases of their operands. -/
def ReadsBases (op : Operator) : Prop := op ≠ .Range ∧ op ≠ .Member

/-- `apply_bases` is `apply` on the bases. -/
theorem apply_bases_of {op : Operator} (hop : ReadsBases op) {vs : Slice Value}
    {P : Outcome → Prop}
    (h : ∀ s : Slice Value, s.val = vs.val.map baseValue → evaluation.primitives.apply op s ⦃ o => P o ⦄) :
    evaluation.measures.apply_bases op vs ⦃ o => P o ⦄ := by
  have hb : (do
      let v ← evaluation.measures.bases vs
      evaluation.primitives.apply op (alloc.vec.Vec.deref v)) ⦃ o => P o ⦄ := by
    step with bases_spec vs as ⟨r, hr⟩
    exact h _ (by rw [deref_val, hr])
  unfold evaluation.measures.apply_bases
  cases op with
  | Range => exact absurd rfl hop.1
  | Member => exact absurd rfl hop.2
  | _ => exact hb

theorem applyBases_of {op : Operator} (hop : ReadsBases op) {vs : List Value} {o : Outcome}
    (h : Specification.apply op ((vs.map baseValue).map val) = some (out o)) :
    out o = Specification.applyBases op (vs.map val) := by
  rw [Specification.applyBases, ite_eq_right (not_or.mpr hop), ← baseValue_map, h]
  rfl

/-- `range` and `member` read their operands as they are. -/
theorem apply_values_eq {op : Operator} (hop : op = .Range ∨ op = .Member) (vs : Slice Value) :
    evaluation.measures.apply_bases op vs = evaluation.primitives.apply op vs := by
  rcases hop with rfl | rfl <;> rfl

theorem applyValues_eq {op : Operator} (hop : op = .Range ∨ op = .Member) (vs : List Val) :
    Specification.applyBases op vs = (Specification.apply op vs).getD (.veto (.missing ∅)) := by
  rw [Specification.applyBases, ite_eq_left hop]

/-- 7.11: a primitive on values whose bases are of the kinds the operator takes. -/
theorem apply_bases_spec (U : Universe) (op : Operator) (vs : Slice Value) {ts : List Specification.Kind}
    {T : Specification.Kind} (hv : List.Forall₂ ValueOfKind (vs.val.map baseValue) ts) (hr : Row op ts T) :
    evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OfKind o T ∧
      out o = Specification.applyBases op (vs.val.map val) ⦄ := by
  refine apply_bases_of (Row.plain hr) fun s hs => ?_
  refine spec_mono (apply_spec U op s (by rw [hs]; exact hv) hr) fun o ho => ?_
  refine ⟨ho.1, ho.2.1, applyBases_of (Row.plain hr) ?_⟩
  rw [← hs]
  exact ho.2.2

/-! ### Dates -/

theorem apply_gives {op : Operator} {vs : List Val} {P : Item → Prop} {o' : Out}
    {x : Result Outcome} (hx : x ⦃ o => GivesItem P o' o ⦄) (ha : Specification.apply op vs = some o') :
    x ⦃ o => (∀ U, WfOutcome U o) ∧ (∀ v, o = .Value v → ∃ i, v = .Item i ∧ P i) ∧
      Specification.apply op vs = some (out o) ⦄ :=
  spec_mono hx fun _ ho => ⟨ho.notMissing, ho.typed, by rw [ho.out, ha]⟩

/-- `shift_duration` and `shift_calendar` (8.4). -/
theorem shift_outcome_spec (U : Universe) {op : Operator}
    (hop : op = .ShiftDuration ∨ op = .ShiftCalendar) (vs : Slice Value) {d : math.calendar.Date}
    {w : Value} {q : math.rationals.Rational} (hvs : vs.val = [.Item (.Date d), w])
    (hw : baseValue w = .Item (.Number q)) (hd : Calendar.ValidDate d) (hq : Exact q) :
    evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OfKind o .Date ∧
      out o = Specification.applyBases op (vs.val.map val) ⦄ := by
  have hplain : ReadsBases op := by rcases hop with rfl | rfl <;> simp [ReadsBases]
  have hqo := (exact_iff q).mp hq
  refine apply_bases_of hplain fun s hs => ?_
  have hs' : s.val = [.Item (.Date d), .Item (.Number q)] := by
    rw [hs, hvs, List.map_cons, List.map_singleton, hw]
    rfl
  rw [apply_two_eq (by rcases hop with rfl | rfl <;> simp [Unindexed]) hs']
  simp only [evaluation.primitives.apply_two, evaluation.primitives.item_first, two_items_eq hplain.1 hplain.2,
    evaluation.primitives.binary, evaluation.dates.date_first]
  have hfin : ∀ o, (∀ U, WfOutcome U o) ∧ OfKind o .Date ∧
      Specification.apply op (s.val.map val) = some (out o) → WfOutcome U o ∧ OfKind o .Date ∧
        out o = Specification.applyBases op (vs.val.map val) :=
    fun o ho => ⟨ho.1 U, ho.2.1, applyBases_of hplain (by rw [← hs]; exact ho.2.2)⟩
  refine spec_mono ?_ hfin
  rw [hs']
  rcases hop with rfl | rfl
  · exact apply_gives (shift_duration_spec hd hqo)
      (by simp [Specification.apply, approximates, applyDates, val, item, rational_eq])
  · exact apply_gives (shift_calendar_spec hd hqo)
      (by simp [Specification.apply, approximates, applyDates, val, item, rational_eq])

/-- `span_duration` and `span_calendar` (8.4). -/
theorem span_outcome_spec (U : Universe) {op : Operator}
    (hop : op = .SpanDuration ∨ op = .SpanCalendar) (vs : Slice Value) {a b : math.calendar.Date}
    (hvs : vs.val = [.Item (.Range ⟨.Date a, .Date b⟩)]) (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) (hab : Calendar.instant a ≤ Calendar.instant b) :
    evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OfKind o .Number ∧
      out o = Specification.applyBases op (vs.val.map val) ⦄ := by
  have hplain : ReadsBases op := by rcases hop with rfl | rfl <;> simp [ReadsBases]
  refine apply_bases_of hplain fun s hs => ?_
  have hs' : s.val = [.Item (.Range ⟨.Date a, .Date b⟩)] := by
    rw [hs, hvs]
    rfl
  rw [apply_one_eq (by rcases hop with rfl | rfl <;> simp [Unindexed]) hs']
  have hfin : ∀ o, (∀ U, WfOutcome U o) ∧ OfKind o .Number ∧
      Specification.apply op (s.val.map val) = some (out o) → WfOutcome U o ∧ OfKind o .Number ∧
        out o = Specification.applyBases op (vs.val.map val) :=
    fun o ho => ⟨ho.1 U, ho.2.1, applyBases_of hplain (by rw [← hs]; exact ho.2.2)⟩
  refine spec_mono ?_ hfin
  rw [hs']
  rcases hop with rfl | rfl
  · exact apply_gives (span_duration_spec ha hb)
      (by simp [Specification.apply, approximates, applyDates, val, item, endVal])
  · exact apply_gives (span_calendar_spec ha hb hab)
      (by simp [Specification.apply, approximates, applyDates, val, item, endVal])

/-- The calendar year, month or week of a date (8.4). -/
theorem calendar_outcome_spec {op : Operator}
    (hop : op = .CalendarYear ∨ op = .CalendarMonth ∨ op = .CalendarWeek) (vs : Slice Value)
    {d : math.calendar.Date} (hvs : vs.val = [.Item (.Date d)]) (hd : Calendar.ValidDate d) :
    evaluation.measures.apply_bases op vs ⦃ o => (∀ U, WfOutcome U o) ∧
      (∀ v, o = .Value v → ∃ i, v = .Item i ∧ IsDateRange i) ∧
      out o = Specification.applyBases op (vs.val.map val) ⦄ := by
  have hplain : ReadsBases op := by rcases hop with rfl | rfl | rfl <;> simp [ReadsBases]
  refine apply_bases_of hplain fun s hs => ?_
  have hs' : s.val = [.Item (.Date d)] := by rw [hs, hvs]; rfl
  rw [apply_one_eq (by rcases hop with rfl | rfl | rfl <;> simp [Unindexed]) hs']
  refine spec_mono (calendar_outcome hd hop) ?_
  rintro o ⟨o', ho', ho⟩
  refine ⟨ho.notMissing, ho.typed, applyBases_of hplain ?_⟩
  rw [← hs, hs', ho.out, ← ho']
  rcases hop with rfl | rfl | rfl <;>
    simp [Specification.apply, approximates, applyDates, calendarOut, val, item]

/-! ## Ranges (7.12) -/

/-- The order of two values in the other direction. -/
theorem compareVals_swap (a b : Val) :
    compareVals b a = (compareVals a b).map Ordering.swap := by
  have h1 : ∀ x y : ℚ, (compare x y).swap = compare y x :=
    fun _ _ => Std.OrientedOrd.eq_swap.symm
  have h2 : ∀ x y : Int, (compare x y).swap = compare y x :=
    fun _ _ => Std.OrientedOrd.eq_swap.symm
  cases a <;> cases b <;> simp only [compareVals, Option.map_none, Option.map_some, h1, h2]
  split_ifs <;> simp_all

/-- An item of an ordered kind as an end. -/
theorem Comparable.ends {a b : Item} (h : Comparable a b) :
    evaluation.primitives.end_of a ⦃ e => endItem e = a ⦄ ∧ evaluation.primitives.end_of b ⦃ e => endItem e = b ⦄ := by
  cases h <;> simp [evaluation.primitives.end_of, rational_clone_eq, measure_clone, endItem]

/-- A range between two values, with its ends in order. -/
def IsRangeOf (a b i : Item) : Prop :=
  ∃ x : evaluation.values.Range, i = .Range x ∧ OrderedRange x ∧
    ((endItem x.lower = a ∧ endItem x.upper = b) ∨ (endItem x.lower = b ∧ endItem x.upper = a))

theorem range_spec {a b : Item} (h : Comparable a b) {o : Ordering}
    (ho : compareVals (item a) (item b) = some o) (hne : o ≠ .gt) :
    evaluation.primitives.range a b
      ⦃ r => GivesItem (IsRangeOf a b) (.value (.range (item a) (item b))) r ⦄ := by
  unfold evaluation.primitives.range
  step with h.ends.1 as ⟨l, hl⟩
  step with h.ends.2 as ⟨u, hu⟩
  refine ⟨fun U ks h => by simp at h, fun v hv => ?_, ?_⟩
  · cases hv
    refine ⟨_, rfl, _, rfl, ⟨o, ?_, hne⟩, .inl ⟨hl, hu⟩⟩
    rw [← item_endItem, ← item_endItem, hl, hu, ho]
  · rw [← hl, ← hu, item_endItem, item_endItem]
    rfl

theorem Comparable.symm {a b : Item} (h : Comparable a b) : Comparable b a := by
  cases h with
  | number ha hb => exact .number hb ha
  | ratio ha hb => exact .ratio hb ha
  | measure ha hb => exact .measure hb ha
  | date ha hb => exact .date hb ha
  | time => exact .time

/-- `range`: the two values as ends, the lesser as the lower one. -/
theorem range_of_spec {a b : Item} (h : Comparable a b) : evaluation.primitives.range_of a b ⦃ o =>
    ∃ o', Specification.apply .Range [item a, item b] = some o' ∧ GivesItem (IsRangeOf a b) o' o ⦄ := by
  unfold evaluation.primitives.range_of
  step with compare_items_spec h as ⟨o, ho⟩
  have happ : ∀ x, compareVals (item a) (item b) = x → Specification.apply .Range [item a, item b] =
      some (match x with
        | none => .veto (.computation .NoOrdering)
        | some .gt => .value (.range (item b) (item a))
        | some _ => .value (.range (item a) (item b))) := by
    rintro x rfl
    simp only [Specification.apply, approximates, applyDates, Option.none_or, Option.some_or]
    rfl
  cases o with
  | none =>
    exact spec_mono (gives_item_veto _ _) fun r hr => ⟨_, happ none ho.symm, hr⟩
  | some o =>
    cases o with
    | Less =>
      exact spec_mono (range_spec h ho.symm (by simp [orderingOf])) fun r hr =>
        ⟨_, happ (some .lt) ho.symm, hr⟩
    | Equal =>
      exact spec_mono (range_spec h ho.symm (by simp [orderingOf])) fun r hr =>
        ⟨_, happ (some .eq) ho.symm, hr⟩
    | Greater =>
      have hb : compareVals (item b) (item a) = some .lt := by
        rw [compareVals_swap, ← ho]
        rfl
      refine spec_mono (range_spec h.symm hb (by simp)) fun r hr =>
        ⟨_, happ (some .gt) ho.symm, hr.mono ?_⟩
      rintro i ⟨x, hx, hor, hends⟩
      exact ⟨x, hx, hor, hends.symm⟩

theorem is_within_spec (l u : Option math.orders.Order) : evaluation.primitives.is_within l u ⦃ o =>
    Gives .Boolean (match l.map orderingOf, u.map orderingOf with
      | some l, some h => .value (.boolean (decide (l ≠ .gt ∧ h = .gt)))
      | _, _ => .veto (.computation .NoOrdering)) o ⦄ := by
  unfold evaluation.primitives.is_within
  cases l with
  | none => exact gives_veto _ _
  | some l =>
    cases u with
    | none => exact gives_veto _ _
    | some u =>
      have hb : ∀ b, b = decide (orderingOf l ≠ .gt ∧ orderingOf u = .gt) →
          evaluation.outcomes.boolean b ⦃ o => Gives .Boolean (.value (.boolean
            (decide (orderingOf l ≠ .gt ∧ orderingOf u = .gt)))) o ⦄ := by
        rintro b rfl
        exact gives_boolean _
      cases l <;> cases u <;>
        simp only [math.orders.is_greater, Std.bind_ok, Bool.false_eq_true, ite_false, ite_true] <;>
        exact hb _ (by simp [orderingOf])

/-- `member`: at or after the lower end, and before the upper end. -/
theorem member_spec {a : Item} {x : evaluation.values.Range} (hl : Comparable (endItem x.lower) a)
    (hu : Comparable (endItem x.upper) a) : evaluation.primitives.member a x ⦃ o =>
    Applies .Member [item a, item (.Range x)] .Boolean o ⦄ := by
  unfold evaluation.primitives.member
  step with end_item_spec x.lower as ⟨i, hi⟩
  rw [hi]
  step with compare_items_spec hl as ⟨o, ho⟩
  step with end_item_spec x.upper as ⟨j, hj⟩
  rw [hj]
  step with compare_items_spec hu as ⟨o', ho'⟩
  refine applies (is_within_spec o o') ?_
  rw [ho, ho', item_endItem, item_endItem, item]
  simp only [Specification.apply, approximates, applyDates, Option.none_or, Option.some_or]
  rfl

/-! ## The primitives with their types (6.3) -/

/-- An item of a base type with a kind is of the kind. -/
theorem _root_.Lemma.Specification.ItemIs.kind {p : Program} {frames : List Frame} {n : Nat} {i : Item} {T : Base}
    {k : Specification.Kind} (h : ItemIs p frames n i T) (hk : baseKind T = some k) : KindIs i k := by
  cases h with
  | boolean h => rw [h] at hk; cases hk; exact .boolean
  | number h hr => rw [h] at hk; cases hk; exact .number hr
  | ratio h hr => rw [h] at hk; cases hk; exact .ratio hr
  | instance' => simp [baseKind] at hk
  | row => simp [baseKind] at hk
  | measure => simp [baseKind] at hk
  | text h ht => rw [h] at hk; cases hk; exact .text ht
  | date h hd => rw [h] at hk; cases hk; exact .date hd
  | time h ht => rw [h] at hk; cases hk; exact .time ht
  | range => simp [baseKind] at hk
  | index => simp [baseKind] at hk

/-- A value of a type with a kind is an item of the kind. -/
theorem _root_.Lemma.Specification.ValueIs.kind {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {k : Specification.Kind} (h : ValueIs p frames key v T) (hk : kindOfType T = some k) :
    ValueOfKind v k := by
  unfold kindOfType at hk
  cases h with
  | item hl h =>
    rw [ite_eq_left hl] at hk
    exact ⟨_, rfl, h.kind hk⟩
  | list hl => rw [ite_eq_right hl] at hk; simp at hk

/-- The base of a value of a kind is the value. -/
theorem ValueOfKind.base {v : Value} {k : Specification.Kind} (h : ValueOfKind v k) :
    ValueOfKind (baseValue v) k := by
  obtain ⟨i, rfl, hi⟩ := h
  exact ⟨i, by cases hi <;> rfl, hi⟩

/-- A value of a measure type is a measure. -/
theorem _root_.Lemma.Specification.ValueIs.measure_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {t : MeasureType} (h : ValueIs p frames key v T) (ht : IsMeasure T t) :
    ∃ m : Measure, v = .Item (.Measure m) ∧ m.family = t.family ∧ Exact m.magnitude ∧
      OwnerIs p frames t m.owner := by
  obtain ⟨hl, hb⟩ := ht
  cases h with
  | item _ h =>
    rw [hb] at h
    cases h with
    | measure hf hx ho => exact ⟨_, rfl, hf, hx, ho⟩
    | _ h => simp [baseKind] at h
  | list h => exact absurd hl h

/-- A measure is of every measure type of its family and with its owner. -/
theorem measure_valueIs {p : Program} {frames : List Frame} {key : Key} {m : Measure} {T : Ty}
    {t : MeasureType} (ht : IsMeasure T t) (hf : m.family = t.family) (hx : Exact m.magnitude)
    (ho : OwnerIs p frames t m.owner) :
    ValueIs p frames key (.Item (.Measure m)) T :=
  .item ht.1 (by rw [ht.2]; exact .measure hf hx ho)

/-- The base of a value is of the kind of the base of its type. -/
theorem _root_.Lemma.Specification.ValueIs.base {p : Program} {frames : List Frame} {key : Key} {v : Value} {e : Usize}
    {node : Node} {k : Specification.Kind} (hn : p.terms.val[e.val]? = some node)
    (h : ValueIs p frames key v node.ty) (hk : HasBase p e k) : ValueOfKind (baseValue v) k := by
  rcases hk with ⟨n, hn', hkn⟩ | ⟨rfl, n, t, hn', ht, -⟩
  · rw [hn] at hn'
    cases hn'
    exact (h.kind hkn).base
  · rw [hn] at hn'
    cases hn'
    obtain ⟨m, rfl, -, hx, -⟩ := h.measure_of ht
    exact ⟨_, rfl, .number hx⟩

/-- The bases of the values of operands are of the kinds of their bases. -/
theorem bases_of_kinds {p : Program} {frames : List Frame} {key : Key} {es : List Usize}
    {ks : List Specification.Kind} {vs : List Value} (hk : List.Forall₂ (HasBase p) es ks)
    (hv : List.Forall₂ (fun e v => ∃ node, p.terms.val[e.val]? = some node ∧
      ValueIs p frames key v node.ty) es vs) :
    List.Forall₂ ValueOfKind (vs.map baseValue) ks := by
  induction hk generalizing vs with
  | nil => cases hv; exact .nil
  | cons h _ ih =>
    cases hv with
    | cons h' hv =>
      obtain ⟨n, hn, hvn⟩ := h'
      exact .cons (hvn.base hn h) (ih hv)

theorem MeasuresTyped.row {p : Program} {op : Operator} {es : List Usize} {T : Ty}
    (h : MeasuresTyped p op es T) :
    ∃ ks k, List.Forall₂ (HasBase p) es ks ∧ Row op ks k ∧ kindOfType T = some k := by
  rcases h with ⟨hc, hT, a, b, rfl, n, t, hn, ht, n', t', hn', ht', -⟩ |
    ⟨-, hT, a, b, k, l, rfl, ha, hb, hr⟩
  · refine ⟨[.Number, .Number], .Boolean, .cons (.inr ⟨rfl, n, t, hn, ht, trivial⟩)
      (.cons (.inr ⟨rfl, n', t', hn', ht', trivial⟩) .nil), ?_, hT⟩
    simp only [Comparison, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact .ordering (by simp) (by simp [Ordered])
    · exact .ordering (by simp) (by simp [Ordered])
    · exact .ordering (by simp) (by simp [Ordered])
    · exact .ordering (by simp) (by simp [Ordered])
    · exact .is
  · exact ⟨[k, l], .Number, .cons ha (.cons hb .nil), hr, hT⟩

/-- A value of a kind is of every type with the kind. -/
theorem ValueOfKind.valueIs {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {k : Specification.Kind} (h : ValueOfKind v k) (hk : kindOfType T = some k) :
    ValueIs p frames key v T := by
  unfold kindOfType at hk
  split_ifs at hk with hl
  obtain ⟨i, rfl, hi⟩ := h
  refine .item hl ?_
  cases hi with
  | boolean => exact .boolean hk
  | number hr => exact .number hk hr
  | ratio hr => exact .ratio hk hr
  | text ht => exact .text hk ht
  | date hd => exact .date hk hd
  | time ht => exact .time hk ht

/-- A value of a range type is a range. Its ends are of the type of the ends, and in order. -/
theorem _root_.Lemma.Specification.ValueIs.range_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {t : EndType} (h : ValueIs p frames key v T) (ht : IsRange T t) :
    ∃ x : evaluation.values.Range, v = .Item (.Range x) ∧
      ItemIs p frames key.inst (endItem x.lower) (endBase t) ∧
      ItemIs p frames key.inst (endItem x.upper) (endBase t) ∧ OrderedRange x := by
  obtain ⟨hl, hb⟩ := ht
  cases h with
  | item _ h =>
    rw [hb] at h
    cases h with
    | range h1 h2 ho => exact ⟨_, rfl, h1, h2, ho⟩
    | _ h => simp [baseKind] at h
  | list h => exact absurd hl h

/-- A value of a type that is of no lists is an item. -/
theorem _root_.Lemma.Specification.ValueIs.item_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    (h : ValueIs p frames key v T) (hl : T.list = none) :
    ∃ i, v = .Item i ∧ ItemIs p frames key.inst i T.base := by
  cases h with
  | item _ h => exact ⟨_, rfl, h⟩
  | list hn => exact absurd hl hn

/-- Two values of the type of the ends of a range are of one ordered kind. -/
theorem _root_.Lemma.Specification.ItemIs.comparable {p : Program} {frames : List Frame} {n m : Nat} {a b : Item}
    {x : EndType} (ha : ItemIs p frames n a (endBase x)) (hb : ItemIs p frames m b (endBase x)) :
    Comparable a b := by
  cases x with
  | Measure t =>
    cases ha with
    | measure _ ha _ =>
      cases hb with
      | measure _ hb _ => exact .measure ha hb
      | _ h => simp [baseKind, endBase] at h
    | _ h => simp [baseKind, endBase] at h
  | Number => exact (ha.kind rfl).comparable (hb.kind rfl) (by simp [Ordered])
  | Ratio => exact (ha.kind rfl).comparable (hb.kind rfl) (by simp [Ordered])
  | Date => exact (ha.kind rfl).comparable (hb.kind rfl) (by simp [Ordered])
  | Time => exact (ha.kind rfl).comparable (hb.kind rfl) (by simp [Ordered])

/-- A range of two valid dates, in order, is of the range type of dates. -/
theorem _root_.Lemma.Specification.ItemIs.ofDates {p : Program} {frames : List Frame} {n : Nat} {i : Item}
    (h : IsDateRange i) : ItemIs p frames n i (.Range .Date) := by
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := h
  refine .range (.date rfl ha) (.date rfl hb) ⟨_, rfl, ?_⟩
  rw [ne_eq, compare_gt_iff_gt]
  exact not_lt.mpr hab

/-- A value of a list type is a list. -/
theorem _root_.Lemma.Specification.ValueIs.list_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    (h : ValueIs p frames key v T) (hl : T.list ≠ none) :
    ∃ es : alloc.vec.Vec Element, v = .List es ∧ es.val.length ≤ lengthOf T ∧
      ∀ e ∈ es.val, ElementIs p frames key e T.base := by
  cases h with
  | item hn => exact absurd hn hl
  | list hn hlen he => exact ⟨_, rfl, hlen, he⟩

/-- A value of the type of the ends of a range, without its owner, is an end of keys. -/
theorem _root_.Lemma.Specification.ItemIs.endIs {p : Program} {frames : List Frame} {n : Nat}
    {e : End} {x : EndType} {kind : KeyKind} (h : ItemIs p frames n (endItem e) (endBase x))
    (hk : keyKind (endBase x) = some kind) : EndIs (unownedEnd e) kind := by
  cases x with
  | Measure m =>
    obtain ⟨v, rfl, -, hq, -⟩ := h.end_measure
    obtain rfl := Option.some.inj hk
    exact .measure hq
  | Number =>
    obtain rfl := Option.some.inj hk
    have := h.kind (k := .Number) rfl
    cases e <;> cases this
    exact .number (by assumption)
  | Ratio =>
    obtain rfl := Option.some.inj hk
    have := h.kind (k := .Ratio) rfl
    cases e <;> cases this
    exact .ratio (by assumption)
  | Date =>
    obtain rfl := Option.some.inj hk
    have := h.kind (k := .Date) rfl
    cases e <;> cases this
    exact .date (by assumption)
  | Time =>
    obtain rfl := Option.some.inj hk
    have := h.kind (k := .Time) rfl
    cases e <;> cases this
    exact .time (by assumption)

/-- Ends have the order of their bases. -/
theorem unowned_order {p : Program} {frames : List Frame} {n : Nat} {a b : End} {x : EndType}
    (ha : ItemIs p frames n (endItem a) (endBase x))
    (hb : ItemIs p frames n (endItem b) (endBase x)) :
    compareVals (endVal (unownedEnd a)) (endVal (unownedEnd b)) =
      compareVals (endVal a) (endVal b) := by
  cases x with
  | Measure m =>
    obtain ⟨v, rfl, -, -, -⟩ := ha.end_measure
    obtain ⟨w, rfl, -, -, -⟩ := hb.end_measure
    rfl
  | Number =>
    have h1 := ha.kind (k := .Number) rfl
    have h2 := hb.kind (k := .Number) rfl
    cases a <;> cases h1
    cases b <;> cases h2
    rfl
  | Ratio =>
    have h1 := ha.kind (k := .Ratio) rfl
    have h2 := hb.kind (k := .Ratio) rfl
    cases a <;> cases h1
    cases b <;> cases h2
    rfl
  | Date =>
    have h1 := ha.kind (k := .Date) rfl
    have h2 := hb.kind (k := .Date) rfl
    cases a <;> cases h1
    cases b <;> cases h2
    rfl
  | Time =>
    have h1 := ha.kind (k := .Time) rfl
    have h2 := hb.kind (k := .Time) rfl
    cases a <;> cases h1
    cases b <;> cases h2
    rfl

/-- The base of a value that matches a part of a key. -/
theorem keyOf_value {p : Program} {frames : List Frame} {key : Key} {w : Value} {T : Ty}
    {kind : KeyKind} (h : ValueIs p frames key w T) (hl : T.list = none)
    (hk : keyKind T.base = some kind) : ∃ i, baseValue w = .Item i ∧ KeyOf i ⟨kind, false⟩ := by
  obtain ⟨i, rfl, hi⟩ := h.item_of hl
  refine ⟨baseItem i, rfl, ?_⟩
  cases hb : T.base with
  | Measure m =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    cases hi with
    | measure _ hq _ => exact .measure hq
    | _ h => simp [baseKind] at h
  | Instance ds => rw [hb] at hk; simp [keyKind] at hk
  | Row d => rw [hb] at hk; simp [keyKind] at hk
  | Range x => rw [hb] at hk; simp [keyKind] at hk
  | Index x => rw [hb] at hk; simp [keyKind] at hk
  | Boolean =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    have := hi.kind (k := .Boolean) rfl
    cases this
    exact .boolean
  | Number =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    have := hi.kind (k := .Number) rfl
    cases this
    exact .number (by assumption)
  | Ratio =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    have := hi.kind (k := .Ratio) rfl
    cases this
    exact .ratio (by assumption)
  | Text =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    have := hi.kind (k := .Text) rfl
    cases this
    exact .text (by assumption)
  | Date =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    have := hi.kind (k := .Date) rfl
    cases this
    exact .date (by assumption)
  | Time =>
    rw [hb] at hi hk
    obtain rfl := Option.some.inj hk
    have := hi.kind (k := .Time) rfl
    cases this
    exact .time (by assumption)

/-- The base of a value that is a part of a key. -/
theorem keyOf_part {p : Program} {frames : List Frame} {key : Key} {w : Value} {T : Ty}
    {part : KeyPart} (h : ValueIs p frames key w T) (hk : KeyPartType T part) :
    ∃ i, baseValue w = .Item i ∧ KeyOf i part := by
  obtain ⟨kind, range⟩ := part
  unfold KeyPartType at hk
  cases range with
  | false => exact keyOf_value h hk.1 hk.2
  | true =>
    obtain ⟨x, hx, hkx⟩ := hk
    obtain ⟨r, rfl, hl, hu, o, ho, hg⟩ := h.range_of hx
    refine ⟨.Range r, rfl, .range (hl.endIs hkx) (hu.endIs hkx) ?_ hg⟩
    rw [unowned_order hl hu, ho]

theorem forall₂_map_base {p : Program} {frames : List Frame} {key : Key} {es : List Usize}
    {vs : List Value} {K : List KeyPart} {P : Ty → KeyPart → Prop}
    (hv : List.Forall₂ (fun e v => ∃ node, p.terms.val[e.val]? = some node ∧
      ValueIs p frames key v node.ty) es vs)
    (hk : List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧ P n.ty part) es K)
    {Q : KeyPart → KeyPart}
    (hP : ∀ {w T part}, ValueIs p frames key w T → P T part →
      ∃ i, baseValue w = .Item i ∧ KeyOf i (Q part)) :
    Keys (vs.map baseValue) (K.map Q) := by
  induction hv generalizing K with
  | nil => cases hk; exact .nil
  | cons h _ ih =>
    cases hk with
    | cons h' hk =>
      obtain ⟨n, hn, hvn⟩ := h
      obtain ⟨n', hn', hp⟩ := h'
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      exact .cons (hP hvn hp) (ih hk)

theorem apply_index {op : Operator} {vs : List Val} {o : Out} (hop : ¬ Unindexed op)
    (h : applyIndex op vs = some o) : Specification.apply op vs = some o := by
  have h1 : approximates op vs = none := by
    unfold approximates
    split <;> first | rfl | simp [Unindexed] at hop
  have h2 : applyDates op vs = none := by
    unfold applyIndex at h
    split at h
    · rfl
    · rfl
    · simp at h
  have h3 : applyPlain op vs = none := by
    unfold applyIndex at h
    split at h
    · rfl
    · rfl
    · simp at h
  rw [Specification.apply, h1, h2, h3]
  exact h

/-- 6.3, 8: a primitive on values of the types of its operands. -/
theorem primitive_outcome (U : Universe) {p : Program} {frames : List Frame} {key : Key}
    {op : Operator} {es : List Usize} {T : Ty} (ht : PrimitiveTyped p op es T)
    (hsz : ∀ e ∈ es, ∃ node, p.terms.val[e.val]? = some node ∧ lengthOf node.ty ≤ 1048576)
    (hindex : ∀ e node x, e ∈ es → p.terms.val[e.val]? = some node → IsIndex node.ty x →
      RangeLast x.key.val)
    (vs : Slice Value)
    (hv : List.Forall₂ (fun e v => ∃ node, p.terms.val[e.val]? = some node ∧
      ValueIs p frames key v node.ty) es vs.val) :
    evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
      out o = Specification.applyBases op (vs.val.map val) ⦄ := by
  have hrows : (∃ ks k, List.Forall₂ (HasBase p) es ks ∧ Row op ks k ∧ kindOfType T = some k) →
      evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
        out o = Specification.applyBases op (vs.val.map val) ⦄ := by
    rintro ⟨ks, k, hks, hr, hk⟩
    refine spec_mono (apply_bases_spec U op vs (bases_of_kinds hks hv) hr) fun o ho => ?_
    exact ⟨ho.1, fun v hov => (ho.2.1 v hov).valueIs hk, ho.2.2⟩
  have hkinds : ∀ ks, List.Forall₂ (HasKind p) es ks → List.Forall₂ (HasBase p) es ks :=
    fun ks h => h.imp fun _ _ hk => .inl hk
  have hpair : ∀ a b, es = [a, b] → ∃ v w n m, vs.val = [v, w] ∧
      p.terms.val[a.val]? = some n ∧ ValueIs p frames key v n.ty ∧
      p.terms.val[b.val]? = some m ∧ ValueIs p frames key w m.ty ∧
      lengthOf n.ty ≤ 1048576 ∧ lengthOf m.ty ≤ 1048576 := by
    rintro a b rfl
    obtain ⟨n', hn', hln⟩ := hsz a (by simp)
    obtain ⟨m', hm', hlm⟩ := hsz b (by simp)
    generalize hvs : vs.val = l at hv
    cases hv with
    | cons h hv =>
      cases hv with
      | cons h' hv =>
        cases hv
        obtain ⟨n, hn, hvn⟩ := h
        obtain ⟨m, hm, hvm⟩ := h'
        rw [hn] at hn'
        rw [hm] at hm'
        cases hn'
        cases hm'
        exact ⟨_, _, _, _, rfl, hn, hvn, hm, hvm, hln, hlm⟩
  have hone : ∀ a, es = [a] → ∃ v n, vs.val = [v] ∧
      p.terms.val[a.val]? = some n ∧ ValueIs p frames key v n.ty := by
    rintro a rfl
    generalize hvs : vs.val = l at hv
    cases hv with
    | cons h hv =>
      cases hv
      obtain ⟨n, hn, hvn⟩ := h
      exact ⟨_, _, rfl, hn, hvn⟩
  have hend : ∀ op, op = .Lower ∨ op = .Upper → EndTyped p es T →
      evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
        out o = Specification.applyBases op (vs.val.map val) ⦄ := by
    rintro op hop ⟨e, hes, hT, n, x, hn, hx, hfit⟩
    obtain ⟨v, n', hvs, hn', hvn⟩ := hone e hes
    rw [hn] at hn'
    cases hn'
    obtain ⟨r, rfl, hl, hu, -⟩ := hvn.range_of hx
    have hplain : ReadsBases op := by rcases hop with rfl | rfl <;> simp [ReadsBases]
    refine apply_bases_of hplain fun s hs => ?_
    have hs' : s.val = [.Item (.Range r)] := by rw [hs, hvs]; rfl
    rw [apply_one_eq (by rcases hop with rfl | rfl <;> simp [Unindexed]) hs']
    have hend' : ∀ e : End, ItemIs p frames key.inst (endItem e) (endBase x) →
        Specification.apply op (s.val.map val) = some (.value (endVal e)) →
        (do let i ← evaluation.orders.end_item e
            ok (Outcome.Value (.Item i))) ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
          out o = Specification.applyBases op (vs.val.map val) ⦄ := by
      intro e he ha
      step with end_item_spec e as ⟨i, hi⟩
      subst hi
      refine ⟨fun ks hks => by simp at hks, fun v hv => ?_, applyBases_of hplain ?_⟩
      · cases hv
        exact .item hT (he.lift hfit (.inr rfl))
      · rw [← hs, ha, ← item_endItem]
        rfl
    rcases hop with rfl | rfl
    · exact hend' r.lower hl (by rw [hs']; simp [Specification.apply, approximates, applyDates, val, item])
    · exact hend' r.upper hu (by rw [hs']; simp [Specification.apply, approximates, applyDates, val, item])
  have hshift : ∀ op kind, op = .ShiftDuration ∨ op = .ShiftCalendar → ShiftTyped p es kind T →
      evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
        out o = Specification.applyBases op (vs.val.map val) ⦄ := by
    rintro op kind hop ⟨hT, a, b, hes, ⟨n, hn, hnk⟩, m, t, hm, hmt, -⟩
    obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, -, -⟩ := hpair a b hes
    rw [hn] at hn'
    rw [hm] at hm'
    cases hn'
    cases hm'
    obtain ⟨i, rfl, hi⟩ := hvn.kind hnk
    obtain ⟨d, rfl, hd⟩ := hi.date_of
    obtain ⟨x, rfl, -, hx, -⟩ := hvm.measure_of hmt
    refine spec_mono (shift_outcome_spec U hop vs hvs rfl hd hx) fun o ho => ?_
    exact ⟨ho.1, fun v hov => ValueOfKind.valueIs (ho.2.1 v hov) hT, ho.2.2⟩
  have hcalendar : ∀ op, op = .CalendarYear ∨ op = .CalendarMonth ∨ op = .CalendarWeek →
      CalendarTyped p es T →
      evaluation.measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
        out o = Specification.applyBases op (vs.val.map val) ⦄ := by
    rintro op hop ⟨e, hes, ⟨n, hn, hnk⟩, hT, hTb⟩
    obtain ⟨v, n', hvs, hn', hvn⟩ := hone e hes
    rw [hn] at hn'
    cases hn'
    obtain ⟨i, rfl, hi⟩ := hvn.kind hnk
    obtain ⟨d, rfl, hd⟩ := hi.date_of
    refine spec_mono (calendar_outcome_spec hop vs hvs hd) fun o ho => ?_
    refine ⟨ho.1 U, fun v hov => ?_, ho.2.2⟩
    obtain ⟨i, rfl, hi⟩ := ho.2.1 v hov
    exact .item hT (by rw [hTb]; exact .ofDates hi)
  have hmember : ∀ v x, vs.val = [.Item v, .Item (.Range x)] → Comparable (endItem x.lower) v →
      Comparable (endItem x.upper) v → kindOfType T = some .Boolean →
      evaluation.measures.apply_bases .Member vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
        out o = Specification.applyBases .Member (vs.val.map val) ⦄ := by
    intro v x hvs hl hu hT
    rw [apply_values_eq (.inr rfl), apply_two_eq (by simp [Unindexed]) hvs, applyValues_eq (.inr rfl), hvs]
    refine spec_mono (member_spec hl hu) ?_
    rintro o ⟨o', ho', ho⟩
    refine ⟨ho.notMissing U, fun v hv => ValueOfKind.valueIs (ho.typed v hv) hT, ?_⟩
    rw [List.map_cons, List.map_singleton, val, val, ho', ho.out]
    rfl
  cases op with
  | Range =>
    obtain ⟨a, b, x, hes, hT, ⟨n, hn, hna⟩, m, hm, hmb⟩ := ht
    obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, -, -⟩ := hpair a b hes
    rw [hn] at hn'
    rw [hm] at hm'
    cases hn'
    cases hm'
    obtain ⟨i, rfl, hi⟩ := (hvn.subtype hna).item_of rfl
    obtain ⟨j, rfl, hj⟩ := (hvm.subtype hmb).item_of rfl
    rw [apply_values_eq (.inl rfl), apply_two_eq (by simp [Unindexed]) hvs, applyValues_eq (.inl rfl), hvs]
    refine spec_mono (range_of_spec (hi.comparable hj)) ?_
    rintro o ⟨o', ho', ho⟩
    refine ⟨ho.notMissing U, fun v hv => ?_, ?_⟩
    · obtain ⟨r, rfl, y, rfl, hord, hends⟩ := ho.typed v hv
      refine .item hT.1 ?_
      rw [hT.2]
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .range (by rw [h1]; exact hi) (by rw [h2]; exact hj) hord
      · exact .range (by rw [h1]; exact hj) (by rw [h2]; exact hi) hord
    · rw [List.map_cons, List.map_singleton, val, val, ho', ho.out]
      rfl
  | Lower => exact hend _ (.inl rfl) ht
  | Upper => exact hend _ (.inr rfl) ht
  | ShiftDuration => exact hshift _ _ (.inl rfl) ht
  | ShiftCalendar => exact hshift _ _ (.inr rfl) ht
  | CalendarYear => exact hcalendar _ (.inl rfl) ht
  | CalendarMonth => exact hcalendar _ (.inr (.inl rfl)) ht
  | CalendarWeek => exact hcalendar _ (.inr (.inr rfl)) ht
  | Member =>
    obtain ⟨hT, a, b, hes, ⟨k, x, ⟨n, hn, hnk⟩, hk, m, y, hm, hmy, rfl, hxk⟩ |
      ⟨n, t, hn, hnt, m, y, hm, hmy, t', rfl, -⟩⟩ := ht
    · obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, -, -⟩ := hpair a b hes
      rw [hn] at hn'
      rw [hm] at hm'
      cases hn'
      cases hm'
      obtain ⟨i, rfl, hi⟩ := hvn.kind hnk
      obtain ⟨r, rfl, hl, hu, -⟩ := hvm.range_of hmy
      exact hmember i r hvs ((hl.kind hxk).comparable hi hk) ((hu.kind hxk).comparable hi hk) hT
    · obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, -, -⟩ := hpair a b hes
      rw [hn] at hn'
      rw [hm] at hm'
      cases hn'
      cases hm'
      obtain ⟨q, rfl, -, hq, -⟩ := hvn.measure_of hnt
      obtain ⟨⟨lower, upper⟩, rfl, hl, hu, -⟩ := hvm.range_of hmy
      obtain ⟨l, rfl, -, hlx, -⟩ := ItemIs.end_measure hl
      obtain ⟨u, rfl, -, hux, -⟩ := ItemIs.end_measure hu
      exact hmember _ _ hvs (.measure hlx hq) (.measure hux hq) hT
  | Append =>
    have hplain : ReadsBases .Append := by simp [ReadsBases]
    obtain ⟨a, b, n, m, hes, hn, hm, hT, hnl, hml, hnb, hmb, hlen⟩ := ht
    obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, hln, hlm⟩ := hpair a b hes
    rw [hn] at hn'
    rw [hm] at hm'
    cases hn'
    cases hm'
    obtain ⟨x, rfl, hxl, hxe⟩ := hvn.list_of hnl
    obtain ⟨y, rfl, hyl, hye⟩ := hvm.list_of hml
    have hmax : x.val.length + y.val.length ≤ Usize.max := by scalar_tac
    refine apply_bases_of hplain fun s hs => ?_
    have hs' : s.val = [.List x, .List y] := by rw [hs, hvs]; rfl
    refine spec_mono (append_outcome_spec s hs' hmax) ?_
    rintro o ⟨r, rfl, hr, ho⟩
    refine ⟨fun ks hks => by simp at hks, fun v hv => ?_, applyBases_of hplain (by rw [← hs, ho])⟩
    cases hv
    refine .list hT (by rw [hr, List.length_append]; omega) fun e he => ?_
    rw [hr, List.mem_append] at he
    rcases he with he | he
    · exact (hxe e he).lift (fun _ hx => hx) hnb (.inr rfl)
    · exact (hye e he).lift (fun _ hx => hx) hmb (.inr rfl)
  | Top =>
    have hplain : ReadsBases .Top := by simp [ReadsBases]
    obtain ⟨a, b, hes, hT, ⟨n, hn, hsub⟩, m, hm, hmk⟩ := ht
    obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, hln, -⟩ := hpair a b hes
    rw [hn] at hn'
    rw [hm] at hm'
    cases hn'
    cases hm'
    obtain ⟨x, rfl, hxl, hxe⟩ :=
      hvn.list_of fun h => hT ((listFits_none hsub.1).mp h)
    obtain ⟨i, rfl, hi⟩ := hvm.kind hmk
    cases hi with
    | @number r hq =>
      refine apply_bases_of hplain fun s hs => ?_
      have hs' : s.val = [.List x, .Item (.Number r)] := by rw [hs, hvs]; rfl
      refine spec_mono (top_outcome_spec s hs' hq (by omega)) fun o ho => ?_
      refine ⟨ho.2.1 U, fun v hv => ?_, applyBases_of hplain (by rw [← hs, ho.2.2])⟩
      obtain ⟨r', rfl, hr⟩ := ho.1 v hv
      refine .list hT ?_ fun e he => ?_
      · exact hr.length_le.trans (hxl.trans (lengthOf_subtype hsub))
      · exact (hxe e (hr.subset he)).lift (fun _ hx => hx) hsub.2 (.inr rfl)
  | Entry =>
    have hplain : ReadsBases .Entry := by simp [ReadsBases]
    obtain ⟨x, e, es', node, hT, h1, rfl, hn, hl, hf, hk⟩ := ht
    generalize hvs : vs.val = l at hv
    cases hv with
    | @cons _ v _ ws hve hv =>
      obtain ⟨n, hn', hvn⟩ := hve
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      obtain ⟨i, rfl, hi⟩ := hvn.item_of hl
      have hi := hi.lift hf (.inr rfl)
      cases hi with
      | @instance' row ds frame d hframe hsc hd =>
        refine apply_bases_of hplain fun s hs => ?_
        have hs' : s.val = .Item (.Instance row) :: ws.map baseValue := by
          rw [hs, hvs]
          rfl
        have hkeys : Keys (ws.map baseValue) x.key.val := by
          have := forall₂_map_base (Q := id) hv hk fun h h' => keyOf_part h h'
          simpa using this
        refine spec_mono (entry_spec s hs' h1 ⟨frame, d, hframe, hsc, hd⟩ hkeys) ?_
        rintro o ⟨happ, ho⟩
        refine ⟨?_, fun v hv => ?_, applyBases_of hplain ?_⟩
        · rcases ho with rfl | ⟨y, rfl, -⟩ <;> exact fun ks hks => by simp at hks
        · rcases ho with rfl | ⟨y, rfl, hy⟩
          · simp at hv
          · cases hv
            exact .item hT.1 (by rw [hT.2]; exact .index hy)
        · rw [← hvs, ← hs]
          exact apply_index (by simp [Unindexed]) happ
      | _ h => simp [baseKind] at h
  | Lookup =>
    have hplain : ReadsBases .Lookup := by simp [ReadsBases]
    obtain ⟨x, e, es', node, rfl, hn, hx, hTl, hTb, hk⟩ := ht
    generalize hvs : vs.val = l at hv
    cases hv with
    | @cons _ v _ ws hve hv =>
      obtain ⟨n, hn', hvn⟩ := hve
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      obtain ⟨i, rfl, hi⟩ := hvn.item_of hx.1
      rw [hx.2] at hi
      cases hi with
      | @index y _ hy =>
        refine apply_bases_of hplain fun s hs => ?_
        have hs' : s.val = .Item (.Index y) :: ws.map baseValue := by
          rw [hs, hvs]
          rfl
        have hkeys : Keys (ws.map baseValue) (scalars x.key.val) :=
          forall₂_map_base (Q := fun part => ⟨part.kind, false⟩) hv hk
            fun h h' => keyOf_value h h'.1 h'.2
        have hlast : RangeLast x.key.val := hindex e node x (by simp) hn hx
        refine spec_mono (lookup_spec s hs' hy hlast hkeys) ?_
        rintro o ⟨happ, ho⟩
        refine ⟨?_, fun v hv => ?_, applyBases_of hplain ?_⟩
        · rcases ho with rfl | rfl | ⟨f, -, rfl⟩ <;> exact fun ks hks => by simp at hks
        · rcases ho with rfl | rfl | ⟨f, hf, rfl⟩
          · simp at hv
          · simp at hv
          · cases hv
            obtain ⟨frame, d, hframe, hsc, hd⟩ := hy.rows f hf
            exact .item hTl ((ItemIs.instance' hframe hsc hd).lift hTb (.inr rfl))
        · rw [← hvs, ← hs]
          exact apply_index (by simp [Unindexed]) happ
      | _ h => simp [baseKind] at h
  | _ =>
    rcases ht with ⟨ks, k, hks, hr, hk⟩ | ht
    · exact hrows ⟨ks, k, hkinds ks hks, hr, hk⟩
    · exact hrows (MeasuresTyped.row ht)

end Lemma.Proofs
