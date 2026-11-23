import LemmaVerified.Table
import LemmaVerified.Lists
import LemmaVerified.Checking

/-! The primitives (`core/src/primitives.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs primitives Rules

/-- An item of a kind. Its numbers are within the limit. -/
inductive KindIs : Item → Rules.Kind → Prop
  | boolean {b} : KindIs (.Boolean b) .Boolean
  | number {r} : Exact r → KindIs (.Number r) .Number
  | ratio {r} : Exact r → KindIs (.Ratio r) .Ratio

/-- A value that is an item of a kind. -/
def ValueOfKind (v : Value) (k : Rules.Kind) : Prop := ∃ i, v = .Item i ∧ KindIs i k

/-- An outcome of a kind: a value of the kind, or any veto. -/
def OfKind (o : Outcome) (k : Rules.Kind) : Prop := ∀ v, o = .Value v → ValueOfKind v k

@[simp] theorem amount_number : Rules.amount .Number = Val.number := rfl

@[simp] theorem amount_ratio : Rules.amount .Ratio = Val.ratio := rfl

/-- What a primitive gives: an outcome of the type that the rules give. -/
structure Gives (T : Rules.Kind) (o' : Out) (o : Outcome) : Prop where
  notMissing : ∀ U, WfOutcome U o
  typed : OfKind o T
  out : out o = o'

theorem gives_value {k : Amount} {q : rationals.Rational} (hq : Operand q) :
    primitives.value k q
      ⦃ o => Gives (amountKind k) (.value (Rules.amount k (Rational.value q))) o ⦄ := by
  unfold primitives.value primitives.amount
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
    primitives.boolean b ⦃ o => Gives .Boolean (.value (.boolean b)) o ⦄ := by
  unfold primitives.boolean
  simp only [spec_ok]
  refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val, item]⟩
  injection hv with hv
  exact ⟨_, hv.symm, .boolean⟩

theorem gives_veto (T : Rules.Kind) (m : Message) :
    primitives.veto m ⦃ o => Gives T (.veto (.computation m)) o ⦄ := by
  unfold primitives.veto
  simp only [spec_ok]
  exact ⟨fun U ks h => by simp at h, fun v hv => by simp at hv, by simp [out, why]⟩

theorem gives_exact {k : Amount} {q : ℚ} {e : rationals.Exact} (he : Exactly q e) :
    primitives.exact k e ⦃ o => Gives (amountKind k) (Rules.exact (Rules.amount k) q) o ⦄ := by
  classical
  unfold primitives.exact
  cases e with
  | Value r =>
    obtain ⟨hr, hv⟩ := he.operand
    have hf : Fits q := fits_iff.mpr (hv ▸ hr.fits)
    simp only [Rules.exact, ite_eq_left hf]
    rw [← hv]
    exact gives_value hr
  | TooLarge =>
    have hf : ¬ Fits q := fun h => he (fits_iff.mp h)
    simp only [Rules.exact, ite_eq_right hf]
    exact gives_veto _ _

theorem divide_outcome {k : Amount} {a b : rationals.Rational} (ha : Operand a) (hb : Operand b) :
    primitives.divide k a b ⦃ o => Gives (amountKind k) (divided (Rules.amount k)
      (Rational.value a / Rational.value b) (Rational.value b)) o ⦄ := by
  classical
  unfold primitives.divide
  step with is_zero_rational_spec hb.wf as ⟨z, hz⟩
  split_ifs with h
  · rw [divided, ite_eq_left (hz.mp h)]
    exact gives_veto _ _
  · have hne : Rational.value b ≠ 0 := fun hx => h (hz.mpr hx)
    rw [divided, ite_eq_right hne]
    step with divide_spec ha hb hne as ⟨e, he⟩
    exact gives_exact he

theorem modulo_outcome {k : Amount} {a b : rationals.Rational} (ha : Operand a) (hb : Operand b) :
    primitives.modulo k a b ⦃ o => Gives (amountKind k) (divided (Rules.amount k)
      (Rational.value a - Rational.value b * ⌊Rational.value a / Rational.value b⌋)
      (Rational.value b)) o ⦄ := by
  classical
  unfold primitives.modulo
  step with is_zero_rational_spec hb.wf as ⟨z, hz⟩
  split_ifs with h
  · rw [divided, ite_eq_left (hz.mp h)]
    exact gives_veto _ _
  · have hne : Rational.value b ≠ 0 := fun hx => h (hz.mpr hx)
    rw [divided, ite_eq_right hne]
    step with modulo_spec ha hb hne as ⟨e, he⟩
    exact gives_exact he

theorem is_positive_spec {a : rationals.Rational} (ha : Operand a) :
    primitives.is_positive a ⦃ b => b = true ↔ 0 < Rational.value a ⦄ := by
  unfold primitives.is_positive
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

theorem round_outcome {k : Amount} {a b : rationals.Rational} (ha : Operand a) (hb : Operand b) :
    primitives.round k a b ⦃ o => Gives (amountKind k) (stepped (Rules.amount k) nearest
      (Rational.value a) (Rational.value b)) o ⦄ := by
  classical
  unfold primitives.round
  step with is_positive_spec hb as ⟨z, hz⟩
  split_ifs with h
  · have h0 := hz.mp h
    rw [stepped, ite_eq_left h0]
    step with round_spec ha hb h0 as ⟨e, he⟩
    exact gives_exact he
  · rw [stepped, ite_eq_right (fun hx => h (hz.mpr hx))]
    exact gives_veto _ _

theorem floor_outcome {k : Amount} {a b : rationals.Rational} (ha : Operand a) (hb : Operand b) :
    primitives.floor k a b ⦃ o => Gives (amountKind k) (stepped (Rules.amount k) Int.floor
      (Rational.value a) (Rational.value b)) o ⦄ := by
  classical
  unfold primitives.floor
  step with is_positive_spec hb as ⟨z, hz⟩
  split_ifs with h
  · have h0 := hz.mp h
    rw [stepped, ite_eq_left h0]
    step with floor_spec ha hb h0 as ⟨e, he⟩
    exact gives_exact he
  · rw [stepped, ite_eq_right (fun hx => h (hz.mpr hx))]
    exact gives_veto _ _

theorem ceiling_outcome {k : Amount} {a b : rationals.Rational} (ha : Operand a) (hb : Operand b) :
    primitives.ceiling k a b ⦃ o => Gives (amountKind k) (stepped (Rules.amount k) Int.ceil
      (Rational.value a) (Rational.value b)) o ⦄ := by
  classical
  unfold primitives.ceiling
  step with is_positive_spec hb as ⟨z, hz⟩
  split_ifs with h
  · have h0 := hz.mp h
    rw [stepped, ite_eq_left h0]
    step with ceiling_spec ha hb h0 as ⟨e, he⟩
    exact gives_exact he
  · rw [stepped, ite_eq_right (fun hx => h (hz.mpr hx))]
    exact gives_veto _ _

/-- The operators of an order. -/
def ofOrder (op : Operator) (a b : ℚ) : Option Bool :=
  match op with
  | .Less => some (decide (a < b))
  | .AtMost => some (decide (a ≤ b))
  | .Greater => some (decide (b < a))
  | .AtLeast => some (decide (b ≤ a))
  | .Is => some (decide (a = b))
  | _ => none

theorem holds_spec {op : Operator} {a b : ℚ} {o : naturals.Order} (ho : OrderOf a b o) {r : Bool}
    (hr : ofOrder op a b = some r) : primitives.holds op o ⦃ x => x = r ⦄ := by
  unfold primitives.holds primitives.is_less primitives.is_greater
  cases o with
  | Less =>
    have h : a < b := ho
    cases op <;> simp [ofOrder, h, h.le, h.not_gt, h.not_ge, h.ne] at hr ⊢ <;> exact hr
  | Equal =>
    have h : a = b := ho
    subst h
    cases op <;> simp [ofOrder] at hr ⊢ <;> exact hr
  | Greater =>
    have h : b < a := ho
    cases op <;> simp [ofOrder, h, h.le, h.not_gt, h.not_ge, h.ne'] at hr ⊢ <;> exact hr

/-- A primitive gives what the rules give for these values. -/
def Applies (op : Operator) (vs : List Val) (T : Rules.Kind) (o : Outcome) : Prop :=
  ∃ o', Rules.apply op vs = some o' ∧ Gives T o' o

theorem applies {op : Operator} {vs : List Val} {T : Rules.Kind} {o' : Out} {x : Result Outcome}
    (hx : x ⦃ o => Gives T o' o ⦄) (ha : Rules.apply op vs = some o') :
    x ⦃ o => Applies op vs T o ⦄ := spec_mono hx fun _ ho => ⟨o', ha, ho⟩

theorem ordered_outcome {op : Operator} {a b : rationals.Rational} (ha : Operand a)
    (hb : Operand b) {r : Bool}
    (hr : ofOrder op (Rational.value a) (Rational.value b) = some r) :
    primitives.ordered op a b ⦃ o => Gives .Boolean (.value (.boolean r)) o ⦄ := by
  unfold primitives.ordered
  step with compare_spec ha hb as ⟨o, ho⟩
  step with holds_spec ho hr as ⟨x, hx⟩
  rw [hx]
  exact gives_boolean r

theorem exact_outcome {k : Amount} {q : ℚ} {x : Result rationals.Exact}
    (hx : x ⦃ e => Exactly q e ⦄) :
    (do let e ← x
        primitives.exact k e) ⦃ o => Gives (amountKind k) (Rules.exact (Rules.amount k) q) o ⦄ := by
  step with hx as ⟨e, he⟩
  exact gives_exact he

theorem arithmetic_spec {op : Operator} {k : Amount} {a b : rationals.Rational} {T : Rules.Kind}
    (ha : Operand a) (hb : Operand b) (hr : Row op [amountKind k, amountKind k] T) :
    primitives.arithmetic op k a b ⦃ o =>
      Applies op [Rules.amount k (Rational.value a), Rules.amount k (Rational.value b)] T o ⦄ := by
  unfold primitives.arithmetic
  have hrow := row_rowOf hr
  cases op with
  | Add =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (exact_outcome (add_spec ha hb))
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Subtract =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (exact_outcome (subtract_spec ha hb))
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Multiply =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (exact_outcome (multiply_spec ha hb))
      (by cases k <;> simp [Rules.apply])
  | Divide =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (divide_outcome ha hb)
      (by cases k <;> simp [Rules.apply])
  | Modulo =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (modulo_outcome ha hb)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Round =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (round_outcome ha hb)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Floor =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (floor_outcome ha hb)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Ceiling =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (ceiling_outcome ha hb)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Less =>
    have : T = .Boolean := by cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | AtMost =>
    have : T = .Boolean := by cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Greater =>
    have : T = .Boolean := by cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | AtLeast =>
    have : T = .Boolean := by cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | Is =>
    have : T = .Boolean := by cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, Rules.arithmetic])
  | _ => cases k <;> simp [rowOf, amountKind] at hrow

theorem mixed_spec {op : Operator} {a b : rationals.Rational} {T : Rules.Kind} {k l : Amount}
    (hkl : k ≠ l)
    (ha : Operand a) (hb : Operand b) (hr : Row op [amountKind k, amountKind l] T) :
    primitives.mixed op k a b ⦃ o =>
      Applies op [Rules.amount k (Rational.value a), Rules.amount l (Rational.value b)] T o ⦄ := by
  unfold primitives.mixed
  have hrow := row_rowOf hr
  cases op with
  | Multiply =>
    have : T = amountKind .Number := by
      cases k <;> cases l <;> simp [rowOf, amountKind] at hrow hkl <;> simp [← hrow, amountKind]
    subst this
    exact applies (exact_outcome (multiply_spec ha hb))
      (by cases k <;> cases l <;> simp [Rules.apply] at hkl ⊢)
  | Divide =>
    have : T = amountKind k := by
      cases k <;> cases l <;> simp [rowOf, amountKind] at hrow hkl <;> simp [← hrow, amountKind]
    subst this
    exact applies (divide_outcome ha hb)
      (by cases k <;> cases l <;> simp [Rules.apply] at hkl ⊢)
  | _ => cases k <;> cases l <;> simp [rowOf, amountKind] at hrow hkl

theorem value_outcome {k : Amount} {q : ℚ} {x : Result rationals.Rational}
    (hx : x ⦃ r => Operand r ∧ Rational.value r = q ⦄) :
    (do let r ← x
        primitives.value k r) ⦃ o => Gives (amountKind k) (.value (Rules.amount k q)) o ⦄ := by
  step with hx as ⟨r, hr, hv⟩
  rw [← hv]
  exact gives_value hr

theorem single_spec {op : Operator} {a : rationals.Rational} {T : Rules.Kind} {k : Amount}
    (ha : Operand a) (hr : Row op [amountKind k] T) :
    primitives.single op k a ⦃ o => Applies op [Rules.amount k (Rational.value a)] T o ⦄ := by
  unfold primitives.single
  have hrow := row_rowOf hr
  cases op with
  | Absolute =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    exact applies (value_outcome (absolute_operand ha))
      (by cases k <;> simp [Rules.apply, Rules.single])
  | Round =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    simp only
    step with one_rational_spec as ⟨q, hq, hv⟩
    exact applies (round_outcome ha hq)
      (by rw [hv]; cases k <;> simp [Rules.apply, Rules.single])
  | Floor =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    simp only
    step with one_rational_spec as ⟨q, hq, hv⟩
    exact applies (floor_outcome ha hq)
      (by rw [hv]; cases k <;> simp [Rules.apply, Rules.single])
  | Ceiling =>
    have : T = amountKind k := by
      cases k <;> simp [rowOf, amountKind] at hrow <;> simp [← hrow, amountKind]
    subst this
    simp only
    step with one_rational_spec as ⟨q, hq, hv⟩
    exact applies (ceiling_outcome ha hq)
      (by rw [hv]; cases k <;> simp [Rules.apply, Rules.single])
  | ToNumber =>
    have hk : k = .Ratio ∧ T = amountKind .Number := by
      cases k <;> simp [rowOf, amountKind] at hrow; simp [← hrow, amountKind]
    obtain ⟨rfl, rfl⟩ := hk
    refine applies (value_outcome (q := Rational.value a) ?_) (by simp [Rules.apply])
    rw [rational_clone_eq]
    simpa using ha
  | ToRatio =>
    have hk : k = .Number ∧ T = amountKind .Ratio := by
      cases k <;> simp [rowOf, amountKind] at hrow; simp [← hrow, amountKind]
    obtain ⟨rfl, rfl⟩ := hk
    refine applies (value_outcome (q := Rational.value a) ?_) (by simp [Rules.apply])
    rw [rational_clone_eq]
    simpa using ha
  | _ => cases k <;> simp [rowOf, amountKind] at hrow

/-- An item is a boolean, or a number of a kind. -/
theorem item_cases {v : Item} {T : Rules.Kind} (h : KindIs v T) :
    (∃ b, v = .Boolean b ∧ T = .Boolean) ∨
    (∃ q, v = .Number q ∧ T = amountKind .Number ∧ Operand q ∧
      item v = Rules.amount .Number (Rational.value q)) ∨
    (∃ q, v = .Ratio q ∧ T = amountKind .Ratio ∧ Operand q ∧
      item v = Rules.amount .Ratio (Rational.value q)) := by
  cases h with
  | boolean => exact .inl ⟨_, rfl, rfl⟩
  | number hr =>
    exact .inr (.inl ⟨_, rfl, rfl, (exact_iff _).mp hr, by simp [item, rational_eq]⟩)
  | ratio hr =>
    exact .inr (.inr ⟨_, rfl, rfl, (exact_iff _).mp hr, by simp [item, rational_eq]⟩)

theorem unary_spec {op : Operator} {v : Item} {t T : Rules.Kind} (hv : KindIs v t)
    (hr : Row op [t] T) : primitives.unary op v ⦃ o => Applies op [item v] T o ⦄ := by
  unfold primitives.unary
  rcases item_cases hv with ⟨b, rfl, rfl⟩ | ⟨q, rfl, rfl, hq, hqv⟩ | ⟨q, rfl, rfl, hq, hqv⟩
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf] at hrow
    subst hrow
    exact applies (gives_boolean _) (by simp [Rules.apply, item])
  · rw [hqv]; exact single_spec hq hr
  · rw [hqv]; exact single_spec hq hr

theorem binary_spec {op : Operator} {v w : Item} {t u T : Rules.Kind} (hv : KindIs v t)
    (hw : KindIs w u) (hr : Row op [t, u] T) :
    primitives.binary op v w ⦃ o => Applies op [item v, item w] T o ⦄ := by
  unfold primitives.binary
  rcases item_cases hv with ⟨b, rfl, rfl⟩ | ⟨q, rfl, rfl, hq, hqv⟩ | ⟨q, rfl, rfl, hq, hqv⟩ <;>
    rcases item_cases hw with ⟨c, rfl, rfl⟩ | ⟨r, rfl, rfl, hr', hrv⟩ | ⟨r, rfl, rfl, hr', hrv⟩
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf] at hrow
    subst hrow
    simp only [primitives.boolean_first, primitives.booleans]
    exact applies (gives_boolean _) (by cases b <;> cases c <;> simp [Rules.apply, item])
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, amountKind] at hrow
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, amountKind] at hrow
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, amountKind] at hrow
  · rw [hqv, hrv]; exact arithmetic_spec hq hr' hr
  · rw [hqv, hrv]; exact mixed_spec (by simp) hq hr' hr
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, amountKind] at hrow
  · rw [hqv, hrv]; exact mixed_spec (by simp) hq hr' hr
  · rw [hqv, hrv]; exact arithmetic_spec hq hr' hr

/-- `apply` on one value. -/
theorem apply_one_eq {op : Operator} {vs : Slice Value} {v : Value} (h : vs.val = [v]) :
    primitives.apply op vs = primitives.apply_one op v := by
  have hlen : vs.val.length = 1 := by rw [h]; rfl
  have h1 : vs.len = 1#usize := by scalar_tac
  have h0 : Slice.index_usize vs 0#usize ⦃ x => x = v ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  obtain ⟨x, hx, rfl⟩ := spec_imp_exists h0
  simp only [primitives.apply, h1, ite_true, hx, Std.bind_ok]

/-- `apply` on two values. -/
theorem apply_two_eq {op : Operator} {vs : Slice Value} {v w : Value} (h : vs.val = [v, w]) :
    primitives.apply op vs = primitives.apply_two op v w := by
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
  simp only [primitives.apply, h1, ite_false, hx, hy, Std.bind_ok]

/-! ## Rows of the operator table -/

/-- 8: `apply` on values of the kinds the operator takes. -/
theorem apply_spec (U : Universe) (op : Operator) (vs : Slice Value) {ts : List Rules.Kind}
    {T : Rules.Kind} (hv : List.Forall₂ ValueOfKind vs.val ts) (hr : Row op ts T) :
    primitives.apply op vs ⦃ o => WfOutcome U o ∧ OfKind o T ∧
      Rules.apply op (vs.val.map val) = some (out o) ⦄ := by
  have fin : ∀ o, Applies op (vs.val.map val) T o → WfOutcome U o ∧ OfKind o T ∧
      Rules.apply op (vs.val.map val) = some (out o) := by
    rintro o ⟨o', h1, h2⟩
    exact ⟨h2.notMissing U, h2.typed, by rw [h1, h2.out]⟩
  have hlen : ts.length = 1 ∨ ts.length = 2 := by cases hr <;> simp
  have hl := hv.length_eq
  rcases hlen with h | h
  · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp h
    obtain ⟨v, hvs⟩ := List.length_eq_one_iff.mp (hl.trans h)
    rw [apply_one_eq hvs]
    rw [hvs] at hv fin
    cases hv with
    | cons hv _ =>
      obtain ⟨i, rfl, hi⟩ := hv
      rw [hvs]
      exact spec_mono (unary_spec hi hr) fin
  · obtain ⟨t, u, rfl⟩ := List.length_eq_two.mp h
    obtain ⟨v, w, hvs⟩ := List.length_eq_two.mp (hl.trans h)
    rw [apply_two_eq hvs]
    rw [hvs] at hv fin
    cases hv with
    | cons hv hv' =>
      cases hv' with
      | cons hw _ =>
        obtain ⟨i, rfl, hi⟩ := hv
        obtain ⟨j, rfl, hj⟩ := hw
        rw [hvs]
        exact spec_mono (binary_spec hi hj hr) fin

/-! ## Lists (7.10) -/

/-- `++` gives the elements of both lists. -/
theorem append_outcome_spec (vs : Slice Value) {a b : alloc.vec.Vec Element}
    (hvs : vs.val = [.List a, .List b]) (hl : a.val.length + b.val.length ≤ Usize.max) :
    primitives.apply .Append vs ⦃ o => ∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
      r.val = a.val ++ b.val ∧ Rules.apply .Append (vs.val.map val) = some (out o) ⦄ := by
  rw [apply_two_eq hvs, hvs]
  simp only [primitives.apply_two, primitives.list_first]
  have hs := append_spec (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) (by simpa using hl)
  step with hs as ⟨r, hr⟩
  rw [deref_val, deref_val] at hr
  exact ⟨r, rfl, hr, by simp [Rules.apply, val, out, hr]⟩

/-- `top` gives the first elements of a list, or a veto. -/
theorem top_outcome_spec (vs : Slice Value) {a : alloc.vec.Vec Element} {q : rationals.Rational}
    (hvs : vs.val = [.List a, .Item (.Number q)]) (hq : Exact q)
    (hl : a.val.length ≤ 1048576) :
    primitives.apply .Top vs ⦃ o =>
      (∀ v, o = .Value v → ∃ r : alloc.vec.Vec Element, v = .List r ∧ r.val <+: a.val) ∧
      (∀ U, WfOutcome U o) ∧ Rules.apply .Top (vs.val.map val) = some (out o) ⦄ := by
  rw [apply_two_eq hvs, hvs]
  simp only [primitives.apply_two, primitives.list_first, primitives.top_item]
  have hs := top_spec (alloc.vec.Vec.deref a) q hq (by simpa using hl)
  refine spec_mono hs fun o ho => ?_
  rw [deref_val] at ho
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨h3, fun U ks hks => ?_, ?_⟩
  · rcases h2 with ⟨r, rfl, -⟩ | rfl <;> simp at hks
  · simp [Rules.apply, val, item, h1]

/-! ## Bases (7.11) -/

/-- The base of an item. -/
def baseItem : Item → Item
  | .Measure m => .Number m.magnitude
  | i => i

/-- The base of a value (3.1). -/
def baseValue : Value → Value
  | .Item i => .Item (baseItem i)
  | v => v

theorem val_baseValue (v : Value) : val (baseValue v) = Rules.base (val v) := by
  cases v with
  | Item i => cases i <;> rfl
  | List es => rfl

theorem baseValue_map (vs : List Value) :
    (vs.map baseValue).map val = (vs.map val).map Rules.base := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun v _ => val_baseValue v

theorem base_value_spec (v : Value) : measures.base v ⦃ r => r = baseValue v ⦄ := by
  unfold measures.base
  cases v with
  | Item i =>
    cases i <;>
      simp [measures.base_item, item_clone, rational_clone_eq, baseValue, baseItem]
  | List es => simp [value_clone, baseValue]

/-- The bases of values. -/
theorem bases_spec (vs : Slice Value) :
    measures.bases vs ⦃ r => r.val = vs.val.map baseValue ⦄ := by
  have hmax : vs.val.length ≤ Usize.max := vs.property
  have hloop := build_loop_spec (Slice.len vs) (fun a i => measures.add_base a vs i)
    (fun i a => a.val = (vs.val.take i).map baseValue) (alloc.vec.Vec.new Value) (by simp) (by
      intro a i hi ha
      have hi' : i.val < vs.val.length := by simpa using hi
      have hl : a.val.length < Usize.max := by
        rw [ha]
        simp only [List.length_map, List.length_take]
        omega
      unfold measures.add_base measures.with_value
      step as ⟨v, hv⟩
      have hg : vs.val[i.val]? = some v := by rw [List.getElem?_eq_getElem hi', hv]
      step with base_value_spec v as ⟨w, hw⟩
      step as ⟨r, hr⟩
      rw [hr, ha, take_next hg, hw]
      simp) (fun a i => measures.bases_loop.body vs a i) (fun _ _ => rfl)
  unfold measures.bases measures.bases_loop
  refine spec_mono hloop fun r hr => ?_
  rw [hr]
  simp

/-- `apply_bases` is `apply` on the bases. -/
theorem apply_bases_of {op : Operator} {vs : Slice Value} {P : Outcome → Prop}
    (h : ∀ s : Slice Value, s.val = vs.val.map baseValue → primitives.apply op s ⦃ o => P o ⦄) :
    measures.apply_bases op vs ⦃ o => P o ⦄ := by
  unfold measures.apply_bases
  step with bases_spec vs as ⟨r, hr⟩
  exact h _ (by rw [deref_val, hr])

theorem applyBases_of {op : Operator} {vs : List Value} {o : Outcome}
    (h : Rules.apply op ((vs.map baseValue).map val) = some (out o)) :
    out o = Rules.applyBases op (vs.map val) := by
  rw [Rules.applyBases, ← baseValue_map, h]
  rfl

/-- 7.11: a primitive on values whose bases are of the kinds the operator takes. -/
theorem apply_bases_spec (U : Universe) (op : Operator) (vs : Slice Value) {ts : List Rules.Kind}
    {T : Rules.Kind} (hv : List.Forall₂ ValueOfKind (vs.val.map baseValue) ts) (hr : Row op ts T) :
    measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OfKind o T ∧
      out o = Rules.applyBases op (vs.val.map val) ⦄ := by
  refine apply_bases_of fun s hs => ?_
  refine spec_mono (apply_spec U op s (by rw [hs]; exact hv) hr) fun o ho => ?_
  refine ⟨ho.1, ho.2.1, applyBases_of ?_⟩
  rw [← hs]
  exact ho.2.2

/-! ## The primitives with their types (6.3) -/

/-- An item of a base type with a kind is of the kind. -/
theorem ItemIs.kind {p : Program} {frames : List Frame} {n : Nat} {i : Item} {T : Base}
    {k : Rules.Kind} (h : ItemIs p frames n i T) (hk : baseKind T = some k) : KindIs i k := by
  cases h with
  | boolean h => rw [h] at hk; cases hk; exact .boolean
  | number h hr => rw [h] at hk; cases hk; exact .number hr
  | ratio h hr => rw [h] at hk; cases hk; exact .ratio hr
  | instance' => simp [baseKind] at hk
  | row => simp [baseKind] at hk
  | measure => simp [baseKind] at hk

/-- A value of a type with a kind is an item of the kind. -/
theorem ValueIs.kind {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {k : Rules.Kind} (h : ValueIs p frames key v T) (hk : kindOfType T = some k) :
    ValueOfKind v k := by
  unfold kindOfType at hk
  cases h with
  | item hl h =>
    rw [ite_eq_left hl] at hk
    exact ⟨_, rfl, h.kind hk⟩
  | list hl => rw [ite_eq_right hl] at hk; simp at hk

/-- The base of a value of a kind is the value. -/
theorem ValueOfKind.base {v : Value} {k : Rules.Kind} (h : ValueOfKind v k) :
    ValueOfKind (baseValue v) k := by
  obtain ⟨i, rfl, hi⟩ := h
  exact ⟨i, by cases hi <;> rfl, hi⟩

/-- A value of a measure type is a measure. -/
theorem ValueIs.measure_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {t : MeasureType} (h : ValueIs p frames key v T) (ht : IsMeasure T t) :
    ∃ m : Measure, v = .Item (.Measure m) ∧ m.family = t.family ∧ Exact m.magnitude ∧
      OwnerIs p frames m.owner t.owned := by
  obtain ⟨hl, hb⟩ := ht
  cases h with
  | item _ h =>
    rw [hb] at h
    cases h with
    | boolean h => simp [baseKind] at h
    | number h => simp [baseKind] at h
    | ratio h => simp [baseKind] at h
    | measure hf hx ho => exact ⟨_, rfl, hf, hx, ho⟩
  | list h => exact absurd hl h

/-- A measure is of every measure type of its family and with its owner. -/
theorem measure_valueIs {p : Program} {frames : List Frame} {key : Key} {m : Measure} {T : Ty}
    {t : MeasureType} (ht : IsMeasure T t) (hf : m.family = t.family) (hx : Exact m.magnitude)
    (ho : OwnerIs p frames m.owner t.owned) :
    ValueIs p frames key (.Item (.Measure m)) T :=
  .item ht.1 (by rw [ht.2]; exact .measure hf hx ho)

/-- The base of a value is of the kind of the base of its type. -/
theorem ValueIs.base {p : Program} {frames : List Frame} {key : Key} {v : Value} {e : Usize}
    {node : Node} {k : Rules.Kind} (hn : p.terms.val[e.val]? = some node)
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
    {ks : List Rules.Kind} {vs : List Value} (hk : List.Forall₂ (HasBase p) es ks)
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
    · exact .ordering (by simp) (.inl rfl)
    · exact .ordering (by simp) (.inl rfl)
    · exact .ordering (by simp) (.inl rfl)
    · exact .ordering (by simp) (.inl rfl)
    · exact .is
  · exact ⟨[k, l], .Number, .cons ha (.cons hb .nil), hr, hT⟩

/-- A value of a kind is of every type with the kind. -/
theorem ValueOfKind.valueIs {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {k : Rules.Kind} (h : ValueOfKind v k) (hk : kindOfType T = some k) :
    ValueIs p frames key v T := by
  unfold kindOfType at hk
  split_ifs at hk with hl
  obtain ⟨i, rfl, hi⟩ := h
  refine .item hl ?_
  cases hi with
  | boolean => exact .boolean hk
  | number hr => exact .number hk hr
  | ratio hr => exact .ratio hk hr

/-- A value of a list type is a list. -/
theorem ValueIs.list_of {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    (h : ValueIs p frames key v T) (hl : T.list ≠ none) :
    ∃ es : alloc.vec.Vec Element, v = .List es ∧ es.val.length ≤ lengthOf T ∧
      ∀ e ∈ es.val, ElementIs p frames key e T.base := by
  cases h with
  | item hn => exact absurd hn hl
  | list hn hlen he => exact ⟨_, rfl, hlen, he⟩

/-- 6.3, 8: a primitive on values of the types of its operands. -/
theorem primitive_outcome (U : Universe) {p : Program} {frames : List Frame} {key : Key}
    {op : Operator} {es : List Usize} {T : Ty} (ht : PrimitiveTyped p op es T)
    (hsz : ∀ e ∈ es, ∃ node, p.terms.val[e.val]? = some node ∧ lengthOf node.ty ≤ 1048576)
    (vs : Slice Value)
    (hv : List.Forall₂ (fun e v => ∃ node, p.terms.val[e.val]? = some node ∧
      ValueIs p frames key v node.ty) es vs.val) :
    measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
      out o = Rules.applyBases op (vs.val.map val) ⦄ := by
  have hrows : (∃ ks k, List.Forall₂ (HasBase p) es ks ∧ Row op ks k ∧ kindOfType T = some k) →
      measures.apply_bases op vs ⦃ o => WfOutcome U o ∧ OutcomeIs p frames key o T ∧
        out o = Rules.applyBases op (vs.val.map val) ⦄ := by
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
  cases op with
  | Append =>
    obtain ⟨a, b, n, m, hes, hn, hm, hT, hnl, hml, hnb, hmb, hlen⟩ := ht
    obtain ⟨v, w, n', m', hvs, hn', hvn, hm', hvm, hln, hlm⟩ := hpair a b hes
    rw [hn] at hn'
    rw [hm] at hm'
    cases hn'
    cases hm'
    obtain ⟨x, rfl, hxl, hxe⟩ := hvn.list_of hnl
    obtain ⟨y, rfl, hyl, hye⟩ := hvm.list_of hml
    have hmax : x.val.length + y.val.length ≤ Usize.max := by scalar_tac
    refine apply_bases_of fun s hs => ?_
    have hs' : s.val = [.List x, .List y] := by rw [hs, hvs]; rfl
    refine spec_mono (append_outcome_spec s hs' hmax) ?_
    rintro o ⟨r, rfl, hr, ho⟩
    refine ⟨fun ks hks => by simp at hks, fun v hv => ?_, applyBases_of (by rw [← hs, ho])⟩
    cases hv
    refine .list hT (by rw [hr, List.length_append]; omega) fun e he => ?_
    rw [hr, List.mem_append] at he
    rcases he with he | he
    · exact (hxe e he).lift (fun _ hx => hx) hnb (.inr rfl)
    · exact (hye e he).lift (fun _ hx => hx) hmb (.inr rfl)
  | Top =>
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
      refine apply_bases_of fun s hs => ?_
      have hs' : s.val = [.List x, .Item (.Number r)] := by rw [hs, hvs]; rfl
      refine spec_mono (top_outcome_spec s hs' hq (by omega)) fun o ho => ?_
      refine ⟨ho.2.1 U, fun v hv => ?_, applyBases_of (by rw [← hs, ho.2.2])⟩
      obtain ⟨r', rfl, hr⟩ := ho.1 v hv
      refine .list hT ?_ fun e he => ?_
      · exact hr.length_le.trans (hxl.trans (lengthOf_subtype hsub))
      · exact (hxe e (hr.subset he)).lift (fun _ hx => hx) hsub.2 (.inr rfl)
  | _ =>
    rcases ht with ⟨ks, k, hks, hr, hk⟩ | ht
    · exact hrows ⟨ks, k, hkinds ks hks, hr, hk⟩
    · exact hrows (MeasuresTyped.row ht)

end Lemma.Proofs
