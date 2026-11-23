import LemmaVerified.Table
import LemmaVerified.Checking

/-! The primitives (`core/src/primitives.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs primitives Rules


/-- A value of a kind. Its numbers are within the limit. -/
inductive KindIs : Value → Rules.Kind → Prop
  | boolean {b} : KindIs (.Boolean b) .Boolean
  | number {r} : Exact r → KindIs (.Number r) .Number
  | ratio {r} : Exact r → KindIs (.Ratio r) .Ratio

/-- An outcome of a kind: a value of the kind, or any veto. -/
def OfKind (o : Outcome) (k : Rules.Kind) : Prop := ∀ v, o = .Value v → KindIs v k

/-- The kind of the values of numbers. -/
def kindOf : Amount → ℚ → Val
  | .Number => .number
  | .Ratio => .ratio

def typeOf : Amount → Rules.Kind
  | .Number => .Number
  | .Ratio => .Ratio

/-- What a primitive gives: an outcome of the type that the rules give. -/
structure Gives (T : Rules.Kind) (o' : Out) (o : Outcome) : Prop where
  notMissing : ∀ U, WfOutcome U o
  typed : OfKind o T
  out : out o = o'

theorem gives_value {k : Amount} {q : rationals.Rational} (hq : Operand q) :
    primitives.value k q ⦃ o => Gives (typeOf k) (.value (kindOf k (Rational.value q))) o ⦄ := by
  unfold primitives.value
  have hx := (exact_iff q).mpr hq
  cases k
  · simp only [spec_ok]
    refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val, kindOf, rational_eq]⟩
    injection hv with hv
    exact hv ▸ .number hx
  · simp only [spec_ok]
    refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val, kindOf, rational_eq]⟩
    injection hv with hv
    exact hv ▸ .ratio hx

theorem gives_boolean (b : Bool) :
    primitives.boolean b ⦃ o => Gives .Boolean (.value (.boolean b)) o ⦄ := by
  unfold primitives.boolean
  simp only [spec_ok]
  refine ⟨fun U ks h => by simp at h, fun v hv => ?_, by simp [out, val]⟩
  injection hv with hv
  exact hv ▸ .boolean

theorem gives_veto (T : Rules.Kind) (m : Message) :
    primitives.veto m ⦃ o => Gives T (.veto (.computation m)) o ⦄ := by
  unfold primitives.veto
  simp only [spec_ok]
  exact ⟨fun U ks h => by simp at h, fun v hv => by simp at hv, by simp [out, why]⟩

theorem gives_exact {k : Amount} {q : ℚ} {e : rationals.Exact} (he : Exactly q e) :
    primitives.exact k e ⦃ o => Gives (typeOf k) (Rules.exact (kindOf k) q) o ⦄ := by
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
    primitives.divide k a b ⦃ o => Gives (typeOf k) (divided (kindOf k)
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
    primitives.modulo k a b ⦃ o => Gives (typeOf k) (divided (kindOf k)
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
    primitives.round k a b ⦃ o => Gives (typeOf k) (stepped (kindOf k) nearest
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
    primitives.floor k a b ⦃ o => Gives (typeOf k) (stepped (kindOf k) Int.floor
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
    primitives.ceiling k a b ⦃ o => Gives (typeOf k) (stepped (kindOf k) Int.ceil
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
        primitives.exact k e) ⦃ o => Gives (typeOf k) (Rules.exact (kindOf k) q) o ⦄ := by
  step with hx as ⟨e, he⟩
  exact gives_exact he

theorem arithmetic_spec {op : Operator} {k : Amount} {a b : rationals.Rational} {T : Rules.Kind}
    (ha : Operand a) (hb : Operand b) (hr : Row op [typeOf k, typeOf k] T) :
    primitives.arithmetic op k a b ⦃ o =>
      Applies op [kindOf k (Rational.value a), kindOf k (Rational.value b)] T o ⦄ := by
  unfold primitives.arithmetic
  have hrow := row_rowOf hr
  cases op with
  | Add =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (exact_outcome (add_spec ha hb))
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Subtract =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (exact_outcome (subtract_spec ha hb))
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Multiply =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (exact_outcome (multiply_spec ha hb))
      (by cases k <;> simp [Rules.apply, kindOf])
  | Divide =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (divide_outcome ha hb)
      (by cases k <;> simp [Rules.apply, kindOf])
  | Modulo =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (modulo_outcome ha hb)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Round =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (round_outcome ha hb)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Floor =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (floor_outcome ha hb)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Ceiling =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (ceiling_outcome ha hb)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Less =>
    have : T = .Boolean := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | AtMost =>
    have : T = .Boolean := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Greater =>
    have : T = .Boolean := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | AtLeast =>
    have : T = .Boolean := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | Is =>
    have : T = .Boolean := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow]
    subst this
    exact applies (ordered_outcome ha hb rfl)
      (by cases k <;> simp [Rules.apply, kindOf, Rules.arithmetic])
  | _ => cases k <;> simp [rowOf, typeOf] at hrow

theorem mixed_spec {op : Operator} {a b : rationals.Rational} {T : Rules.Kind} {k l : Amount} (hkl : k ≠ l)
    (ha : Operand a) (hb : Operand b) (hr : Row op [typeOf k, typeOf l] T) :
    primitives.mixed op k a b ⦃ o =>
      Applies op [kindOf k (Rational.value a), kindOf l (Rational.value b)] T o ⦄ := by
  unfold primitives.mixed
  have hrow := row_rowOf hr
  cases op with
  | Multiply =>
    have : T = typeOf .Number := by
      cases k <;> cases l <;> simp [rowOf, typeOf] at hrow hkl <;> simp [← hrow, typeOf]
    subst this
    exact applies (exact_outcome (multiply_spec ha hb))
      (by cases k <;> cases l <;> simp [Rules.apply, kindOf] at hkl ⊢)
  | Divide =>
    have : T = typeOf k := by
      cases k <;> cases l <;> simp [rowOf, typeOf] at hrow hkl <;> simp [← hrow, typeOf]
    subst this
    exact applies (divide_outcome ha hb)
      (by cases k <;> cases l <;> simp [Rules.apply, kindOf] at hkl ⊢)
  | _ => cases k <;> cases l <;> simp [rowOf, typeOf] at hrow hkl

theorem value_outcome {k : Amount} {q : ℚ} {x : Result rationals.Rational}
    (hx : x ⦃ r => Operand r ∧ Rational.value r = q ⦄) :
    (do let r ← x
        primitives.value k r) ⦃ o => Gives (typeOf k) (.value (kindOf k q)) o ⦄ := by
  step with hx as ⟨r, hr, hv⟩
  rw [← hv]
  exact gives_value hr

theorem single_spec {op : Operator} {a : rationals.Rational} {T : Rules.Kind} {k : Amount}
    (ha : Operand a) (hr : Row op [typeOf k] T) :
    primitives.single op k a ⦃ o => Applies op [kindOf k (Rational.value a)] T o ⦄ := by
  unfold primitives.single
  have hrow := row_rowOf hr
  cases op with
  | Absolute =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    exact applies (value_outcome (absolute_operand ha))
      (by cases k <;> simp [Rules.apply, kindOf, Rules.single])
  | Round =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    simp only
    step with one_rational_spec as ⟨q, hq, hv⟩
    exact applies (round_outcome ha hq)
      (by rw [hv]; cases k <;> simp [Rules.apply, kindOf, Rules.single])
  | Floor =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    simp only
    step with one_rational_spec as ⟨q, hq, hv⟩
    exact applies (floor_outcome ha hq)
      (by rw [hv]; cases k <;> simp [Rules.apply, kindOf, Rules.single])
  | Ceiling =>
    have : T = typeOf k := by cases k <;> simp [rowOf, typeOf] at hrow <;> simp [← hrow, typeOf]
    subst this
    simp only
    step with one_rational_spec as ⟨q, hq, hv⟩
    exact applies (ceiling_outcome ha hq)
      (by rw [hv]; cases k <;> simp [Rules.apply, kindOf, Rules.single])
  | ToNumber =>
    have hk : k = .Ratio ∧ T = typeOf .Number := by
      cases k <;> simp [rowOf, typeOf] at hrow; simp [← hrow, typeOf]
    obtain ⟨rfl, rfl⟩ := hk
    refine applies (value_outcome (q := Rational.value a) ?_) (by simp [Rules.apply, kindOf])
    rw [rational_clone_eq]
    simpa using ha
  | ToRatio =>
    have hk : k = .Number ∧ T = typeOf .Ratio := by
      cases k <;> simp [rowOf, typeOf] at hrow; simp [← hrow, typeOf]
    obtain ⟨rfl, rfl⟩ := hk
    refine applies (value_outcome (q := Rational.value a) ?_) (by simp [Rules.apply, kindOf])
    rw [rational_clone_eq]
    simpa using ha
  | _ => cases k <;> simp [rowOf, typeOf] at hrow

/-- A value is a boolean, or a number of a kind. -/
theorem value_cases {v : Value} {T : Rules.Kind} (h : KindIs v T) :
    (∃ b, v = .Boolean b ∧ T = .Boolean) ∨
    (∃ q, v = .Number q ∧ T = typeOf .Number ∧ Operand q ∧
      val v = kindOf .Number (Rational.value q)) ∨
    (∃ q, v = .Ratio q ∧ T = typeOf .Ratio ∧ Operand q ∧
      val v = kindOf .Ratio (Rational.value q)) := by
  cases h with
  | boolean => exact .inl ⟨_, rfl, rfl⟩
  | number hr =>
    exact .inr (.inl ⟨_, rfl, rfl, (exact_iff _).mp hr, by simp [val, kindOf, rational_eq]⟩)
  | ratio hr =>
    exact .inr (.inr ⟨_, rfl, rfl, (exact_iff _).mp hr, by simp [val, kindOf, rational_eq]⟩)

theorem unary_spec {op : Operator} {v : Value} {t T : Rules.Kind} (hv : KindIs v t)
    (hr : Row op [t] T) : primitives.unary op v ⦃ o => Applies op [val v] T o ⦄ := by
  unfold primitives.unary
  rcases value_cases hv with ⟨b, rfl, rfl⟩ | ⟨q, rfl, rfl, hq, hqv⟩ | ⟨q, rfl, rfl, hq, hqv⟩
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf] at hrow
    subst hrow
    exact applies (gives_boolean _) (by simp [Rules.apply, val])
  · rw [hqv]; exact single_spec hq hr
  · rw [hqv]; exact single_spec hq hr

theorem binary_spec {op : Operator} {v w : Value} {t u T : Rules.Kind} (hv : KindIs v t)
    (hw : KindIs w u) (hr : Row op [t, u] T) :
    primitives.binary op v w ⦃ o => Applies op [val v, val w] T o ⦄ := by
  unfold primitives.binary
  rcases value_cases hv with ⟨b, rfl, rfl⟩ | ⟨q, rfl, rfl, hq, hqv⟩ | ⟨q, rfl, rfl, hq, hqv⟩ <;>
    rcases value_cases hw with ⟨c, rfl, rfl⟩ | ⟨r, rfl, rfl, hr', hrv⟩ | ⟨r, rfl, rfl, hr', hrv⟩
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf] at hrow
    subst hrow
    simp only [primitives.boolean_first, primitives.booleans]
    exact applies (gives_boolean _) (by cases b <;> cases c <;> simp [Rules.apply, val])
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, typeOf] at hrow
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, typeOf] at hrow
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, typeOf] at hrow
  · rw [hqv, hrv]; exact arithmetic_spec hq hr' hr
  · rw [hqv, hrv]; exact mixed_spec (by simp) hq hr' hr
  · have hrow := row_rowOf hr
    cases op <;> simp [rowOf, typeOf] at hrow
  · rw [hqv, hrv]; exact mixed_spec (by simp) hq hr' hr
  · rw [hqv, hrv]; exact arithmetic_spec hq hr' hr

/-- 8: `apply` on values of the kinds the operator takes. -/
theorem apply_spec (U : Universe) (op : Operator) (vs : Slice Value) {ts : List Rules.Kind} {T : Rules.Kind}
    (hv : List.Forall₂ KindIs vs.val ts) (hr : Row op ts T) :
    primitives.apply op vs ⦃ o => WfOutcome U o ∧ OfKind o T ∧
      Rules.apply op (vs.val.map val) = some (out o) ⦄ := by
  have fin : ∀ o, Applies op (vs.val.map val) T o → WfOutcome U o ∧ OfKind o T ∧
      Rules.apply op (vs.val.map val) = some (out o) := by
    rintro o ⟨o', h1, h2⟩
    exact ⟨h2.notMissing U, h2.typed, by rw [h1, h2.out]⟩
  have hlen : ts.length = 1 ∨ ts.length = 2 := by cases hr <;> simp
  have hl := hv.length_eq
  unfold primitives.apply
  rcases hlen with h | h
  · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp h
    obtain ⟨v, hvs⟩ := List.length_eq_one_iff.mp (hl.trans h)
    rw [hvs] at hv fin
    cases hv with
    | cons hv _ =>
      have h1 : vs.len = 1#usize := by
        have : vs.val.length = 1 := by rw [hvs]; rfl
        scalar_tac
      simp only [h1, ite_true]
      step as ⟨x, hx⟩
      have hxv : x = v := by simpa [hvs] using hx
      rw [hxv, hvs]
      exact spec_mono (unary_spec hv hr) fin
  · obtain ⟨t, u, rfl⟩ := List.length_eq_two.mp h
    obtain ⟨v, w, hvs⟩ := List.length_eq_two.mp (hl.trans h)
    rw [hvs] at hv fin
    cases hv with
    | cons hv hv' =>
      cases hv' with
      | cons hw _ =>
        have h2 : vs.val.length = 2 := by rw [hvs]; rfl
        have h1 : ¬ vs.len = 1#usize := by scalar_tac
        simp only [h1, ite_false]
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        have hxv : x = v := by simpa [hvs] using hx
        have hyw : y = w := by simpa [hvs] using hy
        rw [hxv, hyw, hvs]
        exact spec_mono (binary_spec hv hw hr) fin

end Lemma.Proofs
