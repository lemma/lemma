module

public import Proofs.Math.RootFits
public import Proofs.Math.ExactComparison

/-! Theorem 8, the primitive contract: a primitive applied to operands of the types
that its operator admits gives a value of the type that the table gives, or a violation. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem view_of_ratio {v : Value} {E : Elem} (h : v.OfElem E) (hk : E.kind? = some .ratio) :
    ∃ q, view v = some (.ratio q, 0) ∧ Fits q := by
  cases E <;> simp [Elem.kind?] at hk
  case measure m =>
    cases m with
    | ratio =>
      obtain ⟨q, rfl, hq⟩ := ofElem_ratio.mp h
      exact ⟨q, rfl, hq⟩
    | dimension d' => simp at hk

theorem make_num_ok {q : ℚ} {d : Dimension} (hf : Fits q) : (make (.num q) d).OfElem (Elem.ofDim d) := by
  by_cases hd : d = 0
  · subst hd; simp [make, Elem.ofDim, Value.OfElem, hf]
  · simp [make, Elem.ofDim, hd, Value.OfElem, hf]

theorem radicalStep_ok {op : Op} {a : Radical} {d : Dimension} {step : ℚ} {v : Value}
    (h : radicalStep op a d step = .ok v) : v.OfElem (Elem.ofDim d) := by
  obtain ⟨q,hq,rfl⟩ := radicalStep_value h
  exact make_num_ok hq

theorem make_radical_ok {d : Dimension} {a : Radical} (ha : a.within) :
    (make (.radical a) d).OfElem (Elem.ofDim d) := by
  by_cases hd : d = 0 <;> simp [make, Elem.ofDim, hd, Value.OfElem, ha]

theorem single_ok {d : Dimension} {k : ℚ} {x : Quadratic k} (h : x.within) :
    (make x.simplify d).OfElem (Elem.ofDim d) := by
  unfold Quadratic.simplify
  split
  · exact make_num_ok h.2.2.1
  · exact make_radical_ok h

theorem algebraic_ok {op : Op} {a b : Sc} {d e : Dimension} {v : Value}
    (h : algebraic op a b d e = .ok v) : v.OfElem (Elem.ofDim (resultDim op d e)) := by
  rcases algebraic_result op a b d e with hr | hr | ⟨x,hx,hr⟩ <;> rw [hr] at h <;> cases h
  cases x with
  | single => exact single_ok hx
  | pair =>
    simp only [Radical.simplify]
    split
    · exact single_ok hx.1
    · exact make_radical_ok hx

theorem exact_num_ok {d : Dimension} {q : ℚ} {v : Value} (h : exact .num d q = .ok v) :
    v.OfElem (Elem.ofDim d) := by
  by_cases hf : Fits q
  · simp [exact, hf] at h
    subst h
    by_cases hd : d = 0
    · subst hd; simp [make, Elem.ofDim, Value.OfElem, hf]
    · simp [make, Elem.ofDim, hd, Value.OfElem, hf]
  · simp [exact, hf] at h

theorem exact_ratio_ok {q : ℚ} {v : Value} (h : exact .ratio 0 q = .ok v) :
    v.OfElem (.measure .ratio) := by
  by_cases hf : Fits q
  · simp [exact, hf] at h
    subst h
    simp [make, Value.OfElem, hf]
  · simp [exact, hf] at h

theorem add_sound (δ : Precision) {a b E : Elem} {v₁ v₂ : Value} (h₁ : v₁.OfElem a)
    (h₂ : v₂.OfElem b) (hE : addType a b = some E) :
    ∃ r, Op.apply δ .add [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  unfold addType at hE
  split at hE
  · cases hE
    obtain ⟨q, rfl, hq⟩ := ofElem_ratio.mp h₁
    obtain ⟨q', rfl, hq'⟩ := ofElem_ratio.mp h₂
    refine ⟨exact .ratio 0 (q + q'), ?_, fun v hv => exact_ratio_ok hv⟩
    simp [Op.apply, view]
  · split at hE
    · rename_i d e hk1 hk2
      by_cases hde : d = e
      · simp [hde] at hE
        subst hE
        subst hde
        rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨x,hq,-⟩ <;>
          rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨y,hq',-⟩
        case inl.inr | inr.inl | inr.inr =>
          simp [Op.apply,hq,hq']
          exact fun v hv => algebraic_ok (op := .add) hv
        refine ⟨exact .num d (q + q'), ?_, fun v hv => exact_num_ok hv⟩
        simp [Op.apply, hq, hq']
      · simp [hde] at hE
    · simp at hE

theorem fits_abs {q : ℚ} (h : Fits q) : Fits |q| := by
  unfold Fits at h ⊢
  rcases abs_choice q with e | e <;> rw [e]
  · exact h
  · simpa using h

theorem Elem.ofDim_zero : Elem.ofDim 0 = .number := by simp [Elem.ofDim]

theorem divided_num_ok {d : Dimension} {q x : ℚ} {v : Value} (h : divided .num d q x = .ok v) :
    v.OfElem (Elem.ofDim d) := by
  unfold divided at h
  by_cases hx : x = 0
  · simp [hx] at h
  · simp [hx] at h
    exact exact_num_ok h

theorem divided_ratio_ok {q x : ℚ} {v : Value} (h : divided .ratio 0 q x = .ok v) :
    v.OfElem (.measure .ratio) := by
  unfold divided at h
  by_cases hx : x = 0
  · simp [hx] at h
  · simp [hx] at h
    exact exact_ratio_ok h

theorem stepped_num_ok {d : Dimension} {rd : ℚ → Int} {q s : ℚ} {v : Value}
    (h : stepped .num d rd q s = .ok v) : v.OfElem (Elem.ofDim d) := by
  unfold stepped at h
  by_cases hs : 0 < s
  · simp [hs] at h
    exact exact_num_ok h
  · simp [hs] at h

theorem stepped_ratio_ok {rd : ℚ → Int} {q s : ℚ} {v : Value}
    (h : stepped .ratio 0 rd q s = .ok v) : v.OfElem (.measure .ratio) := by
  unfold stepped at h
  by_cases hs : 0 < s
  · simp [hs] at h
    exact exact_ratio_ok h
  · simp [hs] at h

theorem approximate_num_ok {δ : Precision} {op : Op} {x y : ℚ} {v : Value}
    (h : approximate δ .num op x y = .ok v) : v.OfElem .number := by
  unfold approximate at h
  split_ifs at h <;> first
    | (simp at h; done)
    | simpa [Elem.ofDim_zero] using exact_num_ok h

theorem approximate_ratio_ok {δ : Precision} {op : Op} {x y : ℚ} {v : Value}
    (h : approximate δ .ratio op x y = .ok v) : v.OfElem (.measure .ratio) := by
  unfold approximate at h
  split_ifs at h <;> first
    | (simp at h; done)
    | exact exact_ratio_ok h

theorem sub_sound (δ : Precision) {a b E : Elem} {v₁ v₂ : Value} (h₁ : v₁.OfElem a)
    (h₂ : v₂.OfElem b) (hE : addType a b = some E) :
    ∃ r, Op.apply δ .sub [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  unfold addType at hE
  split at hE
  · cases hE
    obtain ⟨q, rfl, hq⟩ := ofElem_ratio.mp h₁
    obtain ⟨q', rfl, hq'⟩ := ofElem_ratio.mp h₂
    refine ⟨exact .ratio 0 (q - q'), ?_, fun v hv => exact_ratio_ok hv⟩
    simp [Op.apply, view]
  · split at hE
    · rename_i d e hk1 hk2
      by_cases hde : d = e
      · simp [hde] at hE
        subst hE
        subst hde
        rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨x,hq,-⟩ <;>
          rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨y,hq',-⟩
        case inl.inr | inr.inl | inr.inr =>
          simp [Op.apply,hq,hq']
          exact fun v hv => algebraic_ok (op := .sub) hv
        refine ⟨exact .num d (q - q'), ?_, fun v hv => exact_num_ok hv⟩
        simp [Op.apply, hq, hq']
      · simp [hde] at hE
    · simp at hE

theorem mul_sound (δ : Precision) {a b E : Elem} {v₁ v₂ : Value} (h₁ : v₁.OfElem a)
    (h₂ : v₂.OfElem b) (hE : mulType a b = some E) :
    ∃ r, Op.apply δ .mul [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  unfold mulType at hE
  split at hE
  · cases hE
    obtain ⟨q, hq, hf⟩ := view_of_ratio h₁ ‹_›
    obtain ⟨q', hq', hf'⟩ := view_of_ratio h₂ ‹_›
    obtain ⟨x, hx⟩ : ∃ x, view v₁ = some (.ratio x, 0) := ⟨q, hq⟩
    refine ⟨exact .ratio 0 (q * q'), ?_, fun v hv => exact_ratio_ok hv⟩
    simp [Op.apply, hq, hq']
  · rename_i hk1 hk2
    cases hE
    obtain ⟨q,hq,-⟩ := view_of_ratio h₁ hk1
    rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨_,hq',-⟩
    case inr =>
      exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hq'], fun _ hv => by cases hv⟩
    refine ⟨exact .num _ (q * q'), ?_, fun v hv => exact_num_ok hv⟩
    simp [Op.apply, hq, hq']
  · rename_i hk1 hk2
    cases hE
    obtain ⟨q',hq',-⟩ := view_of_ratio h₂ hk2
    rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨_,hq,-⟩
    case inr =>
      exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hq'], fun _ hv => by cases hv⟩
    refine ⟨exact .num _ (q * q'), ?_, fun v hv => exact_num_ok hv⟩
    simp [Op.apply, hq, hq']
  · rename_i hk1 hk2
    cases hE
    rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨x,hq,-⟩ <;>
      rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨y,hq',-⟩
    case inl.inr | inr.inl | inr.inr =>
      simp [Op.apply,hq,hq']
      exact fun v hv => algebraic_ok (op := .mul) hv
    refine ⟨exact .num _ (q * q'), ?_, fun v hv => exact_num_ok hv⟩
    simp [Op.apply, hq, hq']
  · simp at hE

theorem div_sound (δ : Precision) {a b E : Elem} {v₁ v₂ : Value} (h₁ : v₁.OfElem a)
    (h₂ : v₂.OfElem b) (hE : divType a b = some E) :
    ∃ r, Op.apply δ .div [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  unfold divType at hE
  split at hE
  · rename_i hk1 hk2
    cases hE
    obtain ⟨q, hq, _⟩ := view_of_ratio h₁ hk1
    obtain ⟨q', hq', _⟩ := view_of_ratio h₂ hk2
    refine ⟨divided .ratio 0 (q / q') q', ?_, fun v hv => divided_ratio_ok hv⟩
    simp [Op.apply, hq, hq']
  · rename_i hk1 hk2
    cases hE
    obtain ⟨q',hq',-⟩ := view_of_ratio h₂ hk2
    rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨_,hq,-⟩
    case inr =>
      exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hq'], fun _ hv => by cases hv⟩
    refine ⟨divided .num _ (q / q') q', ?_, fun v hv => divided_num_ok hv⟩
    simp [Op.apply, hq, hq']
  · rename_i e hk1 hk2
    by_cases he : e = 0
    · simp [he] at hE
      cases hE
      obtain ⟨q,hq,-⟩ := view_of_ratio h₁ hk1
      rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨_,hq',-⟩
      case inr =>
        exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hq'], fun _ hv => by cases hv⟩
      refine ⟨divided .ratio 0 (q / q') q', ?_, fun v hv => divided_ratio_ok hv⟩
      subst he
      simp [Op.apply, hq, hq']
    · simp [he] at hE
  · rename_i d e hk1 hk2
    cases hE
    rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨x,hq,-⟩ <;>
      rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨y,hq',-⟩
    case inl.inr | inr.inl | inr.inr =>
      simp [Op.apply,hq,hq']
      exact fun v hv => algebraic_ok (op := .div) hv
    refine ⟨divided .num (d - e) (q / q') q', ?_, fun v hv => divided_num_ok hv⟩
    simp [Op.apply, hq, hq']
  · simp at hE

theorem round1_sound (δ : Precision) {op : Op} (hop : op = .round ∨ op = .floor ∨ op = .ceil)
    {a E : Elem} {v₁ : Value} (h₁ : v₁.OfElem a) (hE : roundType [a] = some E) :
    ∃ r, Op.apply δ op [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  simp only [roundType] at hE
  split at hE
  · rename_i hk
    cases hE
    obtain ⟨q, hq, _⟩ := view_of_ratio h₁ hk
    rcases hop with rfl | rfl | rfl
    · exact ⟨stepped .ratio 0 nearest q 1, by simp [Op.apply, hq], fun v hv => stepped_ratio_ok hv⟩
    · exact ⟨stepped .ratio 0 Int.floor q 1, by simp [Op.apply, hq], fun v hv => stepped_ratio_ok hv⟩
    · exact ⟨stepped .ratio 0 Int.ceil q 1, by simp [Op.apply, hq], fun v hv => stepped_ratio_ok hv⟩
  · rename_i d hk
    cases hE
    rcases view_of_dim h₁ hk with ⟨q,hq,-⟩ | ⟨x,hx,-⟩
    case inr =>
      exact ⟨radicalStep op x d 1, by rcases hop with rfl | rfl | rfl <;> simp [Op.apply,hx],
        fun _ hv => radicalStep_ok hv⟩
    rcases hop with rfl | rfl | rfl
    · exact ⟨stepped .num _ nearest q 1, by simp [Op.apply, hq], fun v hv => stepped_num_ok hv⟩
    · exact ⟨stepped .num _ Int.floor q 1, by simp [Op.apply, hq], fun v hv => stepped_num_ok hv⟩
    · exact ⟨stepped .num _ Int.ceil q 1, by simp [Op.apply, hq], fun v hv => stepped_num_ok hv⟩
  · simp at hE

theorem round2_sound (δ : Precision) {op : Op} (hop : op = .round ∨ op = .floor ∨ op = .ceil)
    {a s E : Elem} {v₁ v₂ : Value} (h₁ : v₁.OfElem a) (h₂ : v₂.OfElem s)
    (hE : roundType [a, s] = some E) :
    ∃ r, Op.apply δ op [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  simp only [roundType] at hE
  split at hE
  · rename_i hk1 hk2
    cases hE
    obtain ⟨q, hq, _⟩ := view_of_ratio h₁ hk1
    obtain ⟨q', hq', _⟩ := view_of_ratio h₂ hk2
    rcases hop with rfl | rfl | rfl
    · exact ⟨stepped .ratio 0 nearest q q', by simp [Op.apply, hq, hq'], fun v hv => stepped_ratio_ok hv⟩
    · exact ⟨stepped .ratio 0 Int.floor q q', by simp [Op.apply, hq, hq'], fun v hv => stepped_ratio_ok hv⟩
    · exact ⟨stepped .ratio 0 Int.ceil q q', by simp [Op.apply, hq, hq'], fun v hv => stepped_ratio_ok hv⟩
  · rename_i d e hk1 hk2
    by_cases hde : d = e
    · simp [hde] at hE
      cases hE
      subst hde
      rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨x,hx,-⟩ <;>
        rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨y,hy,-⟩
      case inl.inr | inr.inr =>
        refine ⟨.error .precisionNotEnough, ?_, fun _ hv => by cases hv⟩
        rcases hop with rfl | rfl | rfl <;> simp_all [Op.apply]
      case inr.inl =>
        refine ⟨radicalStep op x _ q', ?_, fun _ hv => radicalStep_ok hv⟩
        rcases hop with rfl | rfl | rfl <;> simp [Op.apply,hx,hq']
      rcases hop with rfl | rfl | rfl
      · exact ⟨stepped .num _ nearest q q', by simp [Op.apply, hq, hq'], fun v hv => stepped_num_ok hv⟩
      · exact ⟨stepped .num _ Int.floor q q', by simp [Op.apply, hq, hq'], fun v hv => stepped_num_ok hv⟩
      · exact ⟨stepped .num _ Int.ceil q q', by simp [Op.apply, hq, hq'], fun v hv => stepped_num_ok hv⟩
    · simp [hde] at hE
  · simp at hE

theorem holds_ok {b : Prop} [Decidable b] {v : Value} (h : holds b = .ok v) : v.OfElem .boolean := by
  simp [holds] at h
  subst h
  simp [Value.OfElem]

theorem mod_sound (δ : Precision) {v₁ v₂ : Value} (h₁ : v₁.OfElem .number)
    (h₂ : v₂.OfElem .number) :
    ∃ r, Op.apply δ .mod [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem .number := by
  rcases ofElem_number.mp h₁ with ⟨q,rfl,-⟩ | ⟨x,rfl,-⟩ <;>
    rcases ofElem_number.mp h₂ with ⟨q',rfl,-⟩ | ⟨y,rfl,-⟩
  case inl.inr | inr.inl | inr.inr =>
    exact ⟨.error .precisionNotEnough, by simp [Op.apply,view], fun _ hv => by cases hv⟩
  refine ⟨divided .num 0 (q - q' * ⌊q / q'⌋) q', ?_, fun v hv => ?_⟩
  · simp [Op.apply, view]
  · simpa [Elem.ofDim_zero] using divided_num_ok hv

theorem abs_sound (δ : Precision) {a E : Elem} {v₁ : Value} (h₁ : v₁.OfElem a)
    (hE : roundType [a] = some E) :
    ∃ r, Op.apply δ .abs [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  simp only [roundType] at hE
  split at hE
  · rename_i hk
    cases hE
    obtain ⟨q, hq, hf⟩ := view_of_ratio h₁ hk
    refine ⟨.ok (make (.ratio |q|) 0), by simp [Op.apply, hq], fun v hv => ?_⟩
    cases hv
    simp [make, Value.OfElem, fits_abs hf]
  · rename_i d hk
    cases hE
    rcases view_of_dim h₁ hk with ⟨q,hq,hf⟩ | ⟨x,hx,-⟩
    case inr =>
      refine ⟨.error .precisionNotEnough, ?_, fun _ hv => by cases hv⟩
      cases x <;> simp [Op.apply,hx,radicalStep]
    refine ⟨.ok (make (.num |q|) d), by simp [Op.apply, hq], fun v hv => ?_⟩
    cases hv
    by_cases hd : d = 0
    · subst hd; simp [make, Elem.ofDim, Value.OfElem, fits_abs hf]
    · simp [make, Elem.ofDim, hd, Value.OfElem, fits_abs hf]
  · simp at hE

theorem PS.of_parts {δ : Precision} {op : Op} {vs : List Value} {E : Elem}
    (h1 : ∃ r, Op.apply δ op vs = some r)
    (h2 : ∀ r, Op.apply δ op vs = some r → ∀ v, r = .ok v → v.OfElem E) :
    ∃ r, Op.apply δ op vs = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  obtain ⟨r, hr⟩ := h1
  exact ⟨r, hr, h2 r hr⟩

theorem approx_sound (δ : Precision) {op : Op}
    (hop : op = .sqrt ∨ op = .sin ∨ op = .cos ∨ op = .tan ∨ op = .asin ∨ op = .acos ∨
      op = .atan ∨ op = .log ∨ op = .exp)
    {v₁ : Value} (h₁ : v₁.OfElem .number) :
    ∃ r, Op.apply δ op [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem .number := by
  rcases ofElem_number.mp h₁ with ⟨q,rfl,hq⟩ | ⟨x,rfl,-⟩
  case inr =>
    refine ⟨.error .precisionNotEnough, ?_, fun _ hv => by cases hv⟩
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x <;> simp [Op.apply,view,radicalStep]
  refine PS.of_parts ?_ ?_
  · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Op.apply, view]
  · intro r hr v hv
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [Op.apply, view] at hr; subst hr; first | exact squareRoot_num_ok hq hv | exact approximate_num_ok hv)

theorem fits_natCast (n : Nat) (h : n < 2 ^ bits) : Fits (n : ℚ) := by
  unfold Fits
  simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact ⟨h, Nat.one_lt_two_pow (by decide)⟩

theorem not_sound (δ : Precision) {v₁ : Value} (h₁ : v₁.OfElem .boolean) :
    ∃ r, Op.apply δ .not [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem .boolean := by
  obtain ⟨b, rfl⟩ := ofElem_boolean.mp h₁
  refine PS.of_parts (by simp [Op.apply, view]) ?_
  intro r hr v hv
  simp [Op.apply, view] at hr; subst hr
  cases hv
  simp [Value.OfElem]

theorem toNumber_sound (δ : Precision) {v₁ : Value} (h₁ : v₁.OfElem (.measure .ratio)) :
    ∃ r, Op.apply δ .toNumber [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem .number := by
  obtain ⟨q, rfl, hq⟩ := ofElem_ratio.mp h₁
  refine PS.of_parts (by simp [Op.apply, view]) ?_
  intro r hr v hv
  simp [Op.apply, view] at hr; subst hr
  cases hv
  simp [Value.OfElem, hq]

theorem toRatio_sound (δ : Precision) {v₁ : Value} (h₁ : v₁.OfElem .number) :
    ∃ r, Op.apply δ .toRatio [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem (.measure .ratio) := by
  rcases ofElem_number.mp h₁ with ⟨q,rfl,hq⟩ | ⟨x,rfl,-⟩
  case inr =>
    refine ⟨.error .precisionNotEnough, ?_, fun _ hv => by cases hv⟩
    cases x <;> simp [Op.apply,view,radicalStep]
  refine PS.of_parts (by simp [Op.apply, view]) ?_
  intro r hr v hv
  simp [Op.apply, view] at hr; subst hr
  cases hv
  simp [Value.OfElem, hq]

theorem textLength_sound (δ : Precision) {v₁ : Value} (h₁ : v₁.OfElem .text) :
    ∃ r, Op.apply δ .textLength [v₁] = some r ∧ ∀ v, r = .ok v → v.OfElem .number := by
  obtain ⟨s, rfl, hs, _⟩ := ofElem_text.mp h₁
  refine PS.of_parts (by simp [Op.apply, view]) ?_
  intro r hr v hv
  simp [Op.apply, view] at hr; subst hr
  cases hv
  simpa [Value.OfElem] using fits_natCast _ hs

theorem powered_exists {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ} (hn : n.den = 1)
    (hd : d ≠ 0) : ∃ r, powered δ a d n = some r := by
  have hex : ∃ m : Int, (m : ℚ) = n := ⟨n.num, by exact_mod_cast Rat.intCast_num_of_den_eq_one hn⟩
  unfold powered
  simp only [hd, hex, ↓reduceIte, ↓reduceDIte]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem powered_ok {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ} (hn : n.den = 1)
    (hd : d ≠ 0) {r : Res} (h : powered δ a d n = some r) :
    ∀ v, r = .ok v → v.OfElem (Elem.ofDim (n.num • d)) := by
  have hex : ∃ m : Int, (m : ℚ) = n := ⟨n.num, by exact_mod_cast Rat.intCast_num_of_den_eq_one hn⟩
  have hc : hex.choose = n.num := by
    have h1 : ((hex.choose : Int) : ℚ) = n := hex.choose_spec
    have h2 : ((n.num : Int) : ℚ) = n := by exact_mod_cast Rat.intCast_num_of_den_eq_one hn
    exact_mod_cast h1.trans h2.symm
  unfold powered at h
  simp only [hd, hex, ↓reduceIte, ↓reduceDIte] at h
  split_ifs at h
  · cases h; intro v hv; cases hv
  · cases h
    intro v hv
    rw [← hc]
    exact exact_num_ok hv

theorem pow_sound (δ : Precision) {a b E : Elem} {l : Option ℚ} {v₁ v₂ : Value}
    (h₁ : v₁.OfElem a) (h₂ : v₂.OfElem b) (hl : ∀ q, l = some q → v₂ = .num q)
    (hE : powType a b l = some E) :
    ∃ r, Op.apply δ .pow [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem E := by
  unfold powType at hE
  split at hE
  · rename_i d e hk1 hk2
    by_cases he : e = 0
    · subst he
      rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨x,hq,-⟩ <;>
        rcases view_of_dim h₂ hk2 with ⟨n,hn,-⟩ | ⟨y,hn,-⟩
      case inl.inr | inr.inl | inr.inr =>
        exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hn], fun _ hv => by cases hv⟩
      by_cases hd : d = 0
      · subst hd
        simp at hE
        subst hE
        refine PS.of_parts (by simp [Op.apply, hq, hn, powered]) ?_
        intro r hr v hv
        simp [Op.apply, hq, hn, powered] at hr
        subst hr
        exact approximate_num_ok hv
      · simp only [hd, ite_false] at hE
        cases hl' : l with
        | none => simp [hl'] at hE
        | some lq =>
          simp only [hl'] at hE
          by_cases hden : lq.den = 1
          · simp [hden] at hE
            subst hE
            have hv₂ := hl lq hl'
            subst hv₂
            have hn' : lq = n := by simpa [view] using hn
            subst hn'
            obtain ⟨r, hr⟩ := powered_exists (δ := δ) (a := q) hden hd
            have hm : [v₁, Value.num lq].mapM view = some [(Sc.num q, d), (Sc.num lq, 0)] := by
              simp [hq, hn]
            refine ⟨r, ?_, powered_ok hden hd hr⟩
            unfold Op.apply
            rw [hm]
            simp [hr]
          · simp [hden] at hE
    · simp [he] at hE
  · rename_i d hk1 hk2
    by_cases hd : d = 0
    · simp [hd] at hE
      subst hE
      obtain ⟨q',hq',-⟩ := view_of_ratio h₂ hk2
      rcases view_of_dim h₁ hk1 with ⟨q,hq,-⟩ | ⟨_,hq,-⟩
      case inr =>
        exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hq'], fun _ hv => by cases hv⟩
      refine PS.of_parts (by simp [Op.apply, hq, hq']) ?_
      intro r hr v hv
      simp [Op.apply, hq, hq'] at hr
      subst hr
      exact approximate_num_ok hv
    · simp [hd] at hE
  · rename_i e hk1 hk2
    by_cases he : e = 0
    · simp [he] at hE
      subst hE
      obtain ⟨q,hq,-⟩ := view_of_ratio h₁ hk1
      rcases view_of_dim h₂ hk2 with ⟨q',hq',-⟩ | ⟨_,hq',-⟩
      case inr =>
        exact ⟨.error .precisionNotEnough, by simp [Op.apply,hq,hq'], fun _ hv => by cases hv⟩
      refine PS.of_parts (by simp [Op.apply, hq, hq']) ?_
      intro r hr v hv
      simp [Op.apply, hq, hq'] at hr
      subst hr
      exact approximate_ratio_ok hv
    · simp [he] at hE
  · rename_i hk1 hk2
    cases hE
    obtain ⟨q, hq, _⟩ := view_of_ratio h₁ hk1
    obtain ⟨q', hq', _⟩ := view_of_ratio h₂ hk2
    refine PS.of_parts (by simp [Op.apply, hq, hq']) ?_
    intro r hr v hv
    simp [Op.apply, hq, hq'] at hr
    subst hr
    exact approximate_ratio_ok hv
  · simp at hE

theorem opType_number1 {op : Op} {a : Elem} {l : Option ℚ} {E : Elem}
    (hop : op = .sqrt ∨ op = .sin ∨ op = .cos ∨ op = .tan ∨ op = .asin ∨ op = .acos ∨
      op = .atan ∨ op = .log ∨ op = .exp) (h : opType op [(a, l)] = some E) :
    a = .number ∧ E = .number := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a <;> simp [opType] at h <;> exact ⟨rfl, h.symm⟩

theorem opType_cmp {op : Op} {a b : Elem} {l l' : Option ℚ} {E : Elem}
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) (h : opType op [(a, l), (b, l')] = some E) :
    a = b ∧ a.Ordered ∧ E = .boolean := by
  rcases hop with rfl | rfl | rfl | rfl <;>
    (simp only [opType] at h; split_ifs at h with h1; cases h; exact ⟨h1.1, h1.2, rfl⟩)

theorem primitiveSound (δ : Precision) : PrimitiveSound δ := by
  intro op vs ts ls E hOps hE
  obtain ⟨hl1, hl2, hof, hlit⟩ := hOps
  rcases ts with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, ts'⟩⟩⟩
  · cases ls <;> cases op <;> simp [opType, roundType] at hE
  · -- one operand
    obtain ⟨v1, rfl⟩ : ∃ v1, vs = [v1] := by
      match vs, hl1 with
      | [x], _ => exact ⟨x, rfl⟩
    obtain ⟨l1, rfl⟩ : ∃ l1, ls = [l1] := by
      match ls, hl2 with
      | [x], _ => exact ⟨x, rfl⟩
    have h1 : v1.OfElem t1 := hof (v1, t1) (by simp)
    simp only [List.zip_cons_cons, List.zip_nil_right] at hE
    cases op
    case abs => exact abs_sound δ h1 (by simpa [opType] using hE)
    case round => exact round1_sound δ (Or.inl rfl) h1 (by simpa [opType] using hE)
    case floor => exact round1_sound δ (Or.inr (Or.inl rfl)) h1 (by simpa [opType] using hE)
    case ceil => exact round1_sound δ (Or.inr (Or.inr rfl)) h1 (by simpa [opType] using hE)
    case sqrt =>
      obtain ⟨rfl, rfl⟩ := opType_number1 (Or.inl rfl) hE
      exact approx_sound δ (Or.inl rfl) h1
    case sin =>
      obtain ⟨rfl, rfl⟩ := opType_number1 (Or.inr (Or.inl rfl)) hE
      exact approx_sound δ (Or.inr (Or.inl rfl)) h1
    case cos =>
      obtain ⟨rfl, rfl⟩ := opType_number1 (Or.inr (Or.inr (Or.inl rfl))) hE
      exact approx_sound δ (Or.inr (Or.inr (Or.inl rfl))) h1
    case tan =>
      obtain ⟨rfl, rfl⟩ := opType_number1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hE
      exact approx_sound δ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1
    case asin =>
      obtain ⟨rfl, rfl⟩ := opType_number1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hE
      exact approx_sound δ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h1
    case acos =>
      obtain ⟨rfl, rfl⟩ := opType_number1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hE
      exact approx_sound δ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h1
    case atan =>
      obtain ⟨rfl, rfl⟩ := opType_number1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hE
      exact approx_sound δ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h1
    case log =>
      obtain ⟨rfl, rfl⟩ := opType_number1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hE
      exact approx_sound δ
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) h1
    case exp =>
      obtain ⟨rfl, rfl⟩ := opType_number1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hE
      exact approx_sound δ
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) h1
    case not =>
      cases t1 <;> simp [opType] at hE
      subst hE
      exact not_sound δ h1
    case toNumber =>
      cases t1 <;> simp [opType] at hE
      rename_i m
      cases m <;> simp at hE
      subst hE
      exact toNumber_sound δ h1
    case toRatio =>
      cases t1 <;> simp [opType] at hE
      subst hE
      exact toRatio_sound δ h1
    case textLength =>
      cases t1 <;> simp [opType] at hE
      subst hE
      exact textLength_sound δ h1
    all_goals simp [opType] at hE
  · -- two operands
    obtain ⟨v1, v2, rfl⟩ : ∃ v1 v2, vs = [v1, v2] := by
      match vs, hl1 with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    obtain ⟨l1, l2, rfl⟩ : ∃ l1 l2, ls = [l1, l2] := by
      match ls, hl2 with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    have h1 : v1.OfElem t1 := hof (v1, t1) (by simp)
    have h2 : v2.OfElem t2 := hof (v2, t2) (by simp)
    have hl : ∀ q, l2 = some q → v2 = .num q := fun q hq => hlit (v2, l2) (by simp) q hq
    simp only [List.zip_cons_cons, List.zip_nil_right] at hE
    cases op
    case add => exact add_sound δ h1 h2 (by simpa [opType] using hE)
    case sub => exact sub_sound δ h1 h2 (by simpa [opType] using hE)
    case mul => exact mul_sound δ h1 h2 (by simpa [opType] using hE)
    case div => exact div_sound δ h1 h2 (by simpa [opType] using hE)
    case pow => exact pow_sound δ h1 h2 hl (by simpa [opType] using hE)
    case round => exact round2_sound δ (Or.inl rfl) h1 h2 (by simpa [opType] using hE)
    case floor => exact round2_sound δ (Or.inr (Or.inl rfl)) h1 h2 (by simpa [opType] using hE)
    case ceil => exact round2_sound δ (Or.inr (Or.inr rfl)) h1 h2 (by simpa [opType] using hE)
    case mod =>
      cases t1 <;> cases t2 <;> simp [opType] at hE
      subst hE
      exact mod_sound δ h1 h2
    case lt =>
      obtain ⟨rfl, ho, rfl⟩ := opType_cmp (Or.inl rfl) hE
      exact cmp_sound δ (Or.inl rfl) ho h1 h2
    case le =>
      obtain ⟨rfl, ho, rfl⟩ := opType_cmp (Or.inr (Or.inl rfl)) hE
      exact cmp_sound δ (Or.inr (Or.inl rfl)) ho h1 h2
    case gt =>
      obtain ⟨rfl, ho, rfl⟩ := opType_cmp (Or.inr (Or.inr (Or.inl rfl))) hE
      exact cmp_sound δ (Or.inr (Or.inr (Or.inl rfl))) ho h1 h2
    case ge =>
      obtain ⟨rfl, ho, rfl⟩ := opType_cmp (Or.inr (Or.inr (Or.inr rfl))) hE
      exact cmp_sound δ (Or.inr (Or.inr (Or.inr rfl))) ho h1 h2
    case is =>
      simp only [opType] at hE
      split_ifs at hE with hh
      cases hE
      obtain ⟨rfl, hh⟩ := hh
      exact is_sound δ hh h1 h2
    all_goals simp [opType] at hE
  · -- three or more operands
    rcases ls with _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, ls'⟩⟩⟩
    · simp at hl2
    · simp at hl2
    · simp at hl2
    · cases op <;> simp [opType, roundType] at hE

/-! ## The rest of the contract -/

theorem exactArithmetic (δ : Precision) : ExactArithmetic δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro a b <;> simp [Op.apply, view]

theorem approximateIsDefined (δ : Precision) : ApproximateIsDefined δ := by
  intro op a hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Op.apply, view]

/-- A result whose values hold no thunk. -/
def Res.Flat (r : Res) : Prop := ∀ v, r = .ok v → v.Flat

theorem make_flat (k : Sc) (d : Dimension) : (make k d).Flat := by
  cases k <;> simp only [make] <;> (try split_ifs) <;> trivial

theorem exact_flat (k : ℚ → Sc) (d : Dimension) (q : ℚ) : Res.Flat (exact k d q) := by
  intro v hv
  by_cases hf : Fits q
  · simp [exact, hf] at hv; subst hv; exact make_flat _ _
  · simp [exact, hf] at hv

theorem divided_flat (k : ℚ → Sc) (d : Dimension) (q x : ℚ) : Res.Flat (divided k d q x) := by
  intro v hv
  by_cases hx : x = 0
  · simp [divided, hx] at hv
  · simp [divided, hx] at hv; exact exact_flat k d q v hv

theorem stepped_flat (k : ℚ → Sc) (d : Dimension) (rd : ℚ → Int) (q s : ℚ) :
    Res.Flat (stepped k d rd q s) := by
  intro v hv
  by_cases hs : 0 < s
  · simp [stepped, hs] at hv; exact exact_flat k d _ v hv
  · simp [stepped, hs] at hv

theorem squareRoot_flat (a : ℚ) : Res.Flat (squareRoot a) := by
  intro v hv
  unfold squareRoot at hv
  split_ifs at hv <;> cases hv <;> trivial

theorem approximate_flat (δ : Precision) (k : ℚ → Sc) (op : Op) (x y : ℚ) :
    Res.Flat (approximate δ k op x y) := by
  intro v hv
  unfold approximate at hv
  split_ifs at hv <;> first
    | (simp at hv; done)
    | exact exact_flat k 0 _ v hv

theorem holds_flat (b : Prop) [Decidable b] : Res.Flat (holds b) := by
  intro v hv
  simp [holds] at hv
  subst hv
  simp [Value.Flat]

theorem ok_flat (v : Value) (h : v.Flat) : Res.Flat (.ok v) := by
  intro w hw
  cases hw
  exact h

theorem powered_flat {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ} {r : Res}
    (h : powered δ a d n = some r) : Res.Flat r := by
  unfold powered at h
  split_ifs at h <;> first
    | (cases h; exact approximate_flat _ _ _ _ _)
    | (cases h; intro v hv; cases hv)
    | (cases h; exact exact_flat _ _ _)

theorem symbolic_flat {op : Op} {args} {r : Res} (hr : symbolic op args = some r) : Res.Flat r := by
  rcases symbolic_result hr with ⟨b,rfl⟩ | rfl | ⟨_,_,_,_,_,rfl⟩ | ⟨x,y,d,e,_,rfl⟩
  · intro w hw; cases hw; trivial
  · intro w hw; cases hw
  · intro w hw; obtain ⟨q,_,rfl⟩ := radicalStep_value hw; exact make_flat _ _
  · intro w hw
    rcases algebraic_result op x y d e with h | h | ⟨a,_,h⟩ <;>
      rw [h] at hw <;> cases hw
    exact make_flat _ _

theorem primitiveFlat_flat (δ : Precision) : ∀ op vs v, Op.apply δ op vs = some (.ok v) → v.Flat := by
  intro op vs v h
  have key : ∀ r, Op.apply δ op vs = some r → Res.Flat r := by
    intro r hr
    unfold Op.apply at hr
    split at hr
    all_goals try exact symbolic_flat hr
    all_goals try (split_ifs at hr)
    all_goals first
      | (simp only [Option.some.injEq] at hr; rw [← hr]
         first
           | exact exact_flat _ _ _
           | exact divided_flat _ _ _ _
           | exact stepped_flat _ _ _ _ _
           | exact squareRoot_flat _
           | exact approximate_flat _ _ _ _ _
           | exact holds_flat _
           | exact ok_flat _ (make_flat _ _)
           | exact ok_flat _ trivial)
      | (simp at hr; done)
      | exact powered_flat hr
  exact key _ h v rfl

theorem mapM_view_forall2 {vs : List Value} {ws : List (Sc × Dimension)}
    (h : vs.mapM view = some ws) : List.Forall₂ (fun x w => view x = some w) vs ws := by
  induction vs generalizing ws with
  | nil => simp at h; subst h; exact List.Forall₂.nil
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    cases hx : view x with
    | none => simp [hx] at h
    | some w =>
      cases hr : xs.mapM view with
      | none => simp [hx, hr] at h
      | some ws' =>
        simp [hx, hr] at h
        subst h
        exact List.Forall₂.cons hx (ih hr)

theorem fits_of_view_num {x : Value} {q : ℚ} {d : Dimension} (hv : view x = some (.num q, d))
    (hx : ∃ E, x.OfElem E) : Fits q := by
  obtain ⟨E, hE⟩ := hx
  cases x <;> simp [view] at hv
  case num q' =>
    obtain ⟨rfl, -⟩ := hv
    cases E <;> simp [Value.OfElem] at hE; exact hE
  case amt q' m =>
    cases m <;> simp at hv
    obtain ⟨rfl, -⟩ := hv
    cases E <;> simp [Value.OfElem] at hE
    exact hE.2

theorem fits_of_view_ratio {x : Value} {q : ℚ} {d : Dimension}
    (hv : view x = some (.ratio q, d)) (hx : ∃ E, x.OfElem E) : Fits q := by
  obtain ⟨E, hE⟩ := hx
  cases x <;> simp [view] at hv
  case amt q' m =>
    cases m <;> simp at hv
    obtain ⟨rfl, -⟩ := hv
    cases E <;> simp [Value.OfElem] at hE
    exact hE.2

theorem length_of_view_text {x : Value} {s : List Nat} {d : Dimension}
    (hv : view x = some (.text s, d)) (hx : ∃ E, x.OfElem E) : s.length < 2 ^ bits := by
  obtain ⟨E, hE⟩ := hx
  cases x with
  | text s' =>
    simp [view] at hv
    obtain ⟨rfl, -⟩ := hv
    cases E <;> simp [Value.OfElem] at hE
    exact hE.1
  | amt q m => cases m <;> simp [view] at hv
  | _ => simp [view] at hv

theorem powered_typed {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ} {r : Res}
    (h : powered δ a d n = some r) : ∀ v, r = .ok v → ∃ E, v.OfElem E := by
  unfold powered at h
  split_ifs at h <;> first
    | (cases h; intro v hv; exact ⟨_, approximate_num_ok hv⟩)
    | (cases h; intro v hv; cases hv)
    | (cases h; intro v hv; exact ⟨_, exact_num_ok hv⟩)

theorem single_view {vs : List Value} {w : Sc × Dimension} (h : vs.mapM view = some [w]) :
    ∃ x, vs = [x] ∧ view x = some w := by
  have := mapM_view_forall2 h
  cases this with
  | cons hx hr =>
    cases hr with
    | nil => exact ⟨_, rfl, hx⟩

/-- A primitive applied to typed operands gives a typed value. -/
theorem primitiveTyped (δ : Precision) : ∀ op vs v, (∀ x ∈ vs, ∃ E, x.OfElem E) →
    Op.apply δ op vs = some (.ok v) → ∃ E, v.OfElem E := by
  intro op vs v hops h
  unfold Op.apply at h
  split at h
  all_goals try (
    rcases symbolic_result h with ⟨b,hb⟩ | hb | ⟨_,_,_,_,_,hb⟩ | ⟨_,_,_,_,_,hb⟩
    · cases hb; exact ⟨.boolean,trivial⟩
    · cases hb
    · exact ⟨_, radicalStep_ok hb.symm⟩
    · exact ⟨_, algebraic_ok hb.symm⟩)
  all_goals try (split_ifs at h)
  all_goals first
    | (simp only [Option.some.injEq] at h
       first
         | exact ⟨_, exact_num_ok h⟩
         | exact ⟨_, exact_ratio_ok h⟩
         | exact ⟨_, divided_num_ok h⟩
         | exact ⟨_, divided_ratio_ok h⟩
         | exact ⟨_, stepped_num_ok h⟩
         | exact ⟨_, stepped_ratio_ok h⟩
         | exact ⟨_, approximate_num_ok h⟩
         | exact ⟨_, approximate_ratio_ok h⟩
         | exact ⟨_, holds_ok h⟩)
    | (simp at h; done)
    | exact powered_typed h v rfl
    | (simp only [Option.some.injEq] at h
       refine ⟨_, squareRoot_num_ok ?_ h⟩
       obtain ⟨x, rfl, hx⟩ := single_view ‹List.mapM view vs = _›
       exact fits_of_view_num hx (hops x (by simp)))
    | (simp only [Option.some.injEq, Except.ok.injEq] at h
       subst h
       obtain ⟨x, rfl, hx⟩ := single_view ‹List.mapM view vs = _›
       first
         | (exact ⟨_, make_num_ok (fits_abs (fits_of_view_num hx (hops x (by simp))))⟩)
         | (refine ⟨.measure .ratio, ?_⟩
            have := fits_of_view_ratio hx (hops x (by simp))
            simp [make, Value.OfElem, fits_abs this]
            done)
         | (refine ⟨.boolean, ?_⟩
            simp [Value.OfElem]
            done)
         | (refine ⟨.number, ?_⟩
            have := fits_of_view_ratio hx (hops x (by simp))
            simp [Value.OfElem, this])
         | (refine ⟨.measure .ratio, ?_⟩
            have := fits_of_view_num hx (hops x (by simp))
            simp [Value.OfElem, this])
         | (refine ⟨.number, ?_⟩
            have := length_of_view_text hx (hops x (by simp))
            simpa [Value.OfElem] using fits_natCast _ this))

theorem primitiveFlat (δ : Precision) : PrimitiveFlat δ :=
  ⟨primitiveFlat_flat δ, primitiveTyped δ⟩

end Lemma.Ir
