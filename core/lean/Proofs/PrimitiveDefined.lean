module

public import Proofs.PrimitiveSound

/-! Theorem 8, the rest of the primitive contract (`CORE.md` 8.1 to 8.3): the violations a primitive
gives, the ranges, the ordering, and the definition of every operator of the table. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Soundness: the violations and the ranges -/

theorem primitiveRequirements : PrimitiveRequirements := by
  intro cause op vs
  cases cause <;> simp [Cause.requirement]

/-- A scalar value: a boolean, a number, an amount or a text. -/
def Value.IsScalar : Value → Prop
  | .bool _ => True
  | .num _ => True
  | .amt _ _ => True
  | .text _ => True
  | _ => False

theorem make_scalar (k : Sc) (d : Dimension) : (make k d).IsScalar := by
  cases k <;> simp only [make] <;> (try split_ifs) <;> trivial

theorem exact_scalar (k : ℚ → Sc) (d : Dimension) (q : ℚ) :
    ∀ v, exact k d q = .ok v → v.IsScalar := by
  intro v hv
  by_cases hf : Fits q
  · simp [exact, hf] at hv; subst hv; exact make_scalar _ _
  · simp [exact, hf] at hv

theorem divided_scalar (k : ℚ → Sc) (d : Dimension) (q x : ℚ) :
    ∀ v, divided k d q x = .ok v → v.IsScalar := by
  intro v hv
  by_cases hx : x = 0
  · simp [divided, hx] at hv
  · simp [divided, hx] at hv; exact exact_scalar k d q v hv

theorem stepped_scalar (k : ℚ → Sc) (d : Dimension) (rd : ℚ → Int) (q s : ℚ) :
    ∀ v, stepped k d rd q s = .ok v → v.IsScalar := by
  intro v hv
  by_cases hs : 0 < s
  · simp [stepped, hs] at hv; exact exact_scalar k d _ v hv
  · simp [stepped, hs] at hv

theorem approximate_scalar (δ : Precision) (k : ℚ → Sc) (op : Op) (x y : ℚ) :
    ∀ v, approximate δ k op x y = .ok v → v.IsScalar := by
  intro v hv
  unfold approximate at hv
  split_ifs at hv <;> first
    | (simp at hv; done)
    | exact exact_scalar k 0 _ v hv

theorem primitiveScalar (δ : Precision) :
    ∀ op vs v, Op.apply δ op vs = some (.ok v) → v.IsScalar := by
  intro op vs v h
  have key : ∀ r, Op.apply δ op vs = some r → ∀ v, r = .ok v → v.IsScalar := by
    intro r hr
    unfold Op.apply at hr
    split at hr
    all_goals try (split_ifs at hr)
    all_goals first
      | (simp only [Option.some.injEq] at hr; rw [← hr]
         first
           | exact exact_scalar _ _ _
           | exact divided_scalar _ _ _ _
           | exact stepped_scalar _ _ _ _ _
           | exact approximate_scalar _ _ _ _ _
           | (intro w hw; simp only [holds, Except.ok.injEq] at hw; subst hw; trivial)
           | (intro w hw; cases hw; exact make_scalar _ _))
      | (simp at hr; done)
      | (unfold powered at hr
         split_ifs at hr <;> first
           | (cases hr; exact approximate_scalar _ _ _ _ _)
           | (cases hr; intro v hv; cases hv)
           | (cases hr; exact exact_scalar _ _ _))
  exact key _ h v rfl

theorem primitiveRanges (δ : Precision) : PrimitiveRanges δ := by
  intro op vs v h lo hi hv
  have := primitiveScalar δ op vs v h
  subst hv
  exact this.elim


/-! ## Soundness: the ordering is a total preorder -/

theorem textCmp_self (a : List Nat) : compare a a = .eq := by
  induction a with
  | nil => exact List.compareLex_nil_nil
  | cons x xs ih =>
    show List.compareLex compare (x :: xs) (x :: xs) = _
    rw [List.compareLex_cons_cons]
    have : compare x x = .eq := compare_eq_iff_eq.mpr rfl
    rw [this]; exact ih

theorem textCmp_swap (a b : List Nat) : compare a b = (compare b a).swap := by
  induction a generalizing b with
  | nil => 
    cases b with
    | nil => rw [show compare ([] : List Nat) [] = .eq from List.compareLex_nil_nil]; rfl
    | cons y ys => 
      rw [show compare ([] : List Nat) (y :: ys) = .lt from List.compareLex_nil_cons,
        show compare (y :: ys) ([] : List Nat) = .gt from List.compareLex_cons_nil]; rfl
  | cons x xs ih =>
    cases b with
    | nil => 
      rw [show compare ([] : List Nat) (x :: xs) = .lt from List.compareLex_nil_cons,
        show compare (x :: xs) ([] : List Nat) = .gt from List.compareLex_cons_nil]; rfl
    | cons y ys =>
      show List.compareLex compare (x :: xs) (y :: ys) = (List.compareLex compare (y :: ys) (x :: xs)).swap
      rw [List.compareLex_cons_cons, List.compareLex_cons_cons, Ordering.swap_then]
      have h1 : compare x y = (compare y x).swap := by
        rcases lt_trichotomy x y with h | h | h
        · simp [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]
        · subst h; simp
        · simp [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]
      rw [h1]; exact congrArg _ (ih ys)

theorem textCmp_trans (a b c : List Nat) (h1 : compare a b ≠ .gt) (h2 : compare b c ≠ .gt) :
    compare a c ≠ .gt := by
  induction a generalizing b c with
  | nil =>
    cases c with
    | nil => rw [show compare ([] : List Nat) [] = .eq from List.compareLex_nil_nil]; simp
    | cons z zs => rw [show compare ([] : List Nat) (z :: zs) = .lt from List.compareLex_nil_cons]; simp
  | cons x xs ih =>
    cases b with
    | nil => rw [show compare (x :: xs) ([] : List Nat) = .gt from List.compareLex_cons_nil] at h1; exact absurd rfl h1
    | cons y ys =>
      cases c with
      | nil => rw [show compare (y :: ys) ([] : List Nat) = .gt from List.compareLex_cons_nil] at h2; exact absurd rfl h2
      | cons z zs =>
        have e : ∀ (p q : List Nat) (u v : Nat), compare (u :: p) (v :: q) = (compare u v).then (compare p q) :=
          fun p q u v => List.compareLex_cons_cons
        rw [e] at h1 h2 ⊢
        have hxy : x ≤ y := by
          by_contra hc; push Not at hc
          exact h1 (by simp [compare_gt_iff_gt.mpr hc])
        have hyz : y ≤ z := by
          by_contra hc; push Not at hc
          exact h2 (by simp [compare_gt_iff_gt.mpr hc])
        rcases lt_or_eq_of_le (hxy.trans hyz) with h | h
        · simp [compare_lt_iff_lt.mpr h]
        · have hxy' : x = y := le_antisymm hxy (h ▸ hyz)
          subst hxy'
          subst h
          have e1 : compare x x = .eq := compare_eq_iff_eq.mpr rfl
          rw [e1] at h1 h2 ⊢
          exact ih ys zs h1 h2

theorem linCmp_swap {α : Type} [LinearOrder α] (a b : α) : compare a b = (compare b a).swap := by
  rcases lt_trichotomy a b with h | h | h
  · simp [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]
  · subst h; simp
  · simp [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]

theorem linCmp_trans {α : Type} [LinearOrder α] (a b c : α) (h1 : compare a b ≠ .gt)
    (h2 : compare b c ≠ .gt) : compare a c ≠ .gt := by
  have hab : a ≤ b := by
    by_contra hc; push Not at hc; exact h1 (compare_gt_iff_gt.mpr hc)
  have hbc : b ≤ c := by
    by_contra hc; push Not at hc; exact h2 (compare_gt_iff_gt.mpr hc)
  intro h
  exact absurd (hab.trans hbc) (not_le.mpr (compare_gt_iff_gt.mp h))

theorem boolCmp_swap (a b : Bool) : compare a b = (compare b a).swap := by
  cases a <;> cases b <;> rfl

theorem Sc.cmp_self (x : Sc) : x.cmp x = some .eq := by
  cases x with
  | num q => simp [Sc.cmp]
  | ratio q => simp [Sc.cmp]
  | bool b => cases b <;> simp [Sc.cmp, compare]
  | text s => simp [Sc.cmp]

theorem Sc.cmp_swap {x y : Sc} {o : Ordering} (h : x.cmp y = some o) : y.cmp x = some o.swap := by
  cases x <;> cases y <;> simp only [Sc.cmp, Option.some.injEq, reduceCtorEq] at h ⊢ <;> subst h
  · exact boolCmp_swap _ _
  · exact linCmp_swap _ _
  · exact linCmp_swap _ _
  · exact textCmp_swap _ _

theorem Ordering.le_iff {o : Ordering} : (o = .lt ∨ o = .eq) ↔ o ≠ .gt := by
  cases o <;> simp

theorem Sc.cmp_trans {x y z : Sc} (h1 : x.cmp y = some .lt ∨ x.cmp y = some .eq)
    (h2 : y.cmp z = some .lt ∨ y.cmp z = some .eq) :
    x.cmp z = some .lt ∨ x.cmp z = some .eq := by
  cases x <;> cases y <;> cases z <;>
    simp only [Sc.cmp, Option.some.injEq, reduceCtorEq, or_false] at h1 h2 ⊢
  all_goals first
    | (rw [Ordering.le_iff] at h1 h2 ⊢; exact linCmp_trans _ _ _ h1 h2)
    | (rw [Ordering.le_iff] at h1 h2 ⊢; exact textCmp_trans _ _ _ h1 h2)

/-- Two values of a kind that has an order read as two scalars that compare. -/
theorem scs {E : Elem} (hE : E.HasOrder) {a b : Value} (ha : a.OfElem E) (hb : b.OfElem E) :
    ∃ s t o, scOf a = some s ∧ scOf b = some t ∧ s.cmp t = some o := by
  rcases hE with hE | rfl | rfl
  · cases E with
    | number =>
      obtain ⟨p, rfl, _⟩ := ofElem_number.mp ha
      obtain ⟨q, rfl, _⟩ := ofElem_number.mp hb
      exact ⟨.num p, .num q,compare p q, by simp [scOf, view], by simp [scOf, view], by simp [Sc.cmp]⟩
    | measure m =>
      obtain ⟨p, rfl, _⟩ := ofElem_measure.mp ha
      obtain ⟨q, rfl, _⟩ := ofElem_measure.mp hb
      cases m with
      | ratio => exact ⟨.ratio p, .ratio q,compare p q, by simp [scOf, view], by simp [scOf, view], by simp [Sc.cmp]⟩
      | dimension d => exact ⟨.num p, .num q,compare p q, by simp [scOf, view], by simp [scOf, view], by simp [Sc.cmp]⟩
    | _ => exact hE.elim
  · obtain ⟨p, rfl⟩ := ofElem_boolean.mp ha
    obtain ⟨q, rfl⟩ := ofElem_boolean.mp hb
    exact ⟨.bool p, .bool q,compare p q, by simp [scOf, view], by simp [scOf, view], by simp [Sc.cmp]⟩
  · obtain ⟨p, rfl, _⟩ := ofElem_text.mp ha
    obtain ⟨q, rfl, _⟩ := ofElem_text.mp hb
    exact ⟨.text p, .text q,compare p q, by simp [scOf, view], by simp [scOf, view], by simp [Sc.cmp]⟩

theorem orderingIsTotalPreorder : OrderingIsTotalPreorder := by
  intro E hE
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, t, o, hs, ht, _⟩ := scs hE ha ha
    rw [hs] at ht
    cases ht
    simp [opCmp, hs, Sc.cmp_self]
  · intro a b ha hb
    obtain ⟨s, t, o, hs, ht, ho⟩ := scs hE ha hb
    exact ⟨o, by simp [opCmp, hs, ht, ho], by simp [opCmp, hs, ht, Sc.cmp_swap ho]⟩
  · intro a b c ha hb hc h1 h2
    obtain ⟨s, t, o, hs, ht, ho⟩ := scs hE ha hb
    obtain ⟨t', u, o', ht', hu, ho'⟩ := scs hE hb hc
    rw [ht] at ht'
    cases ht'
    simp only [opCmp, hs, ht, hu] at h1 h2 ⊢
    exact Sc.cmp_trans h1 h2

/-! ## Definition -/

theorem view_make_num (a : ℚ) (d : Dimension) : view (make (.num a) d) = some (.num a, d) := by
  by_cases hd : d = 0
  · subst hd; simp [make, view]
  · simp [make, hd, view]

theorem view_ratio (a : ℚ) : view (.amt a .ratio) = some (.ratio a, 0) := rfl

theorem view_num (a : ℚ) : view (.num a) = some (.num a, 0) := rfl

theorem exactResult (k : ℚ → Sc) (d : Dimension) (q : ℚ) : ExactResult k d q (exact k d q) := by
  unfold ExactResult exact
  exact ⟨fun h => by simp [h], fun h => by simp [h]⟩

theorem dividedResult (k : ℚ → Sc) (d : Dimension) (q x : ℚ) :
    DividedResult k d q x (divided k d q x) := by
  unfold DividedResult divided
  exact ⟨fun h => by simp [h], fun h => by simpa [h] using exactResult k d q⟩

theorem simpleOperatorsDefined (δ : Precision) : SimpleOperatorsDefined δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a d; simp [Op.apply, view_make_num]
  · intro a; simp [Op.apply, view, make]
  · intro b; simp [Op.apply, view]
  · intro q; simp [Op.apply, view]
  · intro q; simp [Op.apply, view]
  · intro s; simp [Op.apply, view]

theorem cmp_lt_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .lt) ↔ p < q := by
  simpa using compare_lt_iff_lt

theorem cmp_le_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .lt ∨ some (compare p q) = some .eq) ↔ p ≤ q := by
  simp only [Option.some.injEq]
  rw [Ordering.le_iff]
  constructor
  · intro h; by_contra hc; exact h (compare_gt_iff_gt.mpr (not_le.mp hc))
  · intro h hc; exact absurd h (not_le.mpr (compare_gt_iff_gt.mp hc))

theorem cmp_gt_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .gt) ↔ q < p := by
  simpa using compare_gt_iff_gt

theorem cmp_ge_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .gt ∨ some (compare p q) = some .eq) ↔ q ≤ p := by
  rw [← cmp_le_iff q p]
  have h := linCmp_swap p q
  rw [h]
  cases compare q p <;> simp

theorem decide_congr' {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q :=
  decide_eq_decide.mpr h

theorem comparisonsDefined (δ : Precision) : ComparisonsDefined δ := by
  intro E x y hx hy
  have hord : ∀ (p q : ℚ) (k : ℚ → Sc) (d : Dimension) (X Y : Value),
      view X = some (k p, d) → view Y = some (k q, d) →
      (k = .num ∨ k = .ratio) →
      (Op.apply δ .lt [X, Y] = some (.ok (.bool (decide (p < q))))) ∧
      (Op.apply δ .le [X, Y] = some (.ok (.bool (decide (p ≤ q))))) ∧
      (Op.apply δ .gt [X, Y] = some (.ok (.bool (decide (q < p))))) ∧
      (Op.apply δ .ge [X, Y] = some (.ok (.bool (decide (q ≤ p))))) ∧
      opCmp X Y = some (compare p q) := by
    intro p q k d X Y hX hY hk
    rcases hk with rfl | rfl <;>
      simp [Op.apply, hX, hY, opCmp, scOf, holds, Sc.cmp]
  have hfin : ∀ (p q : ℚ) (k : ℚ → Sc) (d : Dimension) (X Y : Value), view X = some (k p, d) →
      view Y = some (k q, d) → (k = .num ∨ k = .ratio) →
      Op.apply δ .lt [X, Y] = some (.ok (.bool (decide (opCmp X Y = some .lt)))) ∧
      Op.apply δ .le [X, Y] = some (.ok (.bool (decide (opCmp X Y = some .lt ∨ opCmp X Y = some .eq)))) ∧
      Op.apply δ .gt [X, Y] = some (.ok (.bool (decide (opCmp X Y = some .gt)))) ∧
      Op.apply δ .ge [X, Y] = some (.ok (.bool (decide (opCmp X Y = some .gt ∨ opCmp X Y = some .eq)))) := by
    intro p q k d X Y hX hY hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := hord p q k d X Y hX hY hk
    rw [h5, decide_congr' (cmp_lt_iff p q), decide_congr' (cmp_le_iff p q),
      decide_congr' (cmp_gt_iff p q), decide_congr' (cmp_ge_iff p q)]
    exact ⟨h1, h2, h3, h4⟩
  constructor
  · intro hE
    cases E with
    | number =>
      obtain ⟨p, rfl, _⟩ := ofElem_number.mp hx
      obtain ⟨q, rfl, _⟩ := ofElem_number.mp hy
      exact hfin p q .num 0 _ _ (by simp [view]) (by simp [view]) (Or.inl rfl)
    | measure m =>
      obtain ⟨p, rfl, _⟩ := ofElem_measure.mp hx
      obtain ⟨q, rfl, _⟩ := ofElem_measure.mp hy
      cases m with
      | ratio => exact hfin p q .ratio 0 _ _ (by simp [view]) (by simp [view]) (Or.inr rfl)
      | dimension d => exact hfin p q .num d _ _ (by simp [view]) (by simp [view]) (Or.inl rfl)
    | _ => exact hE.elim
  · intro hE
    rcases hE with hE | rfl | rfl
    · cases E with
      | number =>
        obtain ⟨p, rfl, _⟩ := ofElem_number.mp hx
        obtain ⟨q, rfl, _⟩ := ofElem_number.mp hy
        simp [Op.apply, view, holds]
      | measure m =>
        obtain ⟨p, rfl, _⟩ := ofElem_measure.mp hx
        obtain ⟨q, rfl, _⟩ := ofElem_measure.mp hy
        cases m <;> simp [Op.apply, view, holds]
      | _ => exact hE.elim
    · obtain ⟨p, rfl⟩ := ofElem_boolean.mp hx
      obtain ⟨q, rfl⟩ := ofElem_boolean.mp hy
      simp [Op.apply, view, holds]
    · obtain ⟨p, rfl, _⟩ := ofElem_text.mp hx
      obtain ⟨q, rfl, _⟩ := ofElem_text.mp hy
      simp [Op.apply, view, holds]

theorem realPower_int (a n : ℚ) (hn : n.den = 1) : realPower a n = ((a ^ n.num : ℚ) : ℝ) := by
  have h1 : ((n : ℚ) : ℝ) = ((n.num : ℤ) : ℝ) := by
    rw [← Rat.intCast_num_of_den_eq_one hn]; simp
  unfold realPower
  rw [h1, Real.rpow_intCast]
  push_cast
  split_ifs with ha
  · rw [← mul_zpow, abs_of_neg (by exact_mod_cast ha)]
    simp
  · rw [Real.rpow_intCast]

theorem approximate_pow_int (δ : Precision) (k : ℚ → Sc) (a n : ℚ) (hn : n.den = 1) :
    (a = 0 ∧ n < 0 → approximate δ k .pow a n = .error .divisionByZero) ∧
    (¬ (a = 0 ∧ n < 0) → approximate δ k .pow a n = exact k 0 (a ^ n.num)) := by
  refine ⟨fun h => by simp [approximate, h], fun h => ?_⟩
  have hdom : InDomain .pow a n := by simp [InDomain, hn]
  have hreal : realOf .pow a n = ((a ^ n.num : ℚ) : ℝ) := by
    simpa [realOf] using realPower_int a n hn
  have hex : ∃ q : ℚ, (q : ℝ) = realOf .pow a n := ⟨a ^ n.num, hreal.symm⟩
  have hch : hex.choose = a ^ n.num := by
    have h2 : ((hex.choose : ℚ) : ℝ) = ((a ^ n.num : ℚ) : ℝ) := hex.choose_spec.trans hreal
    exact_mod_cast h2
  simp [approximate, h, hdom, hex, hch]

theorem approximate_pow_result (δ : Precision) (k : ℚ → Sc) (a n : ℚ) (hn : n.den = 1) :
    (a = 0 ∧ n < 0 → approximate δ k .pow a n = .error .divisionByZero) ∧
    (¬ (a = 0 ∧ n < 0) → ExactResult k 0 (a ^ n.num) (approximate δ k .pow a n)) := by
  obtain ⟨h1, h2⟩ := approximate_pow_int δ k a n hn
  exact ⟨h1, fun h => by rw [h2 h]; exact exactResult _ _ _⟩

theorem powered_int (δ : Precision) (a : ℚ) (d : Dimension) (n : ℚ) (hn : n.den = 1) :
    ∃ r, powered δ a d n = some r ∧ (a = 0 ∧ n < 0 → r = .error .divisionByZero) ∧
      (¬ (a = 0 ∧ n < 0) → ExactResult .num (n.num • d) (a ^ n.num) r) := by
  by_cases hd : d = 0
  · subst hd
    obtain ⟨h1, h2⟩ := approximate_pow_result δ .num a n hn
    exact ⟨_, by simp [powered], h1, fun h => by simpa using h2 h⟩
  · have hm : ∃ m : Int, (m : ℚ) = n := ⟨n.num, Rat.intCast_num_of_den_eq_one hn⟩
    have hc : hm.choose = n.num := by
      have h2 : ((hm.choose : ℤ) : ℚ) = ((n.num : ℤ) : ℚ) :=
        hm.choose_spec.trans (Rat.intCast_num_of_den_eq_one hn).symm
      exact_mod_cast h2
    by_cases hz : a = 0 ∧ n < 0
    · have hneg : a = 0 ∧ hm.choose < 0 := by
        refine ⟨hz.1, ?_⟩
        have := hm.choose_spec
        rw [← this] at hz
        exact_mod_cast hz.2
      exact ⟨_, by simp [powered, hd, hm, hneg], fun _ => rfl, fun h => absurd hz h⟩
    · refine ⟨exact .num (n.num • d) (a ^ n.num), ?_, fun h => absurd h hz,
        fun _ => exactResult _ _ _⟩
      simp [powered, hd, hm, hc]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hz

/-! ### The rounding -/

theorem roundsTo_floor (x : ℚ) (n : ℤ) : Op.RoundsTo .floor x n ↔ n = ⌊x⌋ := by
  simp only [Op.RoundsTo]
  rw [eq_comm, Int.floor_eq_iff]

theorem roundsTo_ceil (x : ℚ) (n : ℤ) : Op.RoundsTo .ceil x n ↔ n = ⌈x⌉ := by
  simp only [Op.RoundsTo]
  rw [eq_comm, Int.ceil_eq_iff]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem roundsTo_round_nearest (x : ℚ) : Op.RoundsTo .round x (nearest x) := by
  unfold nearest
  split_ifs with hx
  · have h1 := Int.floor_le (x + 1 / 2)
    have h2 := Int.lt_floor_add_one (x + 1 / 2)
    by_cases h : x - (⌊x + 1 / 2⌋ : ℤ) = -(1 / 2)
    · right
      refine ⟨by rw [h]; norm_num, ?_⟩
      have hn : (0 : ℚ) < (⌊x + 1 / 2⌋ : ℤ) := by linarith
      rw [abs_of_nonneg hx, abs_of_pos hn]
      linarith
    · left
      rw [abs_lt]
      constructor
      · exact lt_of_le_of_ne (by linarith) (Ne.symm h)
      · linarith
  · push Not at hx
    have h1 := Int.le_ceil (x - 1 / 2)
    have h2 := Int.ceil_lt_add_one (x - 1 / 2)
    by_cases h : x - (⌈x - 1 / 2⌉ : ℤ) = 1 / 2
    · right
      refine ⟨by rw [h]; norm_num, ?_⟩
      have hn : ((⌈x - 1 / 2⌉ : ℤ) : ℚ) < 0 := by linarith
      rw [abs_of_neg hx, abs_of_neg hn]
      linarith
    · left
      rw [abs_lt]
      constructor
      · linarith
      · exact lt_of_le_of_ne (by linarith) h

theorem round_unique_lt {x : ℚ} {n m : ℤ} (hn : Op.RoundsTo .round x n) (hm : Op.RoundsTo .round x m)
    (hlt : n < m) : False := by
  have hnm : (n : ℚ) + 1 ≤ m := by exact_mod_cast hlt
  simp only [Op.RoundsTo] at hn hm
  have hn' : |x - n| ≤ 1 / 2 := by rcases hn with h | ⟨h, _⟩ <;> [exact h.le; exact h.le]
  have hm' : |x - m| ≤ 1 / 2 := by rcases hm with h | ⟨h, _⟩ <;> [exact h.le; exact h.le]
  rw [abs_le] at hn' hm'
  have hx : x - n = 1 / 2 := by linarith [hn'.1, hn'.2, hm'.1, hm'.2]
  have hmn : (m : ℚ) = n + 1 := by linarith [hn'.1, hn'.2, hm'.1, hm'.2]
  rcases hn with h | ⟨_, hn2⟩
  · rw [hx] at h; norm_num at h
  rcases hm with h | ⟨_, hm2⟩
  · rw [hmn] at h; rw [show x - (n + 1) = -(1 / 2) by linarith] at h; norm_num at h
  rcases le_or_gt 0 (n : ℚ) with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ x)] at hn2
    linarith
  · have hn1 : (n : ℚ) + 1 ≤ 0 := by
      have h1 : n < 0 := by exact_mod_cast h0
      have h2 : n + 1 ≤ 0 := by omega
      exact_mod_cast h2
    rw [abs_of_neg (by linarith : x < 0), hmn, abs_of_nonpos (by linarith)] at hm2
    linarith

theorem roundsTo_round_iff (x : ℚ) (n : ℤ) : Op.RoundsTo .round x n ↔ n = nearest x := by
  constructor
  · intro h
    rcases lt_trichotomy n (nearest x) with hlt | heq | hgt
    · exact (round_unique_lt h (roundsTo_round_nearest x) hlt).elim
    · exact heq
    · exact (round_unique_lt (roundsTo_round_nearest x) h hgt).elim
  · rintro rfl; exact roundsTo_round_nearest x

theorem stepped_pos (k : ℚ → Sc) (d : Dimension) (rd : ℚ → Int) (q s : ℚ) (hs : 0 < s) :
    ExactResult k d (rd (q / s) * s) (stepped k d rd q s) := by
  simpa [stepped, hs] using exactResult k d (rd (q / s) * s)

theorem stepped_nonpos (k : ℚ → Sc) (d : Dimension) (rd : ℚ → Int) (q s : ℚ) (hs : s ≤ 0) :
    stepped k d rd q s = .error (.stepNotPositive (make (k s) d)) := by
  simp [stepped, not_lt.mpr hs]

theorem rounding_op (δ : Precision) (op : Op) (hop : op = .round ∨ op = .floor ∨ op = .ceil) :
    ∃ rd : ℚ → ℤ, (∀ x n, op.RoundsTo x n ↔ n = rd x) ∧
      (∀ a d, Op.apply δ op [make (.num a) d] = some (stepped .num d rd a 1)) ∧
      (∀ a, Op.apply δ op [.amt a .ratio] = some (stepped .ratio 0 rd a 1)) ∧
      (∀ a s d, Op.apply δ op [make (.num a) d, make (.num s) d] = some (stepped .num d rd a s)) ∧
      (∀ a s, Op.apply δ op [.amt a .ratio, .amt s .ratio] = some (stepped .ratio 0 rd a s)) := by
  rcases hop with rfl | rfl | rfl
  · exact ⟨nearest, roundsTo_round_iff, fun a d => by simp [Op.apply, view_make_num],
      fun a => by simp [Op.apply, view], fun a s d => by simp [Op.apply, view_make_num],
      fun a s => by simp [Op.apply, view]⟩
  · exact ⟨Int.floor, roundsTo_floor, fun a d => by simp [Op.apply, view_make_num],
      fun a => by simp [Op.apply, view], fun a s d => by simp [Op.apply, view_make_num],
      fun a s => by simp [Op.apply, view]⟩
  · exact ⟨Int.ceil, roundsTo_ceil, fun a d => by simp [Op.apply, view_make_num],
      fun a => by simp [Op.apply, view], fun a s d => by simp [Op.apply, view_make_num],
      fun a s => by simp [Op.apply, view]⟩

theorem roundingDefined (δ : Precision) : RoundingDefined δ := by
  intro op hop
  obtain ⟨rd, hrd, h1, h2, h3, h4⟩ := rounding_op δ op hop
  refine ⟨fun x => ⟨rd x, (hrd x _).mpr rfl, fun n hn => (hrd x n).mp hn⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a d n hn
    rw [hrd] at hn
    subst hn
    refine ⟨_, h1 a d, ?_⟩
    simpa using stepped_pos .num d rd a 1 one_pos
  · intro a n hn
    rw [hrd] at hn
    subst hn
    refine ⟨_, h2 a, ?_⟩
    simpa using stepped_pos .ratio 0 rd a 1 one_pos
  · intro a s d n hs hn
    rw [hrd] at hn
    subst hn
    exact ⟨_, h3 a s d, stepped_pos .num d rd a s hs⟩
  · intro a s n hs hn
    rw [hrd] at hn
    subst hn
    exact ⟨_, h4 a s, stepped_pos .ratio 0 rd a s hs⟩
  · intro a s d hs
    rw [h3, stepped_nonpos _ _ _ _ _ hs]
  · intro a s hs
    rw [h4, stepped_nonpos _ _ _ _ _ hs]
    simp [make]

/-! ### The approximate functions -/

theorem approximateDefined (δ : Precision) : ApproximateDefined δ := by
  intro k op x y
  refine ⟨fun h => by simp [approximate, h], fun hc hd => by simp [approximate, hc, hd], ?_⟩
  intro hc hd
  refine ⟨fun q hq => ?_, fun hno => ⟨fun hδ => ?_, fun hδ => ?_⟩⟩
  · have hex : ∃ q : ℚ, (q : ℝ) = realOf op x y := ⟨q, hq⟩
    have hch : hex.choose = q := by
      have h2 : ((hex.choose : ℚ) : ℝ) = (q : ℝ) := hex.choose_spec.trans hq.symm
      exact_mod_cast h2
    have : approximate δ k op x y = exact k 0 q := by
      simp [approximate, hc, hd, hex, hch]
    rw [this]
    exact exactResult _ _ _
  · have : approximate δ k op x y = exact k 0 (rounded (realOf op x y)) := by
      simp [approximate, hc, hd, hno, hδ]
    rw [this]
    exact exactResult _ _ _
  · simp [approximate, hc, hd, hno, hδ]

theorem roundedIsNearest : RoundedIsNearest := by
  intro f
  refine ⟨round (f * 10 ^ 28), ?_, ?_⟩
  · simp [rounded]
  · exact abs_sub_round (f * 10 ^ 28)

theorem exact_ne_precision (k : ℚ → Sc) (d : Dimension) (q : ℚ) :
    exact k d q ≠ .error .precisionNotEnough := by
  unfold exact
  split_ifs <;> simp

theorem precisionFailsOnlyNearHalves (δ : Precision) : PrecisionFailsOnlyNearHalves δ := by
  intro hF k op x y h
  by_contra hno
  push Not at hno
  by_cases hc : op = .pow ∧ x = 0 ∧ y < 0
  · simp [approximate, hc] at h
  by_cases hd : InDomain op x y
  · have hδ := hF op x y hd (fun ⟨m, hm⟩ => absurd hm (not_lt.mpr (hno.1 m))) hno.2
    by_cases hex : ∃ q : ℚ, (q : ℝ) = realOf op x y
    · simp only [approximate, hc, hd, hex, ite_false, dite_true] at h
      exact exact_ne_precision _ _ _ h
    · simp only [approximate, hc, hd, hex, hδ, ite_false, dite_false, ite_true] at h
      exact exact_ne_precision _ _ _ h
  · simp [approximate, hc, hd] at h

theorem arithmeticDefined (δ : Precision) : ArithmeticDefined δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b d; exact ⟨_, by simp [Op.apply, view_make_num], exactResult _ _ _⟩
  · intro a b d; exact ⟨_, by simp [Op.apply, view_make_num], exactResult _ _ _⟩
  · intro a b; exact ⟨_, by simp [Op.apply, view], exactResult _ _ _⟩
  · intro a b; exact ⟨_, by simp [Op.apply, view], exactResult _ _ _⟩
  · intro a b d e; exact ⟨_, by simp [Op.apply, view_make_num], exactResult _ _ _⟩
  · intro a b d; exact ⟨_, by simp [Op.apply, view_make_num, view_ratio], exactResult _ _ _⟩
  · intro a b d; exact ⟨_, by simp [Op.apply, view_make_num, view_ratio], exactResult _ _ _⟩
  · intro a b; exact ⟨_, by simp [Op.apply, view], exactResult _ _ _⟩
  · intro a b d e; exact ⟨_, by simp [Op.apply, view_make_num], dividedResult _ _ _ _⟩
  · intro a b d; exact ⟨_, by simp [Op.apply, view_make_num, view_ratio], dividedResult _ _ _ _⟩
  · intro a b; exact ⟨_, by simp [Op.apply, view], dividedResult _ _ _ _⟩
  · intro a b; exact ⟨_, by simp [Op.apply, view], dividedResult _ _ _ _⟩
  · intro a b; exact ⟨_, by simp [Op.apply, view], dividedResult _ _ _ _⟩
  · intro a n d hn
    obtain ⟨r, hr, h1, h2⟩ := powered_int δ a d n hn
    exact ⟨r, by simp [Op.apply, view_make_num, view_num, hr], h1, h2⟩
  · intro a n hn
    obtain ⟨h1, h2⟩ := approximate_pow_result δ .num a n hn
    exact ⟨_, by simp [Op.apply, view], h1, h2⟩
  · intro a n hn
    obtain ⟨h1, h2⟩ := approximate_pow_result δ .ratio a n hn
    exact ⟨_, by simp [Op.apply, view], h1, h2⟩
  · intro a n hn
    obtain ⟨h1, h2⟩ := approximate_pow_result δ .ratio a n hn
    exact ⟨_, by simp [Op.apply, view_ratio], h1, h2⟩
  · intro a n; simp [Op.apply, view, powered]
  · intro a n; simp [Op.apply, view]
  · intro a n; simp [Op.apply, view]
  · intro a n; simp [Op.apply, view]

end Lemma.Ir
