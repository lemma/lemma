module
public import Proofs.Math.NumericGraph

/-! Rational bounds from the fixed-point arithmetic of the extracted evaluator,
before discarding limbs for a decimal preview. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Proofs.Approximate

namespace Lemma.Ir.NumericGraph.Bounds

def logBounds (digits result : Nat) : Bounds :=
  ⟨((result : ℚ) - 2 ^ 35) / base ^ digits, ((result : ℚ) + 2 ^ 35) / base ^ digits⟩

def expBounds (result : Nat) : Bounds :=
  ⟨(result : ℚ) / base ^ 15, ((result : ℚ) + 2 ^ 25) / base ^ 15⟩

theorem logarithm {a b : math.naturals.Natural} {precision : Usize}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (hp : precision.val ≤ 4096) (h : Natural.value b ≤ Natural.value a) :
    math.enclosures.logarithm a b precision ⦃ r => LimbsWithin (precision.val + 4) r ∧
      (logBounds precision.val (Natural.value r)).enclose
        (Real.log ((Natural.value a : ℝ) / Natural.value b)) ⦄ := by
  obtain ⟨r,call,size,err⟩ := spec_imp_exists (logarithm_spec ha hb h0 hp h)
  rw [call,spec_ok]
  refine ⟨size,?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp err
  simp only [enclose,logBounds]
  push_cast
  rw [div_le_iff₀ (base_pow_pos _), le_div_iff₀ (base_pow_pos _)]
  constructor <;> linarith

theorem exponential {x : math.enclosures.Fraction} {l : ℕ} {size : Usize}
    (hx : Fraction.Ok l x) (hl : l ≤ 8000) (hs : size.val ≤ 1537)
    (h15 : Fraction.value x ≤ 2 ^ 16)
    (hexp : Real.exp (Fraction.value x) ≤ (base : ℝ) ^ size.val) :
    math.enclosures.exponential x size ⦃ r => LimbsWithin (size.val + 16) r ∧
      (expBounds (Natural.value r)).enclose (Real.exp (Fraction.value x)) ⦄ := by
  obtain ⟨r,call,count,err⟩ := spec_imp_exists (exponential_spec hx hl hs h15 hexp)
  rw [call,spec_ok]
  refine ⟨count,?_⟩
  simp only [enclose,expBounds]
  push_cast
  rw [div_le_iff₀ (base_pow_pos _),le_div_iff₀ (base_pow_pos _),mul_comm]
  exact ⟨err.le,err.near⟩

theorem log_order {a b digits : Nat} {x y : ℝ}
    (left : (logBounds digits a).enclose x) (right : (logBounds digits b).enclose y)
    (gap : x + 2 ^ 37 / (base : ℝ) ^ digits < y) :
    (logBounds digits a).order (logBounds digits b) = .ok .lt := by
  have separated : (logBounds digits a).upper < (logBounds digits b).lower := by
    apply (Rat.cast_lt (K := ℝ)).mp
    have low := left.1
    have high := right.2
    simp only [logBounds] at low high ⊢
    push_cast at low high ⊢
    have pos := base_pow_pos digits
    rw [div_le_iff₀ pos] at low
    rw [le_div_iff₀ pos] at high
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ pos] at gap
    rw [div_lt_div_iff_of_pos_right pos]
    linarith
  simp [order,separated]

/-- For positive x below y, (y - x) / y is a lower bound on their log gap.
At the precision already used by Core, this separates rates that would both
display as zero. -/
theorem log_order_of_ratio {a b : Nat} {x y : ℚ}
    (pos : 0 < x) (larger : x < y)
    (gap : (2 : ℚ) ^ 37 / base ^ 17 < 1 - x / y)
    (left : (logBounds 17 a).enclose (Real.log x))
    (right : (logBounds 17 b).enclose (Real.log y)) :
    (logBounds 17 a).order (logBounds 17 b) = .ok .lt := by
  have px : (0 : ℝ) < x := by exact_mod_cast pos
  have py : (0 : ℝ) < y := by exact_mod_cast pos.trans larger
  have diff := Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div px.ne' py.ne'] at diff
  have bound := (Rat.cast_lt (K := ℝ)).mpr gap
  push_cast at bound
  exact log_order left right (by linarith)

theorem zero_previews_ordered {a b : Nat}
    (left : (logBounds 17 a).enclose (Real.log ((1 + 1 / 10 ^ 31 : ℚ) : ℝ)))
    (right : (logBounds 17 b).enclose (Real.log ((1 + 1 / 10 ^ 30 : ℚ) : ℝ))) :
    Op.apply δRust .log [.num (1 + 1 / 10 ^ 31)] = some (.ok (.num 0)) ∧
    Op.apply δRust .log [.num (1 + 1 / 10 ^ 30)] = some (.ok (.num 0)) ∧
    (logBounds 17 a).order (logBounds 17 b) = .ok .lt := by
  refine ⟨Logarithm.preview_zero faithful_δRust (by norm_num) (by norm_num),
    Logarithm.preview_zero faithful_δRust (by norm_num) le_rfl,?_⟩
  exact log_order_of_ratio (by norm_num) (by norm_num) (by norm_num [base]) left right

/-- Exact rational scales may reverse the endpoints. -/
def scale (a : Bounds) (q : ℚ) : Bounds :=
  if q < 0 then ⟨a.upper * q, a.lower * q⟩ else ⟨a.lower * q, a.upper * q⟩

theorem scale_sound {a : Bounds} {x : ℝ} (h : a.enclose x) (q : ℚ) :
    (a.scale q).enclose (x * q) := by
  unfold scale
  split
  next neg =>
    have sign : (q : ℝ) ≤ 0 := by exact_mod_cast neg.le
    simp only [enclose,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_right h.2 sign,mul_le_mul_of_nonpos_right h.1 sign⟩
  next nonneg =>
    have sign : (0 : ℝ) ≤ q := by exact_mod_cast le_of_not_gt nonneg
    simp only [enclose,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_right h.1 sign,mul_le_mul_of_nonneg_right h.2 sign⟩

/-- Monotonicity transfers the two endpoint calculations to every point in
the input enclosure. The inner operation does not need a decimal preview. -/
theorem exp_between {a lo hi : Bounds} {x : ℝ} (h : a.enclose x)
    (lower : lo.enclose (Real.exp a.lower)) (upper : hi.enclose (Real.exp a.upper)) :
    (Bounds.mk lo.lower hi.upper).enclose (Real.exp x) :=
  ⟨lower.1.trans (Real.exp_le_exp.mpr h.1),(Real.exp_le_exp.mpr h.2).trans upper.2⟩

theorem scaled_log_preview {a lo hi : Bounds} {x : ℝ} {q : ℚ} {n : ℤ}
    (input : a.enclose (Real.log x))
    (lower : lo.enclose (Real.exp (a.scale q).lower))
    (upper : hi.enclose (Real.exp (a.scale q).upper))
    (cert : (Bounds.mk lo.lower hi.upper).certifies n) :
    rounded (Real.exp (Real.log x * q)) = (n : ℚ) / 10 ^ 28 :=
  preview (exp_between (scale_sound input q) lower upper) cert

/-- A directed integer decision is certified when both endpoints agree. -/
theorem floor_sound {a : Bounds} {x : ℝ} (h : a.enclose x)
    (same : ⌊a.lower⌋ = ⌊a.upper⌋) : ⌊x⌋ = ⌊a.lower⌋ := by
  have lower := Int.floor_le_floor h.1
  have upper := Int.floor_le_floor h.2
  norm_cast at lower upper
  exact le_antisymm (upper.trans_eq same.symm) lower

theorem ceil_sound {a : Bounds} {x : ℝ} (h : a.enclose x)
    (same : ⌈a.lower⌉ = ⌈a.upper⌉) : ⌈x⌉ = ⌈a.lower⌉ := by
  have lower := Int.ceil_le_ceil h.1
  have upper := Int.ceil_le_ceil h.2
  norm_cast at lower upper
  exact le_antisymm (upper.trans_eq same.symm) lower

/-- Explicit rounding uses ties away from zero, including for intervals
that cross zero. The decimal preview has a separate tie rule. -/
theorem nearest_sound {a : Bounds} {x : ℝ} (h : a.enclose x)
    (same : nearest a.lower = nearest a.upper) :
    (if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉) = nearest a.lower := by
  let f (z : ℝ) : ℤ := if 0 ≤ z then ⌊z + 1 / 2⌋ else ⌈z - 1 / 2⌉
  have mono : Monotone f := by
    intro u v le
    unfold f
    split <;> split
    · exact Int.floor_le_floor (by linarith)
    · linarith
    · exact le_trans (b := (0 : ℤ)) (Int.ceil_le.mpr (by push_cast; linarith))
        (Int.le_floor.mpr (by push_cast; linarith))
    · exact Int.ceil_le_ceil (by linarith)
  have rat (q : ℚ) : f q = nearest q := by
    unfold f nearest
    simp only [Rat.cast_nonneg]
    split
    · rw [show (q : ℝ) + 1 / 2 = ((q + 1 / 2 : ℚ) : ℝ) by push_cast; rfl]
      norm_cast
    · rw [show (q : ℝ) - 1 / 2 = ((q - 1 / 2 : ℚ) : ℝ) by push_cast; rfl]
      norm_cast
  have lower := mono h.1
  have upper := mono h.2
  rw [rat] at lower upper
  exact le_antisymm (upper.trans_eq same.symm) lower

theorem by_step {a : Bounds} {x : ℝ} (h : a.enclose x) {step : ℚ} (pos : 0 < step) :
    (Bounds.mk (a.lower / step) (a.upper / step)).enclose (x / step) := by
  have p : 0 < (step : ℝ) := by exact_mod_cast pos
  simp only [enclose,Rat.cast_div]
  exact ⟨div_le_div_of_nonneg_right h.1 p.le,div_le_div_of_nonneg_right h.2 p.le⟩

/-- Only the result of the explicit rounding operation may re-enter
arithmetic. Both rational endpoints must yield that same result. -/
theorem stepped_sound {a : Bounds} {x : ℝ} (h : a.enclose x) {step : ℚ} (pos : 0 < step)
    (r : ℚ → ℤ) (real : ℝ → ℤ)
    (cert : ∀ {b : Bounds} {y : ℝ}, b.enclose y → r b.lower = r b.upper → real y = r b.lower)
    (same : (r (a.lower / step) : ℚ) * step = r (a.upper / step) * step) :
    (real (x / step) : ℝ) * step = (((r (a.lower / step) : ℚ) * step : ℚ) : ℝ) := by
  have eq : r (a.lower / step) = r (a.upper / step) := by
    exact_mod_cast mul_right_cancel₀ pos.ne' same
  rw [cert (by_step h pos) eq]
  push_cast
  rfl

/-- A traversal toward a logarithm, accumulating exact rational factors.
Each edge goes to an earlier node, even when both operands share a leaf. -/
inductive ScaledLog (g : Graph) : Nat → ℚ → ℚ → ℚ → Prop
  | start {i j : Nat} {q t : ℚ}
      (node : g[i]? = some (.unary .log j)) (input : g[j]? = some (.fraction q)) :
      ScaledLog g i t q t
  | mul {i j k : Nat} {q r t z : ℚ}
      (node : g[i]? = some (.binary .mul j k)) (factor : g[k]? = some (.fraction r))
      (next : ScaledLog g j (t * r) q z) : ScaledLog g i t q z
  | mulLeft {i j k : Nat} {q r t z : ℚ}
      (node : g[i]? = some (.binary .mul k j)) (factor : g[k]? = some (.fraction r))
      (next : ScaledLog g j (t * r) q z) : ScaledLog g i t q z
  | div {i j k : Nat} {q r t z : ℚ}
      (node : g[i]? = some (.binary .div j k)) (factor : g[k]? = some (.fraction r))
      (next : ScaledLog g j (t / r) q z) : ScaledLog g i t q z

private theorem fraction_at {g : Graph} {xs : List ℝ} {i : Nat} {q : ℚ} (h : Denotes g xs)
    (pos : g[i]? = some (.fraction q)) : xs[i]? = some (q : ℝ) := by
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  rw [← h.length] at bound
  have val := h.hit pos
  simp only [Node.eval] at val
  split at val
  · exact val.symm
  · rw [List.getElem?_eq_getElem bound] at val
    contradiction

theorem ScaledLog.sound {g : Graph} {xs : List ℝ} {i : Nat} {q t z : ℚ}
    (path : ScaledLog g i t q z) (h : Denotes g xs) :
    0 < q ∧ ∃ x, xs[i]? = some x ∧ x * t = Real.log q * z := by
  induction path with
  | start node input =>
    obtain ⟨_,x,hx,pos,val,_⟩ := exp_log h node
    cases Option.some.inj (hx.symm.trans (fraction_at h input))
    exact ⟨by exact_mod_cast pos,_,val,rfl⟩
  | @mul i j k q r t z node factor _ ih =>
    obtain ⟨pos,x,atX,eq⟩ := ih
    refine ⟨pos,x * (r : ℝ),(h.hit node).symm.trans ?_,?_⟩
    · simp [Node.eval,atX,fraction_at h factor,binary]
    · rw [← eq,Rat.cast_mul]
      ring
  | @mulLeft i j k q r t z node factor _ ih =>
    obtain ⟨pos,x,atX,eq⟩ := ih
    refine ⟨pos,(r : ℝ) * x,(h.hit node).symm.trans ?_,?_⟩
    · simp [Node.eval,atX,fraction_at h factor,binary]
    · rw [← eq,Rat.cast_mul]
      ring
  | div node factor _ ih =>
    obtain ⟨pos,x,atX,eq⟩ := ih
    have val := h.hit node
    simp [Node.eval,atX,fraction_at h factor,binary] at val
    have bound := (List.getElem?_eq_some_iff.mp node).choose
    rw [← h.length] at bound
    rw [List.getElem?_eq_getElem bound] at val
    split at val
    · contradiction
    · refine ⟨pos,_,List.getElem?_eq_getElem bound,?_⟩
      rw [← Option.some.inj val,← eq,Rat.cast_div]
      ring

theorem ScaledLog.power {g : Graph} {xs : List ℝ} {i j : Nat} {q z : ℚ}
    (path : ScaledLog g j 1 q z) (h : Denotes g xs)
    (node : g[i]? = some (.unary .exp j)) :
    xs[i]? = some ((q : ℝ) ^ (z : ℝ)) := by
  obtain ⟨pos,x,atX,eq⟩ := path.sound h
  have positive : (0 : ℝ) < q := by exact_mod_cast pos
  simp only [Rat.cast_one,mul_one] at eq
  rw [← h.hit node,Real.rpow_def_of_pos positive]
  simp [Node.eval,atX,eq,unary]

/-- Comparison can strip a common exponential or logarithm. The graph
invariant supplies positivity for both logarithm arguments. -/
theorem common_unary {g : Graph} {xs : List ℝ} {i j a b : Nat} {op : Op}
    (h : Denotes g xs) (kind : op = .exp ∨ op = .log)
    (left : g[i]? = some (.unary op a)) (right : g[j]? = some (.unary op b)) :
    a < i ∧ b < j ∧ ∃ x y u v, xs[a]? = some x ∧ xs[b]? = some y ∧
      xs[i]? = some u ∧ xs[j]? = some v ∧ compare u v = compare x y := by
  refine ⟨h.earlier left (by simp [Node.children]),h.earlier right (by simp [Node.children]),?_⟩
  rcases kind with rfl | rfl
  · obtain ⟨_,x,hx,hu,_⟩ := log_exp h left
    obtain ⟨_,y,hy,hv,_⟩ := log_exp h right
    refine ⟨x,y,_,_,hx,hy,hu,hv,?_⟩
    rcases lt_trichotomy x y with lt | rfl | gt
    · rw [compare_lt_iff_lt.mpr lt,compare_lt_iff_lt.mpr (Real.exp_lt_exp.mpr lt)]
    · simp
    · rw [compare_gt_iff_gt.mpr gt,compare_gt_iff_gt.mpr (Real.exp_lt_exp.mpr gt)]
  · obtain ⟨_,x,hx,px,hu,_⟩ := exp_log h left
    obtain ⟨_,y,hy,py,hv,_⟩ := exp_log h right
    refine ⟨x,y,_,_,hx,hy,hu,hv,?_⟩
    rcases lt_trichotomy x y with lt | rfl | gt
    · rw [compare_lt_iff_lt.mpr lt,compare_lt_iff_lt.mpr ((Real.log_lt_log_iff px py).mpr lt)]
    · simp
    · rw [compare_gt_iff_gt.mpr gt,compare_gt_iff_gt.mpr ((Real.log_lt_log_iff py px).mpr gt)]

/-- A list count cannot be an integer if the largest integer below the upper
endpoint is strictly below the lower endpoint. This also covers negative counts. -/
theorem excludes_integer {a : Bounds} {x : ℝ} (h : a.enclose x)
    (gap : (⌊a.upper⌋ : ℚ) < a.lower) (n : ℤ) : x ≠ n := by
  rintro rfl
  have above := h.2
  have below := h.1
  norm_cast at above below
  exact (not_lt_of_ge ((Int.cast_le.mpr (Int.le_floor.mpr above)).trans' below)) gap

/-- An exact value can be taken from a singleton enclosure without using the preview. -/
theorem singleton_value {a : Bounds} {x : ℝ} (h : a.enclose x)
    (eq : a.lower = a.upper) : x = a.lower := by
  exact le_antisymm (eq.symm ▸ h.2) h.1

/-- A rational argument other than one gives an irrational logarithm.
Its sign follows from the argument even when the preview is zero. -/
theorem log_fraction {g : Graph} {xs : List ℝ} {i j : Nat} {q : ℚ} (h : Denotes g xs)
    (node : g[i]? = some (.unary .log j)) (arg : g[j]? = some (.fraction q))
    (hne : q ≠ 1) : ∃ x, xs[i]? = some x ∧ Irrational x ∧ compare x 0 = compare q 1 := by
  obtain ⟨_,x,hx,pos,val,_⟩ := exp_log h node
  rw [fraction_at h arg] at hx
  cases hx
  have positive : 0 < q := by exact_mod_cast pos
  refine ⟨_,val,irrational_log_rat q positive hne,?_⟩
  rcases lt_or_gt_of_ne hne with lt | gt
  · rw [compare_lt_iff_lt.mpr lt,compare_lt_iff_lt.mpr (Real.log_neg pos (by exact_mod_cast lt))]
  · rw [compare_gt_iff_gt.mpr gt,compare_gt_iff_gt.mpr (Real.log_pos (by exact_mod_cast gt))]

/-- Every exponential is positive. For a nonzero rational argument, a list
operation can reject an integer requirement without approximating the result. -/
theorem exp_fraction {g : Graph} {xs : List ℝ} {i j : Nat} {q : ℚ} (h : Denotes g xs)
    (node : g[i]? = some (.unary .exp j)) (arg : g[j]? = some (.fraction q))
    (hne : q ≠ 0) : ∃ x, xs[i]? = some x ∧ Irrational x ∧ 0 < x := by
  obtain ⟨_,x,hx,val,_⟩ := log_exp h node
  rw [fraction_at h arg] at hx
  cases hx
  exact ⟨_,val,irrational_exp_rat q hne,Real.exp_pos _⟩

/-- Comparison with an algebraic operand uses its exact order against both
rational endpoints. A single touching endpoint cannot establish equality. -/
theorem endpoint_order {a : Bounds} {x y : ℝ} (h : a.enclose x) {o : Ordering}
    (decision : (match compare (a.lower : ℝ) y, compare (a.upper : ℝ) y with
      | .gt, _ => some Ordering.gt
      | _, .lt => some Ordering.lt
      | .eq, .eq => some Ordering.eq
      | _, _ => none) = some o) :
    compare x y = o := by
  split at decision
  next greater =>
    cases decision
    exact compare_gt_iff_gt.mpr ((compare_gt_iff_gt.mp greater).trans_le h.1)
  next less _ =>
    cases decision
    exact compare_lt_iff_lt.mpr (h.2.trans_lt (compare_lt_iff_lt.mp less))
  next lo hi =>
    cases decision
    exact compare_eq_iff_eq.mpr (le_antisymm (h.2.trans_eq (compare_eq_iff_eq.mp hi))
      ((compare_eq_iff_eq.mp lo).symm.trans_le h.1))
  next => contradiction

/-- A positive threshold can be moved through an exponential even when
the exponential itself exceeds the preview budget. -/
theorem exp_threshold {a b : Bounds} {x : ℝ} {q : ℚ} (pos : 0 < q)
    (argument : a.enclose x) (threshold : b.enclose (Real.log q)) {o : Ordering}
    (decided : a.order b = .ok o) : compare (Real.exp x) (q : ℝ) = o := by
  have positive : 0 < (q : ℝ) := by exact_mod_cast pos
  rw [← order_sound argument threshold decided]
  conv_lhs => rhs; rw [← Real.exp_log positive]
  rcases lt_trichotomy x (Real.log q) with lt | eq | gt
  · rw [compare_lt_iff_lt.mpr lt,compare_lt_iff_lt.mpr (Real.exp_lt_exp.mpr lt)]
  · simp [eq]
  · rw [compare_gt_iff_gt.mpr gt,compare_gt_iff_gt.mpr (Real.exp_lt_exp.mpr gt)]

/-- A scalar key denotes a singleton, and a range key denotes a half-open interval.
The lower endpoint is an attainable candidate whenever the part is nonempty. -/
def keyHolds (k : ℝ × Option ℝ) (x : ℝ) : Prop :=
  k.1 ≤ x ∧ match k.2 with
    | none => x = k.1
    | some upper => x < upper

/-- All positions that read one unknown place must admit the same value.
Checking each pair, including each part against itself, is sufficient. -/
theorem shared_key (ks : List (ℝ × Option ℝ)) :
    (∃ x, ∀ k ∈ ks, keyHolds k x) ↔
      ∀ a ∈ ks, ∀ b ∈ ks, ∃ y, keyHolds a y ∧ keyHolds b y := by
  classical
  constructor
  · rintro ⟨x,h⟩ a ha b hb
    exact ⟨x,h a ha,h b hb⟩
  intro pairs
  by_cases ne : ks.toFinset.Nonempty
  · obtain ⟨b,hb,largest⟩ := ks.toFinset.exists_max_image Prod.fst ne
    refine ⟨b.1,?_⟩
    intro a ha
    have le := largest a (List.mem_toFinset.mpr ha)
    obtain ⟨y,ay,by'⟩ := pairs a ha b (List.mem_toFinset.mp hb)
    refine ⟨le,?_⟩
    have right := ay.2
    cases h : a.2 with
    | none =>
      rw [h] at right
      exact le_antisymm (by'.1.trans_eq right) le
    | some upper =>
      rw [h] at right
      exact by'.1.trans_lt right
  · exact ⟨0,fun k hk => (ne ⟨k,List.mem_toFinset.mpr hk⟩).elim⟩

theorem add_sound {a b : Bounds} {x y : ℝ} (ha : a.enclose x) (hb : b.enclose y) :
    enclose ⟨a.lower + b.lower, a.upper + b.upper⟩ (x + y) := by
  simpa [enclose] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem sub_sound {a b : Bounds} {x y : ℝ} (ha : a.enclose x) (hb : b.enclose y) :
    enclose ⟨a.lower - b.upper, a.upper - b.lower⟩ (x - y) := by
  simpa [enclose] using And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

private theorem between_products {a : Bounds} {l x u y : ℝ} (lo : l ≤ x) (hi : x ≤ u)
    (left : a.enclose (l * y)) (right : a.enclose (u * y)) : a.enclose (x * y) := by
  rcases le_total 0 y with pos | neg
  · exact ⟨left.1.trans (mul_le_mul_of_nonneg_right lo pos),
      (mul_le_mul_of_nonneg_right hi pos).trans right.2⟩
  · exact ⟨right.1.trans (mul_le_mul_of_nonpos_right hi neg),
      (mul_le_mul_of_nonpos_right lo neg).trans left.2⟩

/-- Testing the four endpoint products suffices for intervals of either sign,
including intervals that straddle zero. -/
theorem mul_sound {a b result : Bounds} {x y : ℝ} (ha : a.enclose x) (hb : b.enclose y)
    (corners : ∀ l ∈ [a.lower,a.upper], ∀ r ∈ [b.lower,b.upper],
      result.enclose ((l * r : ℚ) : ℝ)) : result.enclose (x * y) := by
  have side (l : ℚ) (hl : l ∈ [a.lower,a.upper]) : result.enclose (l * y) := by
    rw [mul_comm]
    apply between_products hb.1 hb.2
    · simpa only [Rat.cast_mul,mul_comm] using corners l hl b.lower (by simp)
    · simpa only [Rat.cast_mul,mul_comm] using corners l hl b.upper (by simp)
  exact between_products ha.1 ha.2 (side _ (by simp)) (side _ (by simp))

theorem reciprocal {b : Bounds} {y : ℝ} (hb : b.enclose y)
    (safe : 0 < b.lower ∨ b.upper < 0) :
    y ≠ 0 ∧ enclose ⟨b.upper⁻¹,b.lower⁻¹⟩ y⁻¹ := by
  simp only [enclose,Rat.cast_inv]
  rcases safe with pos | neg
  · have h : (0 : ℝ) < b.lower := by exact_mod_cast pos
    have py := h.trans_le hb.1
    exact ⟨py.ne',inv_anti₀ py hb.2,inv_anti₀ h hb.1⟩
  · have h : (b.upper : ℝ) < 0 := by exact_mod_cast neg
    have ny := hb.2.trans_lt h
    exact ⟨ny.ne,(inv_le_inv_of_neg h ny).mpr hb.2,
      (inv_le_inv_of_neg ny (hb.1.trans_lt ny)).mpr hb.1⟩

theorem div_sound {a b result : Bounds} {x y : ℝ} (ha : a.enclose x) (hb : b.enclose y)
    (safe : 0 < b.lower ∨ b.upper < 0)
    (corners : ∀ l ∈ [a.lower,a.upper], ∀ r ∈ [b.lower,b.upper],
      result.enclose ((l / r : ℚ) : ℝ)) : y ≠ 0 ∧ result.enclose (x / y) := by
  obtain ⟨ne,inv⟩ := reciprocal hb safe
  refine ⟨ne,?_⟩
  rw [div_eq_mul_inv]
  apply mul_sound ha inv
  intro l hl r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · simpa only [div_eq_mul_inv] using corners l hl b.upper (by simp)
  · simpa only [div_eq_mul_inv] using corners l hl b.lower (by simp)

theorem increasing {a lo hi : Bounds} {x : ℝ} {f : ℝ → ℝ} (h : a.enclose x)
    (mono : Monotone f) (left : lo.enclose (f a.lower)) (right : hi.enclose (f a.upper)) :
    enclose ⟨lo.lower,hi.upper⟩ (f x) :=
  ⟨left.1.trans (mono h.1),(mono h.2).trans right.2⟩

theorem acos_between {a lo hi : Bounds} {x : ℝ} (h : a.enclose x)
    (left : lo.enclose (Real.arccos a.lower)) (right : hi.enclose (Real.arccos a.upper)) :
    enclose ⟨hi.lower,lo.upper⟩ (Real.arccos x) :=
  ⟨right.1.trans (Real.antitone_arccos h.2),(Real.antitone_arccos h.1).trans left.2⟩

theorem log_between {a lo hi : Bounds} {x : ℝ} (h : a.enclose x) (pos : 0 < a.lower)
    (left : lo.enclose (Real.log a.lower)) (right : hi.enclose (Real.log a.upper)) :
    0 < x ∧ enclose ⟨lo.lower,hi.upper⟩ (Real.log x) := by
  have p : (0 : ℝ) < a.lower := by exact_mod_cast pos
  have px := p.trans_le h.1
  exact ⟨px,left.1.trans (Real.log_le_log p h.1),(Real.log_le_log px h.2).trans right.2⟩

/-- Sine and cosine stay within their value at the lower endpoint plus or minus
the width of the argument interval. Clipping to their codomain is sound. -/
theorem wave {a start : Bounds} {x : ℝ} (h : a.enclose x) {f : ℝ → ℝ}
    (kind : f = Real.sin ∨ f = Real.cos) (first : start.enclose (f a.lower)) :
    enclose ⟨max (-1) (start.lower - (a.upper - a.lower)),
             min 1 (start.upper + (a.upper - a.lower))⟩ (f x) := by
  have lip : |f x - f a.lower| ≤ |x - a.lower| ∧ |f x| ≤ 1 := by
    rcases kind with rfl | rfl
    · exact ⟨Real.abs_sin_sub_sin_le _ _,Real.abs_sin_le_one _⟩
    · exact ⟨Real.abs_cos_sub_cos_le _ _,Real.abs_cos_le_one _⟩
  have dist := lip.1
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)] at dist
  obtain ⟨l,u⟩ := abs_le.mp dist
  obtain ⟨lo,hi⟩ := abs_le.mp lip.2
  simp only [enclose,Rat.cast_max,Rat.cast_min,Rat.cast_neg,Rat.cast_one,Rat.cast_sub,
    Rat.cast_add,max_le_iff,le_min_iff]
  exact ⟨⟨lo,by linarith [first.1,h.2]⟩,hi,by linarith [first.2,h.2]⟩

theorem tangent {x : ℝ} {s c result : Bounds} (hs : s.enclose (Real.sin x))
    (hc : c.enclose (Real.cos x)) (safe : 0 < c.lower ∨ c.upper < 0)
    (corners : ∀ l ∈ [s.lower,s.upper], ∀ r ∈ [c.lower,c.upper],
      result.enclose ((l / r : ℚ) : ℝ)) : Real.cos x ≠ 0 ∧ result.enclose (Real.tan x) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_sound hs hc safe corners

/-- For a signed magnitude, an error larger than the magnitude extends
across zero. Subtracting in the rationals preserves that endpoint. -/
def signedBounds (negative : Bool) (m : Nat) : Bounds :=
  let center : ℚ := if negative then -(m : ℚ) else m
  ⟨(center - base) / base ^ 15, (center + base) / base ^ 15⟩

theorem signed_sound {m : Nat} {x : ℝ} (negative : Bool)
    (near : |(m : ℝ) - (base : ℝ) ^ 15 * x| ≤ base) :
    (signedBounds negative m).enclose (if negative then -x else x) := by
  obtain ⟨lo,hi⟩ := abs_le.mp near
  cases negative <;> simp only [signedBounds,enclose,Bool.false_eq_true,↓reduceIte] <;>
    push_cast <;> rw [div_le_iff₀ (base_pow_pos _), le_div_iff₀ (base_pow_pos _)] <;>
    constructor <;> linarith

/-- For nonnegative magnitudes the natural subtraction at the lower end
truncates to zero. A negative argument reverses the endpoints. -/
def magnitudeBounds (negative : Bool) (m : Nat) : Bounds :=
  let lo : ℚ := ((m - base : Nat) : ℚ) / base ^ 15
  let hi : ℚ := ((m + base : Nat) : ℚ) / base ^ 15
  if negative then ⟨-hi,-lo⟩ else ⟨lo,hi⟩

theorem magnitude_sound {m : Nat} {x : ℝ} (negative : Bool) (pos : 0 ≤ x)
    (near : |(m : ℝ) - (base : ℝ) ^ 15 * x| ≤ base) :
    (magnitudeBounds negative m).enclose (if negative then -x else x) := by
  obtain ⟨lo,hi⟩ := abs_le.mp near
  have lower : ((m - base : Nat) : ℝ) / (base : ℝ) ^ 15 ≤ x := by
    by_cases h : base ≤ m
    · rw [Nat.cast_sub h,div_le_iff₀ (base_pow_pos _)]
      linarith
    · simpa [Nat.sub_eq_zero_of_le (le_of_not_ge h)] using pos
  have upper : x ≤ ((m + base : Nat) : ℝ) / (base : ℝ) ^ 15 := by
    rw [le_div_iff₀ (base_pow_pos _),Nat.cast_add]
    linarith
  cases negative <;> simp only [magnitudeBounds,enclose,Bool.false_eq_true,↓reduceIte] <;>
    push_cast
  · exact ⟨lower,by simpa using upper⟩
  · exact ⟨neg_le_neg (by simpa using upper),neg_le_neg lower⟩

theorem atan_enclose {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b) (neg : Bool) :
    math.enclosures.arctangent a b 15#usize ⦃ r =>
      let x : ℝ := (Natural.value a : ℝ) / Natural.value b
      (magnitudeBounds neg (Natural.value r)).enclose (Real.arctan (if neg then -x else x)) ⦄ := by
  obtain ⟨r,call,_,err⟩ := spec_imp_exists
    (arctangent_spec (precision := 15#usize) ha hb h0 (by decide) (by simp) (by simp))
  rw [call,spec_ok]
  have result := magnitude_sound neg (Real.arctan_nonneg.mpr (by positivity))
    (small_error (by decide : 22 ≤ 32) err)
  cases neg <;> simpa using result

theorem acos_enclose {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b) (neg : Bool)
    (domain : Natural.value a ≤ Natural.value b) :
    math.enclosures.arccosine a b 15#usize ⦃ n =>
      math.approximate.reflected neg n ⦃ r =>
        let x : ℝ := (Natural.value a : ℝ) / Natural.value b
        (magnitudeBounds false (Natural.value r)).enclose (Real.arccos (if neg then -x else x)) ⦄ ⦄ := by
  obtain ⟨n,call,fit,err⟩ := spec_imp_exists
    (arccosine_spec (precision := 15#usize) ha hb h0 (by decide) (by simp) domain)
  obtain ⟨r,reflect,_,near⟩ := spec_imp_exists (reflected_spec (s := neg) fit err)
  rw [call,spec_ok,reflect,spec_ok]
  exact magnitude_sound false (Real.arccos_nonneg _) (small_error (by decide : 23 ≤ 32) near)

theorem asin_enclose {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b) (neg : Bool)
    (domain : Natural.value a ≤ Natural.value b) :
    math.enclosures.arccosine a b 15#usize ⦃ n =>
      math.enclosures.half_pi 15#usize ⦃ w =>
        math.naturals.difference w n ⦃ r =>
          let x : ℝ := (Natural.value a : ℝ) / Natural.value b
          (magnitudeBounds neg (Natural.value r)).enclose (Real.arcsin (if neg then -x else x)) ⦄ ⦄ ⦄ := by
  obtain ⟨n,call,fit,err⟩ := spec_imp_exists
    (arccosine_spec (precision := 15#usize) ha hb h0 (by decide) (by simp) domain)
  obtain ⟨w,half,hw,near⟩ := spec_imp_exists
    (half_pi_spec (precision := 15#usize) (by simp) (by simp))
  obtain ⟨r,diff,_,eq⟩ := spec_imp_exists (difference_spec hw.wf fit.wf)
  rw [call,spec_ok,half,spec_ok,diff,spec_ok,eq]
  let x : ℝ := (Natural.value a : ℝ) / Natural.value b
  have pos := Real.arcsin_nonneg.mpr (show 0 ≤ x by unfold x; positivity)
  have combined : |(Natural.value w : ℝ) - Natural.value n -
      (base : ℝ) ^ 15 * Real.arcsin x| ≤ 2 ^ 22 := by
    change |(Natural.value n : ℝ) - (base : ℝ) ^ 15 * Real.arccos x| ≤ _ at err
    change |(Natural.value w : ℝ) - (base : ℝ) ^ 15 * (Real.pi / 2)| ≤ _ at near
    rw [Real.arccos_eq_pi_div_two_sub_arcsin] at err
    rw [abs_le] at err near ⊢
    constructor <;> linarith [err.1,err.2,near.1,near.2]
  have truncated := difference_near (g := 0) combined
    (by simpa using mul_nonneg (base_pow_pos 15).le pos) le_rfl
  rw [add_zero] at truncated
  have result := magnitude_sound neg pos (small_error (by decide : 22 ≤ 32) truncated)
  cases neg <;> simpa [x] using result

def sineBounds (neg : Bool) (a : math.enclosures.Angle) : Bounds :=
  signedBounds (neg != a.turned) (Natural.value (if a.crossed then a.cosine else a.sine))

def cosineBounds (a : math.enclosures.Angle) : Bounds :=
  signedBounds (a.crossed != a.turned) (Natural.value (if a.crossed then a.sine else a.cosine))

theorem turns_sound {x : ℝ} {a : math.enclosures.Angle} {q : Nat}
    (h : Turns 15 x a q) (neg : Bool) :
    (sineBounds neg a).enclose (Real.sin (if neg then -x else x)) ∧
    (cosineBounds a).enclose (Real.cos (if neg then -x else x)) := by
  have hs := signed_sound (neg != a.turned) (small_error (by decide : 23 ≤ 32) h.sine_near)
  have hc := signed_sound (neg != a.turned) (small_error (by decide : 23 ≤ 32) h.cosine_near)
  have ss := signed_sound (a.crossed != a.turned) (small_error (by decide : 23 ≤ 32) h.sine_near)
  have cc := signed_sound (a.crossed != a.turned) (small_error (by decide : 23 ≤ 32) h.cosine_near)
  constructor
  · have eq : Real.sin (if neg then -x else x) =
        if (neg != a.turned) then
          -(if a.crossed then Real.cos (x - q * (Real.pi / 2)) else Real.sin (x - q * (Real.pi / 2)))
        else (if a.crossed then Real.cos (x - q * (Real.pi / 2)) else Real.sin (x - q * (Real.pi / 2))) := by
      cases neg <;> simp only [Bool.false_eq_true,↓reduceIte,Real.sin_neg,h.sin] <;>
        cases a.turned <;> simp
    rw [eq,sineBounds]
    cases crossed : a.crossed
    · exact hs
    · exact hc
  · have eq : Real.cos (if neg then -x else x) = Real.cos x := by cases neg <;> simp
    rw [eq,h.cos,cosineBounds]
    cases crossed : a.crossed
    · rw [crossed] at cc
      exact cc
    · rw [crossed] at ss
      exact ss

theorem turns_enclose {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b) (neg : Bool) :
    math.enclosures.turns a b 15#usize ⦃ r =>
      let x : ℝ := (Natural.value a : ℝ) / Natural.value b
      (sineBounds neg r).enclose (Real.sin (if neg then -x else x)) ∧
      (cosineBounds r).enclose (Real.cos (if neg then -x else x)) ⦄ := by
  obtain ⟨r,call,q,h⟩ := spec_imp_exists
    (turns_spec (precision := 15#usize) ha hb h0 (by scalar_tac) (by scalar_tac))
  rw [call,spec_ok]
  exact turns_sound h neg

/-- Integral square root of the scaled quotient. Equality is tested before
division so a truncated quotient cannot manufacture a singleton. -/
def rootBounds (n d scale r : Nat) : Bounds :=
  ⟨(r : ℚ) / scale,
    if r * r * d = n * (scale * scale) then (r : ℚ) / scale else ((r : ℚ) + 1) / scale⟩

theorem root_sound {n d scale : Nat} (hd : 0 < d) (hs : 0 < scale) :
    (rootBounds n d scale (Nat.sqrt (n * (scale * scale) / d))).enclose
      (Real.sqrt ((n : ℝ) / d)) := by
  let k := n * (scale * scale) / d
  let r := Nat.sqrt k
  let z := Real.sqrt ((n : ℝ) / d) * scale
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  have nz : 0 ≤ z := by unfold z; positivity
  have square : z * z = ((n * (scale * scale) : Nat) : ℝ) / d := by
    unfold z
    push_cast
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
    ring
  have lower : (r : ℝ) ≤ z := by
    refine le_of_sq_le_sq ?_ nz
    rw [sq,sq]
    rw [square,le_div_iff₀ hd']
    have bound : r * r * d ≤ n * (scale * scale) :=
      (Nat.mul_le_mul_right d (Nat.sqrt_le k)).trans (Nat.div_mul_le_self _ _)
    exact_mod_cast bound
  change (rootBounds n d scale r).enclose _
  simp only [rootBounds,enclose]
  constructor
  · rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_le_iff₀ hs']
    exact lower
  split
  next exactRoot =>
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,le_div_iff₀ hs']
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq,sq]
    change z * z ≤ _
    rw [square,div_le_iff₀ hd']
    exact_mod_cast exactRoot.ge
  next =>
    rw [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_natCast,le_div_iff₀ hs']
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq,sq]
    change z * z ≤ _
    rw [square,div_le_iff₀ hd']
    have upper : n * (scale * scale) ≤ (r + 1) * (r + 1) * d := by
      rw [Nat.mul_comm _ d]
      exact (Nat.lt_mul_div_succ _ hd).le.trans (Nat.mul_le_mul_left d (Nat.lt_succ_sqrt k))
    exact_mod_cast upper

theorem root_enclose {n d scale : Nat} {q : math.naturals.Natural}
    (hd : 0 < d) (hs : 0 < scale) (fit : LimbsWithin 4000 q)
    (value : Natural.value q = n * (scale * scale) / d) :
    math.roots.square_root q ⦃ r => Natural.Wf r ∧
      (rootBounds n d scale (Natural.value r)).enclose (Real.sqrt ((n : ℝ) / d)) ⦄ := by
  obtain ⟨r,call,wf,eq⟩ := spec_imp_exists (square_root_spec fit)
  rw [call,spec_ok,eq,value]
  exact ⟨wf,root_sound hd hs⟩

end Lemma.Ir.NumericGraph.Bounds
