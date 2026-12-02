module
public import Proofs.Primitives.DimensionsMerge

/-! The helpers of `core/src/primitives.rs` on dimensions and texts: `copied`, `same_dimension`,
`same_text`, the sum, the difference and the multiple of dimensions, and `small_integer`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem copied_spec (d : Slice (Usize × I64)) : primitives.copied d ⦃ r => r.val = d.val ⦄ := by
  unfold primitives.copied primitives.copied_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec (Usize × I64) × Usize) => d.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ d.val.length ∧ p.1.val = d.val.take p.2.val)
  · rintro ⟨c, i⟩ ⟨hi, hl⟩
    unfold primitives.copied_loop.body
    simp only at hi hl ⊢
    split_ifs with h
    · have hlen : c.val.length = i.val := by rw [hl, List.length_take]; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨i', hi'⟩
      have : i.val < d.val.length := by scalar_tac
      rw [hc', hl, hi', List.take_succ_eq_append_getElem this, hx]
      simp only [true_and]
      scalar_tac
    · simp only [spec_ok, hl]
      have : i.val = d.val.length := by scalar_tac
      simp [this]
  · simp

theorem list_eq_iff_getElem? {α : Type} (a b : List α) :
    a = b ↔ a.length = b.length ∧ ∀ k, k < a.length → a[k]? = b[k]? :=
  ⟨fun h => by subst h; simp, fun ⟨hl, h⟩ => List.ext_getElem hl fun k h1 h2 => by
    have := h k h1
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    exact Option.some.inj this⟩

theorem same_dimension_spec {a b : Slice (Usize × I64)} (ha : DimShape a.val)
    (hb : DimShape b.val) :
    ir.syntax.same_dimension a b ⦃ r => (r = true ↔ dimOf a.val = dimOf b.val) ⦄ := by
  have hmap : dimOf a.val = dimOf b.val ↔ a.val = b.val :=
    ⟨dimOf_inj ha hb, fun h => by rw [h]⟩
  rw [hmap]
  unfold ir.syntax.same_dimension ir.syntax.same_dimension_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Bool × Usize) => a.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ a.val.length ∧ (p.1 = true ↔
      (a.val.length = b.val.length ∧ ∀ k, k < p.2.val → a.val[k]? = b.val[k]?)))
  · rintro ⟨same, i⟩ ⟨hi, h⟩
    unfold ir.syntax.same_dimension_loop.body
    simp only at hi h ⊢
    split_ifs with hs hc
    · have hleq := (h.mp hs).1
      have hia : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by omega
      step as ⟨u, e, hx⟩
      step as ⟨v, f, hy⟩
      obtain ⟨s1, hs1, hsame⟩ : ∃ s : Bool, (if u = v then ok (decide (e = f)) else ok false) = ok s ∧
          (s = true ↔ (u = v ∧ e = f)) := by
        by_cases huv : u = v
        · exact ⟨decide (e = f), by simp [huv], by simp [huv]⟩
        · exact ⟨false, by simp [huv], by simp [huv]⟩
      have hxy : (u = v ∧ e = f) ↔ a.val[i.val]? = b.val[i.val]? := by
        rw [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib, ← hx, ← hy]
        simp
      rw [hs1]
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      obtain ⟨hl, hk⟩ := h.mp hs
      rw [hsame, hxy, hi']
      constructor
      · intro e
        refine ⟨hl, fun k hk' => ?_⟩
        rcases Nat.lt_or_ge k i.val with hlt | hge
        · exact hk k hlt
        · have : k = i.val := by omega
          exact this ▸ e
      · intro ⟨_, hall⟩; exact hall i.val (by omega)
    · simp only [spec_ok]
      have hii : i.val = a.val.length := by scalar_tac
      rw [list_eq_iff_getElem?]
      rw [hii] at h
      exact h
    · simp only [spec_ok]
      rw [list_eq_iff_getElem?]
      constructor
      · intro h'; exact absurd h' hs
      · intro ⟨hl, hall⟩
        exact absurd (h.mpr ⟨hl, fun k hk => hall k (by omega)⟩) hs
  · refine ⟨by simp, ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro e; exact ⟨by scalar_tac, by simp⟩
    · intro ⟨e, _⟩; apply UScalar.eq_of_val_eq; scalar_tac

theorem same_text_spec (a b : Slice U32) :
    primitives.same_text a b ⦃ r =>
      (r = true ↔ a.val.map (fun x => x.val) = b.val.map (fun x => x.val)) ⦄ := by
  have hmap : a.val.map (fun x => x.val) = b.val.map (fun x => x.val) ↔ a.val = b.val :=
    ⟨fun h => List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) h,
      fun h => by rw [h]⟩
  rw [hmap]
  unfold primitives.same_text primitives.same_text_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Bool × Usize) => a.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ a.val.length ∧ (p.1 = true ↔
      (a.val.length = b.val.length ∧ ∀ k, k < p.2.val → a.val[k]? = b.val[k]?)))
  · rintro ⟨same, i⟩ ⟨hi, h⟩
    unfold primitives.same_text_loop.body
    simp only at hi h ⊢
    split_ifs with hs hc
    · have hleq := (h.mp hs).1
      have hia : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hxy : (x = y) ↔ a.val[i.val]? = b.val[i.val]? := by
        rw [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib]
        simp [hx, hy]
      simp only [decide_eq_true_eq, hxy, hi']
      obtain ⟨hl, hk⟩ := h.mp hs
      constructor
      · intro e
        refine ⟨hl, fun k hk' => ?_⟩
        rcases Nat.lt_or_ge k i.val with hlt | hge
        · exact hk k hlt
        · have : k = i.val := by omega
          exact this ▸ e
      · intro ⟨_, hall⟩; exact hall i.val (by omega)
    · simp only [spec_ok]
      have hii : i.val = a.val.length := by scalar_tac
      rw [list_eq_iff_getElem?]
      rw [hii] at h
      exact h
    · simp only [spec_ok]
      rw [list_eq_iff_getElem?]
      constructor
      · intro h'; exact absurd h' hs
      · intro ⟨hl, hall⟩
        exact absurd (h.mpr ⟨hl, fun k hk => hall k (by omega)⟩) hs
  · refine ⟨by simp, ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro e; exact ⟨by scalar_tac, by simp⟩
    · intro ⟨e, _⟩; apply UScalar.eq_of_val_eq; scalar_tac

/-- The sum of two dimensions within the bound: never leaves `i64`. -/
theorem dimension_sum_spec {a b : Slice (Usize × I64)} (ha : DimShape a.val) (hb : DimShape b.val)
    (hba : DimBound a.val) (hbb : DimBound b.val)
    (hlen : a.val.length + b.val.length < Usize.max) :
    primitives.dimension_sum a b ⦃ r =>
      ∃ out, r = some out ∧ DimShape out.val ∧ dimOf out.val = dimOf a.val + dimOf b.val ⦄ := by
  unfold primitives.dimension_sum
  step with dim_combined_spec ha hb hba hbb hlen false as ⟨r, out, ho, hs, hd⟩
  refine ⟨out, ho, hs, ?_⟩
  simpa [sgn] using hd

theorem dimension_difference_spec {a b : Slice (Usize × I64)} (ha : DimShape a.val)
    (hb : DimShape b.val) (hba : DimBound a.val) (hbb : DimBound b.val)
    (hlen : a.val.length + b.val.length < Usize.max) :
    primitives.dimension_difference a b ⦃ r =>
      ∃ out, r = some out ∧ DimShape out.val ∧ dimOf out.val = dimOf a.val - dimOf b.val ⦄ := by
  unfold primitives.dimension_difference
  step with dim_combined_spec ha hb hba hbb hlen true as ⟨r, out, ho, hs, hd⟩
  refine ⟨out, ho, hs, ?_⟩
  rw [hd, sgn]
  simp [sub_eq_add_neg]

/-- A product of exponents: the product, or none when it leaves `i64`. -/
theorem dim_scale_exponent_spec (a n : I64) :
    primitives.scale_exponent a n ⦃ r =>
      (∃ x, r = some x ∧ x.val = a.val * n.val) ∨
        (r = none ∧ (a.val * n.val < -2 ^ 63 ∨ 2 ^ 63 ≤ a.val * n.val)) ⦄ := by
  unfold primitives.scale_exponent
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  have e1 : x1.val = a.val := by rw [hx1]; simp
  have e2 : x2.val = n.val := by rw [hx2]; simp
  have hab : |a.val * n.val| ≤ 2 ^ 126 := by
    rw [abs_mul]
    have h1 : |a.val| ≤ 2 ^ 63 := by rw [abs_le]; scalar_tac
    have h2 : |n.val| ≤ 2 ^ 63 := by rw [abs_le]; scalar_tac
    calc |a.val| * |n.val| ≤ 2 ^ 63 * 2 ^ 63 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 ^ 126 := by norm_num
  have hab' := abs_le.mp hab
  have hmin : I128.min ≤ x1.val * x2.val := by
    rw [e1, e2]; simp only [I128.min]; scalar_tac
  have hmax : x1.val * x2.val ≤ I128.max := by
    rw [e1, e2]; simp only [I128.max]; scalar_tac
  step as ⟨p, hp⟩
  step as ⟨m, hm⟩
  have em : m.val = -2 ^ 63 := by
    rw [hm]; simp [core.num.I64.MIN, I64.rMin]
  split_ifs with h1
  · step as ⟨M, hM⟩
    have eM : M.val = 2 ^ 63 - 1 := by
      rw [hM]; simp [core.num.I64.MAX, I64.rMax]
    split_ifs with h2
    · step as ⟨q, hq⟩
      left
      refine ⟨q, by simp, ?_⟩
      have h3 : -2 ^ 63 ≤ p.val := by scalar_tac
      have h4 : p.val ≤ 2 ^ 63 - 1 := by scalar_tac
      have hq' : q.val = p.val := by
        rw [hq, IScalar.cast_val_eq]
        simp only [IScalarTy.numBits]
        have : min 64 128 = 64 := by norm_num
        rw [this]
        apply Int.bmod_eq_of_le <;> omega
      scalar_tac
    · simp only [spec_ok]
      right
      refine ⟨by simp, Or.inr ?_⟩
      scalar_tac
  · simp only [spec_ok]
    right
    refine ⟨by simp, Or.inl ?_⟩
    scalar_tac

/-- An entry is that of another with its exponent multiplied. -/
def ScaleRel (n : ℤ) (q p : Usize × I64) : Prop := q.1.val = p.1.val ∧ q.2.val = n * p.2.val

theorem ScaleRel.mem {n : ℤ} {out l : List (Usize × I64)} (h : List.Forall₂ (ScaleRel n) out l)
    {r : Usize × I64} (hr : r ∈ out) : ∃ s ∈ l, r.1.val = s.1.val := by
  induction h with
  | nil => simp at hr
  | cons hqp _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_cons_self, hqp.1⟩
    · obtain ⟨s, hs, e⟩ := ih hr
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

theorem ScaleRel.shape {n : ℤ} (hn : n ≠ 0) {out l : List (Usize × I64)}
    (h : List.Forall₂ (ScaleRel n) out l) (hl : DimShape l) :
    DimShape out ∧ dimOf out = n • dimOf l := by
  induction h with
  | nil => exact ⟨DimShape.nil, by simp [dimOf]⟩
  | @cons q p out' l' hqp hrest ih =>
    obtain ⟨hne, hlt⟩ := hl.head
    obtain ⟨ihs, ihd⟩ := ih hl.tail
    refine ⟨DimShape.cons ihs ?_ ?_, ?_⟩
    · rw [hqp.2]; exact mul_ne_zero hn hne
    · intro r hr
      obtain ⟨s, hs, e⟩ := ScaleRel.mem hrest hr
      rw [hqp.1, e]; exact hlt s hs
    · simp only [dimOf, ihd, smul_add, hqp.1, hqp.2, Finsupp.smul_single, smul_eq_mul]

/-- What the loop of `dimension_scaled` leaves. -/
theorem dim_scaled_loop_spec (d : Slice (Usize × I64)) (n : I64) :
    primitives.dimension_scaled_loop d n (alloc.vec.Vec.new (Usize × I64)) true 0#usize ⦃ r =>
      (r.2 = true → List.Forall₂ (ScaleRel n.val) r.1.val d.val) ∧
      (r.2 = false → ∃ p ∈ d.val, p.2.val * n.val < -2 ^ 63 ∨ 2 ^ 63 ≤ p.2.val * n.val) ⦄ := by
  unfold primitives.dimension_scaled_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec (Usize × I64) × Bool × Usize) =>
      d.val.length - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ d.val.length ∧
      (p.2.1 = true → List.Forall₂ (ScaleRel n.val) p.1.val (d.val.take p.2.2.val)) ∧
      (p.2.1 = false → ∃ p ∈ d.val, p.2.val * n.val < -2 ^ 63 ∨ 2 ^ 63 ≤ p.2.val * n.val))
  · rintro ⟨out, fits, i⟩ ⟨hi, hf, hb⟩
    unfold primitives.dimension_scaled_loop.body
    simp only at hi hf hb ⊢
    split_ifs with h1 h2
    · have hia : i.val < d.val.length := by scalar_tac
      step as ⟨u, e, hx⟩
      step with dim_scale_exponent_spec as ⟨o, ho⟩
      have hit : d.val[i.val] = (u, e) := hx.symm
      rcases ho with ⟨x, rfl, hxv⟩ | ⟨rfl, hbad⟩
      · have hlen : out.val.length = i.val := by
          have := hf h1
          rw [this.length_eq, List.length_take]; scalar_tac
        have hcap : out.val.length < Usize.max := by scalar_tac
        simp only
        step as ⟨out', hout'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, fun _ => ?_, fun h => absurd h (by simp [h1]), by scalar_tac⟩
        rw [hout', hi', List.take_succ_eq_append_getElem hia]
        refine List.rel_append (hf h1) (List.Forall₂.cons ?_ List.Forall₂.nil)
        rw [hit]
        exact ⟨rfl, by simp only [hxv]; ring⟩
      · simp only
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, fun h => by simp at h, fun _ => ⟨(u, e), ?_, ?_⟩, by scalar_tac⟩
        · rw [← hit]; exact List.getElem_mem hia
        · simpa using hbad
    · simp only [spec_ok]
      have hii : i.val = d.val.length := by scalar_tac
      rw [hii] at hf
      refine ⟨fun _ => ?_, fun h => absurd h (by simp [h1])⟩
      simpa using hf h1
    · simp only [spec_ok]
      exact ⟨fun h => absurd h h1, hb⟩
  · simp

/-- A dimension multiplied by a whole number: the multiple, or none when an exponent of it leaves
`i64`, in which case an exponent of the multiple is beyond plus or minus 2^40. -/
theorem dimension_scaled_spec {d : Slice (Usize × I64)} (hd : DimShape d.val) (n : I64) :
    primitives.dimension_scaled d n ⦃ r =>
      (∃ out, r = some out ∧ DimShape out.val ∧ dimOf out.val = n.val • dimOf d.val) ∨
      (r = none ∧ ∃ p ∈ d.val, 2 ^ 40 < (n.val * p.2.val).natAbs) ⦄ := by
  unfold primitives.dimension_scaled
  split_ifs with hn
  · have hn0 : n.val ≠ 0 := by
      intro h; apply bne_iff_ne.mp hn; apply IScalar.eq_of_val_eq; simpa using h
    step with dim_scaled_loop_spec d n as ⟨out, fits, hfit, hbad⟩
    split_ifs with hf
    · simp only [spec_ok]
      left
      obtain ⟨hs, hd⟩ := ScaleRel.shape hn0 (hfit hf) hd
      exact ⟨out, by simp, hs, hd⟩
    · simp only [spec_ok]
      right
      refine ⟨by simp, ?_⟩
      obtain ⟨p, hp, hlt⟩ := hbad (by simpa using hf)
      refine ⟨p, hp, ?_⟩
      rw [mul_comm]
      rcases hlt with h | h <;> omega
  · simp only [spec_ok]
    left
    have hn0 : n.val = 0 := by
      simp only [ne_eq, not_not, bne_iff_ne] at hn
      rw [hn]; rfl
    exact ⟨alloc.vec.Vec.new _, by simp, by simpa using DimShape.nil, by simp [hn0, dimOf]⟩

theorem dim_low_u64_spec (a : math.naturals.Natural) :
    math.naturals.low_u64 a ⦃ r =>
      r.val = limbAt a.limbs.val 0 + base * limbAt a.limbs.val 1 ⦄ := by
  unfold math.naturals.low_u64
  step as ⟨x0, hx0⟩
  step as ⟨c0, hc0⟩
  step as ⟨x1, hx1⟩
  step as ⟨c1, hc1⟩
  rw [deref_val] at hx0 hx1
  have e0 : c0.val = limbAt a.limbs.val 0 := by rw [hc0, U32.cast_U64_val_eq, hx0]
  have e1 : c1.val = limbAt a.limbs.val 1 := by rw [hc1, U32.cast_U64_val_eq, hx1]
  have l0 := limbAt_lt a.limbs.val 0
  have l1 := limbAt_lt a.limbs.val 1
  rw [base_eq] at l0 l1
  have hm : c1.val * 4294967296 ≤ U64.max := by
    have : c1.val ≤ 4294967295 := by omega
    scalar_tac
  step as ⟨p, hp⟩
  have hs : c0.val + p.val ≤ U64.max := by scalar_tac
  step as ⟨s, hs'⟩
  rw [hs', hp, e0, e1, base_eq]
  ring

/-- A whole number as an `i64`: none only outside the range. -/
theorem small_integer_spec {a : math.rationals.Rational} (ha : Rational.Wf a) {m : ℤ}
    (hm : Rational.toQ a = m) :
    primitives.small_integer a ⦃ r =>
      (∃ x, r = some x ∧ x.val = m) ∨ (r = none ∧ (m < -2 ^ 63 ∨ 2 ^ 63 ≤ m)) ⦄ := by
  unfold Rational.toQ at hm
  have hnum : m = if a.negative then -(Natural.value a.numerator : ℤ)
      else (Natural.value a.numerator : ℤ) := by
    have := ha.num
    rw [hm, Rat.num_intCast] at this
    exact this
  have hpos : a.negative = true → Natural.value a.numerator ≠ 0 := ha.sign
  unfold primitives.small_integer
  step with Approximate.limb_count_spec as ⟨c, hc⟩
  by_cases hbig : c > 2#usize
  · simp only [hbig, ↓reduceIte]
    simp only [spec_ok]
    right
    refine ⟨by simp, ?_⟩
    have hl : 3 ≤ a.numerator.limbs.val.length := by scalar_tac
    have hge : base ^ 2 ≤ Natural.value a.numerator := by
      have := ha.numerator.le (by intro h; rw [h] at hl; simp at hl)
      refine le_trans (Nat.pow_le_pow_right base_pos (by omega)) this
    have h64 : (2 : ℤ) ^ 64 ≤ (Natural.value a.numerator : ℤ) := by
      have : base ^ 2 = 2 ^ 64 := by rw [base_eq]; norm_num
      rw [this] at hge
      exact_mod_cast hge
    cases hn : a.negative
    · rw [hn] at hnum; simp at hnum; right; omega
    · rw [hn] at hnum; simp at hnum; left; omega
  · simp only [hbig, ↓reduceIte]
    step with dim_low_u64_spec as ⟨lo, hlo⟩
    have hlen : a.numerator.limbs.val.length ≤ 2 := by scalar_tac
    have hN : Natural.value a.numerator = lo.val := by
      rw [hlo]
      unfold Natural.value
      generalize a.numerator.limbs.val = L at *
      rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
      · simp [limbAt]
      · simp [limbAt]
      · simp [limbAt]
      · simp at hlen
    have hmax : (9223372036854775807#u64).val = 2 ^ 63 - 1 := by simp
    by_cases hle : lo ≤ 9223372036854775807#u64
    · simp only [hle, ↓reduceIte]
      have hle' : lo.val ≤ 2 ^ 63 - 1 := by scalar_tac
      have hb : lo.val ≤ IScalar.max .I64 := by scalar_tac
      by_cases hneg : a.negative = true
      · simp only [hneg, ↓reduceIte]
        step with UScalar.hcast_inBounds_spec .I64 lo hb as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        left
        refine ⟨i2, by simp, ?_⟩
        rw [hneg] at hnum
        simp at hnum
        scalar_tac
      · have hneg' : a.negative = false := by simpa using hneg
        simp only [hneg', Bool.false_eq_true, ↓reduceIte]
        step with UScalar.hcast_inBounds_spec .I64 lo hb as ⟨i1, hi1⟩
        left
        refine ⟨i1, by simp, ?_⟩
        rw [hneg'] at hnum
        simp at hnum
        scalar_tac
    · simp only [hle, ↓reduceIte]
      have hle' : 2 ^ 63 ≤ lo.val := by scalar_tac
      by_cases hneg : a.negative = true
      · simp only [hneg, ↓reduceIte]
        rw [hneg] at hnum
        simp at hnum
        by_cases heq : lo = 9223372036854775808#u64
        · simp only [heq, ↓reduceIte]
          simp only [spec_ok]
          left
          refine ⟨core.num.I64.MIN, by simp, ?_⟩
          have : lo.val = 2 ^ 63 := by rw [heq]; simp
          simp [core.num.I64.MIN, I64.rMin]
          omega
        · simp only [heq, ↓reduceIte]
          simp only [spec_ok]
          right
          refine ⟨by simp, Or.inl ?_⟩
          have : lo.val ≠ 2 ^ 63 := fun h => heq (UScalar.eq_of_val_eq (by simpa using h))
          omega
      · have hneg' : a.negative = false := by simpa using hneg
        simp only [hneg', Bool.false_eq_true, ↓reduceIte]
        simp only [spec_ok]
        right
        rw [hneg'] at hnum
        simp at hnum
        refine ⟨by simp, Or.inr ?_⟩
        omega

end Lemma.Proofs
