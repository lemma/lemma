module
public import Proofs.Math.Basic
public import Proofs.Plan.BinderCalls
public import Specification.Ir.NaturalStorage

/-! Natural numbers (`engine/src/core/math/naturals.rs`), the exact arithmetic of `exact` and `Fits`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Lists of limbs -/

theorem base_eq : base = 4294967296 := rfl

theorem base_pos : 0 < base := by decide

theorem pow_base_pos (k : ℕ) : 0 < base ^ k := Nat.pow_pos base_pos

theorem limb_lt (x : U32) : x.val < base := by rw [base_eq]; scalar_tac

@[simp] theorem nat_nil : nat [] = 0 := rfl

@[simp] theorem nat_cons (x : U32) (l : List U32) : nat (x :: l) = x.val + base * nat l := rfl

theorem nat_append (a b : List U32) : nat (a ++ b) = nat a + base ^ a.length * nat b := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append, nat_cons, ih, List.length_cons]; ring

theorem nat_concat (a : List U32) (x : U32) : nat (a ++ [x]) = nat a + base ^ a.length * x.val := by
  simp [nat_append]

theorem nat_lt (l : List U32) : nat l < base ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [nat_cons, List.length_cons, pow_succ]
    have := limb_lt x
    nlinarith

theorem nat_take_drop (l : List U32) (k : ℕ) :
    nat l = nat (l.take k) + base ^ k * nat (l.drop k) := by
  by_cases h : k ≤ l.length
  · conv_lhs => rw [← List.take_append_drop k l]
    rw [nat_append, List.length_take, min_eq_left h]
  · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]; simp

/-- The limb at a position, zero past the end. -/
def limbAt (l : List U32) (i : ℕ) : ℕ := if h : i < l.length then l[i].val else 0

theorem limbAt_of_lt {l : List U32} {i : ℕ} (h : i < l.length) : limbAt l i = l[i].val := by
  unfold limbAt; rw [dite_eq_left h]

theorem limbAt_lt (l : List U32) (i : ℕ) : limbAt l i < base := by
  unfold limbAt
  split_ifs
  · exact limb_lt _
  · exact base_pos

theorem nat_take_succ (l : List U32) (i : ℕ) :
    nat (l.take (i + 1)) = nat (l.take i) + base ^ i * limbAt l i := by
  unfold limbAt
  split_ifs with h
  · rw [List.take_succ_eq_append_getElem h, nat_concat, List.length_take,
      min_eq_left (Nat.le_of_lt h)]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; simp

theorem nat_drop (l : List U32) {i : ℕ} (h : i < l.length) :
    nat (l.drop i) = l[i].val + base * nat (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h, nat_cons]

theorem nat_set (l : List U32) {i : ℕ} (h : i < l.length) (x : U32) :
    nat (l.set i x) + base ^ i * l[i].val = nat l + base ^ i * x.val := by
  induction l generalizing i with
  | nil => simp at h
  | cons y l ih =>
    cases i with
    | zero => simp; ring
    | succ i =>
      have := ih (i := i) (by simpa using h)
      simp only [List.set_cons_succ, nat_cons, List.getElem_cons_succ, pow_succ]
      linear_combination base * this

theorem nat_replicate (n : ℕ) : nat (List.replicate n 0#u32) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem nat_drop_eq_zero {l : List U32} {k : ℕ} (h : nat l < base ^ k) : nat (l.drop k) = 0 := by
  have := nat_take_drop l k
  by_contra hn
  have : base ^ k * 1 ≤ base ^ k * nat (l.drop k) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem nat_lt_of_drop {l : List U32} {k : ℕ} (h : nat (l.drop k) = 0) : nat l < base ^ k := by
  rw [nat_take_drop l k, h, Nat.mul_zero, Nat.add_zero]
  refine lt_of_lt_of_le (nat_lt _) (Nat.pow_le_pow_right base_pos ?_)
  simp

theorem nat_inj {a b : List U32} (hl : a.length = b.length) (h : nat a = nat b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [nat_cons] at h
      have hx := limb_lt x
      have hy := limb_lt y
      have h1 : x.val = y.val := by
        have := congrArg (· % base) h
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
      have h2 : nat a = nat b := by
        rw [h1] at h
        exact Nat.eq_of_mul_eq_mul_left base_pos (by omega)
      rw [ih (by simpa using hl) h2, show x = y by scalar_tac]

/-! ### Well formed natural numbers -/

theorem NoZero.le {l : List U32} (h : NoZero l) (hn : l ≠ []) :
    base ^ (l.length - 1) ≤ nat l := by
  have h0 := h hn
  conv_rhs => rw [← List.dropLast_append_getLast hn]
  rw [nat_concat, List.length_dropLast]
  have : base ^ (l.length - 1) * 1 ≤ base ^ (l.length - 1) * (l.getLast hn).val :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The number of limbs is bounded by the value. -/
theorem NoZero.length_le {l : List U32} (h : NoZero l) {k : ℕ} (hk : nat l < base ^ k) :
    l.length ≤ k := by
  by_cases hn : l = []
  · simp [hn]
  · have := h.le hn
    have := (Nat.pow_lt_pow_iff_right (a := base) (by decide)).mp (lt_of_le_of_lt this hk)
    omega

theorem NoZero.length_iff {l : List U32} (h : NoZero l) {k : ℕ} :
    l.length ≤ k ↔ nat l < base ^ k :=
  ⟨fun hk => lt_of_lt_of_le (nat_lt l) (Nat.pow_le_pow_right base_pos hk), h.length_le⟩

theorem NoZero.inj {a b : List U32} (ha : NoZero a) (hb : NoZero b) (h : nat a = nat b) :
    a = b := by
  have h1 := ha.length_le (h ▸ nat_lt b)
  have h2 := hb.length_le (h ▸ nat_lt a)
  exact nat_inj (by omega) h

theorem NoZero.lt {a b : List U32} (hb : NoZero b) (h : a.length < b.length) : nat a < nat b := by
  by_contra hn
  have := hb.length_le (lt_of_le_of_lt (Nat.le_of_not_lt hn) (nat_lt a))
  omega

theorem NoZero.eq_nil {a : List U32} (ha : NoZero a) : a = [] ↔ nat a = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact ha.inj (b := []) (by simp [NoZero]) h

/-- Two well formed natural numbers of one value are equal. -/
theorem Natural.eq_iff {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    a = b ↔ Natural.value a = Natural.value b := by
  constructor
  · rintro rfl; rfl
  · intro h
    have := NoZero.inj ha hb h
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    congr 1
    exact alloc.vec.Vec.eq_iff _ _ |>.mpr this

/-- A natural number below a power of the base has as many limbs at most. -/
theorem Natural.length_iff {a : math.naturals.Natural} (ha : Natural.Wf a) {k : ℕ} :
    a.limbs.val.length ≤ k ↔ Natural.value a < base ^ k := NoZero.length_iff ha

theorem Natural.length_pos {a : math.naturals.Natural} (h : 0 < Natural.value a) :
    0 < a.limbs.val.length := by
  by_contra hn
  rw [Natural.value, List.eq_nil_of_length_eq_zero (l := a.limbs.val) (by omega)] at h
  simp at h

/-! ### Limbs -/

@[step]
theorem limb_spec (l : Slice U32) (i : Usize) :
    math.naturals.limb l i ⦃ r => r.val = limbAt l.val i.val ⦄ := by
  unfold math.naturals.limb limbAt
  step*

@[step]
theorem low_spec (x : U64) : math.naturals.low x ⦃ r => r.val = x.val % base ⦄ := by
  unfold math.naturals.low
  rw [base_eq]
  step*

@[step]
theorem with_spec (l : alloc.vec.Vec U32) (x : U32) (h : l.val.length < Usize.max) :
    math.vectors.pushed l x ⦃ r => r.val = l.val ++ [x] ⦄ := by
  unfold math.vectors.pushed
  step*

@[step]
theorem add_limb_spec (a f b c : U32) : math.naturals.add_limb a f b c ⦃ s d =>
    s.val + base * d.val = a.val + f.val * b.val + c.val ⦄ := by
  unfold math.naturals.add_limb
  have ha := limb_lt a
  have hf := limb_lt f
  have hb := limb_lt b
  have hc := limb_lt c
  rw [base_eq] at *
  have hfb : f.val * b.val ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  step*
  rw [base_eq] at *
  simp_all
  omega

@[step]
theorem subtract_limb_spec (a f b c : U32) : math.naturals.subtract_limb a f b c ⦃ s d =>
    s.val + f.val * b.val + c.val = a.val + base * d.val ⦄ := by
  unfold math.naturals.subtract_limb
  have ha := limb_lt a
  have hf := limb_lt f
  have hb := limb_lt b
  have hc := limb_lt c
  rw [base_eq] at *
  have hfb : f.val * b.val ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  step*
  rw [base_eq] at *
  simp_all
  omega

@[step]
theorem divide_limb_spec (h a d : U32) (hd : h.val < d.val) :
    math.naturals.divide_limb h a d ⦃ q r =>
      q.val * d.val + r.val = h.val * base + a.val ∧ r.val < d.val ⦄ := by
  unfold math.naturals.divide_limb
  have ha := limb_lt a
  have hh := limb_lt h
  have hdb := limb_lt d
  rw [base_eq] at *
  step*
  rw [base_eq] at *
  have hq : (h.val * 4294967296 + a.val) / d.val < 4294967296 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  have hr : (h.val * 4294967296 + a.val) % d.val < d.val := Nat.mod_lt _ (by omega)
  have he := Nat.div_add_mod (h.val * 4294967296 + a.val) d.val
  have hm := Nat.mod_eq_of_lt hq
  have hm' := Nat.mod_eq_of_lt (hr.trans hdb)
  clear hq
  simp_all
  rw [Nat.mul_comm]
  exact he

@[step]
theorem zeros_into_spec (count : Usize) :
    math.naturals.zeros_into (alloc.vec.Vec.new U32) count ⦃ r => r.val = List.replicate count.val 0#u32 ⦄ := by
  unfold math.naturals.zeros_into math.naturals.zeros_into_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × Usize) => count.val - p.2.val)
    (inv := fun p => p.2.val ≤ count.val ∧ p.1.val = List.replicate p.2.val 0#u32)
  · rintro ⟨l, i⟩ ⟨hi, hl⟩
    unfold math.naturals.zeros_into_loop.body
    simp only at hi hl ⊢
    split_ifs with h
    · have : l.val.length = i.val := by rw [hl, List.length_replicate]
      step as ⟨l', hl'⟩
      step as ⟨i', hi'⟩
      simp only [hl', hl, hi', List.replicate_succ', true_and]
      scalar_tac
    · simp only [spec_ok, hl]
      congr 1
      scalar_tac
  · simp

@[step]
theorem zeros_spec (count : Usize) :
    math.naturals.zeros count ⦃ r => r.val = List.replicate count.val 0#u32 ⦄ := by
  exact zeros_into_spec count

@[step]
theorem first_into_spec (l : Slice U32) (count : Usize) (h : count.val ≤ l.val.length) :
    math.naturals.first_into (alloc.vec.Vec.new U32) l count ⦃ r => r.val = l.val.take count.val ⦄ := by
  unfold math.naturals.first_into math.naturals.first_into_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × Usize) => count.val - p.2.val)
    (inv := fun p => p.2.val ≤ count.val ∧ p.1.val = l.val.take p.2.val)
  · rintro ⟨c, i⟩ ⟨hi, hl⟩
    unfold math.naturals.first_into_loop.body
    simp only at hi hl ⊢
    split_ifs with hc
    · have : c.val.length = i.val := by rw [hl, List.length_take]; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨i', hi'⟩
      have : i.val < l.val.length := by scalar_tac
      rw [hc', hl, hi', List.take_succ_eq_append_getElem this, hx]
      simp only [true_and]
      scalar_tac
    · simp only [spec_ok, hl]
      congr 1
      scalar_tac
  · simp

@[step]
theorem first_spec (l : Slice U32) (count : Usize) (h : count.val ≤ l.val.length) :
    math.naturals.first l count ⦃ r => r.val = l.val.take count.val ⦄ := by
  exact first_into_spec l count h

@[step]
theorem ends_in_zero_spec (l : Slice U32) (count : Usize) (h : count.val ≤ l.val.length) :
    math.naturals.ends_in_zero l count ⦃ r => r = true ↔
      ∃ h : 0 < count.val, l.val[count.val - 1].val = 0 ⦄ := by
  unfold math.naturals.ends_in_zero
  split_ifs with hc
  · step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    simp only [decide_eq_true_eq, ← hi, ← hx]
    constructor
    · intro h; exact ⟨by scalar_tac, by rw [h]; rfl⟩
    · rintro ⟨-, h⟩; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h; scalar_tac

@[step]
theorem significant_spec (l : Slice U32) :
    math.naturals.significant l ⦃ r => r.val ≤ l.val.length ∧ nat (l.val.take r.val) = nat l.val ∧
      NoZero (l.val.take r.val) ⦄ := by
  unfold math.naturals.significant math.naturals.significant_loop
  apply loop.spec_decr_nat
    (measure := fun (c : Usize) => c.val)
    (inv := fun c => c.val ≤ l.val.length ∧ nat (l.val.take c.val) = nat l.val)
  · rintro c ⟨hc, hv⟩
    unfold math.naturals.significant_loop.body
    step as ⟨b, hb⟩
    split_ifs with h
    · obtain ⟨h0, hz⟩ := hb.mp h
      step as ⟨c', hc'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [← hv, show c.val = c'.val + 1 by omega, nat_take_succ,
        limbAt_of_lt (show c'.val < l.val.length by omega)]
      simp only [hc', hz, Nat.mul_zero, Nat.add_zero]
    · simp only [spec_ok]
      refine ⟨hc, hv, fun hn => ?_⟩
      have h0 : 0 < c.val := by
        by_contra h0
        exact hn (by simp [show c.val = 0 by omega])
      rw [List.getLast_eq_getElem]
      intro hz
      refine h (hb.mpr ⟨h0, ?_⟩)
      simpa [Nat.min_eq_left hc] using hz
  · rw [show l.len.val = l.val.length by scalar_tac, List.take_length]
    simp

open Lemma.Link Lemma.Ir.Execution

abbrev NaturalRun := ∀ {M : Type}, plan.premises.TableBuffer M U32 → M →
    CopyTrace.Call math.naturals.Natural M

/-- All hosts see the same requests, prefixed by their caller's history.
A host that grants them receives the very same natural as the direct calculation. -/
def LimbCall (run : NaturalRun) (out : math.naturals.Natural) (events : List Event) : Prop :=
  ∀ {M : Type} {trace : CopyTrace M} {slot : plan.premises.TableBuffer M U32}
    {state : M} {prior : List Event}, trace.Fresh slot 4 → trace.live state prior →
    trace.Returns (prior ++ events) (run slot state) out

theorem LimbCall.direct {run : NaturalRun} {out events} (h : LimbCall run out events) :
    run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) () =
      ok (.Ok out, ()) :=
  CopyTrace.direct_ok (h (prior := []) (CopyTrace.direct_fresh U32 4) trivial)

theorem normal_checked (l : alloc.vec.Vec U32) :
    ∃ r, Natural.Wf r ∧ Natural.value r = nat l.val ∧
      LimbCall (fun slot state => math.naturals.try_normal slot state l) r
        (if r.limbs.val.length = l.val.length then [] else freshEvents r.limbs.val.length 4) := by
  obtain ⟨c, call, hc, hv, hw⟩ := spec_imp_exists (significant_spec l.deref)
  rw [deref_val] at hc hv hw
  by_cases same : c.val = l.val.length
  · rw [same, List.take_length] at hw
    refine ⟨⟨l⟩, hw, rfl, ?_⟩
    intro M trace slot state prior fresh here
    unfold math.naturals.try_normal
    have eq : c = l.len := by scalar_tac
    simp only [call, bind_ok, eq, ↓reduceIte, List.append_nil]
    exact CopyTrace.done _ here
  · obtain ⟨v, copy, hcopy⟩ := spec_imp_exists (first_into_spec l.deref c (by simpa using hc))
    rw [deref_val] at hcopy
    have size : v.val.length = c.val := by rw [hcopy,List.length_take,Nat.min_eq_left hc]
    refine ⟨⟨v⟩, by simpa only [Natural.Wf,hcopy] using hw,
      by simpa only [Natural.value,hcopy] using hv, ?_⟩
    intro M trace slot state prior fresh here
    have ne : c ≠ l.len := by scalar_tac
    unfold math.naturals.try_normal
    simp only [call, bind_ok, ne, size, same, ↓reduceIte]
    apply (fresh here c).map
    · intro next success
      simp only [success,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,copy]
    · intro next reason denied
      rw [denied]
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

@[step]
theorem normal_spec (l : alloc.vec.Vec U32) :
    math.naturals.normal l ⦃ r => Natural.Wf r ∧ Natural.value r = nat l.val ⦄ := by
  obtain ⟨r, wf, value, checked⟩ := normal_checked l
  unfold math.naturals.normal
  have call := checked.direct
  rw [call]
  simp only [bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

/-- Cloning limbs gives the same limbs. -/
@[step]
theorem limbs_clone (l : alloc.vec.Vec U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 l ⦃ r => r = l ⦄ := by
  rw [vec_clone (fun _ => rfl)]
  simp

@[step]
theorem natural_clone (a : math.naturals.Natural) :
    math.naturals.Natural.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  unfold math.naturals.Natural.Insts.CoreCloneClone.clone
  step as ⟨v, hv⟩
  rw [hv]

@[step]
theorem zero_spec : math.naturals.zero ⦃ r => Natural.Wf r ∧ Natural.value r = 0 ⦄ := by
  unfold math.naturals.zero
  simp [Natural.Wf, Natural.value, NoZero]

@[step]
theorem small_spec (x : U32) :
    math.naturals.small x ⦃ r => Natural.Wf r ∧ Natural.value r = x.val ⦄ := by
  unfold math.naturals.small
  step as ⟨l, hl⟩
  step as ⟨r, hr, hv⟩
  exact ⟨hr, by simp [hv, hl]⟩

@[step]
theorem one_natural_spec : math.naturals.one ⦃ r => Natural.Wf r ∧ Natural.value r = 1 ⦄ := by
  unfold math.naturals.one
  step*

/-- A work vector is filled without further growth. Normalisation can
then keep it, release it or request just the significant prefix. -/
theorem limb_work (run : NaturalRun) (capacity : Usize) (work : alloc.vec.Vec U32)
    (size : work.val.length = capacity.val)
    (build : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s next : M),
      slot.fresh s capacity = ok (.Ok (alloc.vec.Vec.new U32), next) →
      run slot s = math.naturals.try_normal slot next work)
    (stop : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s next : M) reason,
      slot.fresh s capacity = ok (.Err reason, next) →
      run slot s = ok (.Err reason, next)) :
    ∃ r, Natural.Wf r ∧ Natural.value r = nat work.val ∧
      r.limbs.val.length ≤ capacity.val ∧
      LimbCall run r (limbEvents capacity.val r.limbs.val.length) := by
  obtain ⟨r,wf,value,finish⟩ := normal_checked work
  rw [size] at finish
  have length : r.limbs.val.length ≤ capacity.val := by
    rw [Natural.length_iff wf, value, ← size]
    exact nat_lt _
  refine ⟨r,wf,value,length,?_⟩
  intro M trace slot state prior fresh here
  unfold limbEvents
  rw [← List.append_assoc]
  apply (fresh here capacity).thenCall
  · intro next success live
    simp only [build slot state next success]
    exact finish fresh live
  · exact stop slot state

theorem limb_capacity (x y : Usize) (fits : x.val + y.val ≤ Usize.max) :
    ∃ n, x.checked_add y = some n ∧ n.val = x.val + y.val := by
  have add := Usize.checked_add_bv_spec x y
  cases eq : x.checked_add y <;> rw [eq] at add
  · change Usize.max < x.val + y.val at add
    omega
  · exact ⟨_,rfl,add.2.1⟩

theorem from_u64_checked (x : U64) :
    ∃ r, Natural.Wf r ∧ Natural.value r = x.val ∧
      r.limbs.val.length ≤ 2 ∧
      LimbCall (fun slot state => math.naturals.try_from_u64 slot state x) r
        (limbEvents 2 r.limbs.val.length) := by
  obtain ⟨l,low,hl⟩ := spec_imp_exists (low_spec x)
  obtain ⟨v,push,hv⟩ := spec_imp_exists (with_spec (alloc.vec.Vec.new U32) l (by simp; scalar_tac))
  obtain ⟨h,div,hh⟩ := UScalar.div_spec x (y := 4294967296#u64) (by simp)
  obtain ⟨top,high,ht⟩ := spec_imp_exists (low_spec h)
  obtain ⟨w,save,hw⟩ := spec_imp_exists (with_spec v top (by simp [hv]; scalar_tac))
  have val : nat w.val = x.val := by
    have hx : x.val < base * base := by rw [base_eq]; scalar_tac
    have := Nat.div_lt_of_lt_mul hx
    rw [base_eq] at *
    simp only [hw,hv,hl,ht,hh,nat_append,nat_cons,nat_nil]
    simp [base_eq]
    omega
  rw [← val]
  apply limb_work _ 2#usize w (by simp [hw,hv])
  · intro M slot s next call
    simp only [math.naturals.try_from_u64,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,low,push,div,high,save]
  · intro M slot s next reason denied
    unfold math.naturals.try_from_u64
    rw [denied]
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

@[step]
theorem from_u64_spec (x : U64) :
    math.naturals.from_u64 x ⦃ r => Natural.Wf r ∧ Natural.value r = x.val ⦄ := by
  obtain ⟨r,wf,value,_,checked⟩ := from_u64_checked x
  have call := checked.direct
  simp only [math.naturals.from_u64,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

@[step]
theorem is_zero_spec {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.is_zero a ⦃ r => r = true ↔ Natural.value a = 0 ⦄ := by
  unfold math.naturals.is_zero
  step as ⟨b, hb⟩
  rw [hb, Natural.value, ← ha.eq_nil]
  simp

@[step]
theorem is_one_spec {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.is_one a ⦃ r => r = true ↔ Natural.value a = 1 ⦄ := by
  unfold math.naturals.is_one
  obtain ⟨o, ho, hw, hv⟩ := spec_imp_exists one_natural_spec
  simp only
  split_ifs with h
  · have h1 : a.limbs.val.length = 1 := by scalar_tac
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    step as ⟨y, hy⟩
    have : y = x := by simpa [hx] using hy
    simp only [this, decide_eq_true_eq, Natural.value, hx, nat_cons, nat_nil]
    constructor
    · rintro rfl; rfl
    · intro h; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro hv
    have h1 := (Natural.length_iff ha (k := 1)).mpr (by rw [hv]; decide)
    have h0 : a.limbs.val.length ≠ 0 := by
      intro h0
      rw [Natural.value, List.eq_nil_of_length_eq_zero h0] at hv
      simp at hv
    scalar_tac

/-! ### Order -/

/-- What an order says of two numbers. -/
def OrderOf {α : Type} [LT α] (a b : α) : math.orders.Order → Prop
  | .Less => a < b
  | .Equal => a = b
  | .Greater => b < a

@[step]
theorem same_before_spec (a b : Slice U32) (count : Usize) (ha : count.val ≤ a.val.length)
    (hb : count.val ≤ b.val.length) :
    math.naturals.same_before a b count ⦃ r => r = true ↔
      0 < count.val ∧ limbAt a.val (count.val - 1) = limbAt b.val (count.val - 1) ⦄ := by
  unfold math.naturals.same_before
  split_ifs with hc
  · step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [limbAt_of_lt (by scalar_tac), limbAt_of_lt (by scalar_tac)]
    simp only [decide_eq_true_eq, ← hi, ← hx, ← hy]
    constructor
    · rintro rfl; exact ⟨by scalar_tac, rfl⟩
    · rintro ⟨-, h⟩; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro h; scalar_tac

/-- Where two numbers of one length differ first, from the end. -/
@[step]
theorem differing_spec (a b : Slice U32) (hl : a.val.length = b.val.length) :
    math.naturals.differing a b ⦃ r => r.val ≤ a.val.length ∧
      nat (a.val.drop r.val) = nat (b.val.drop r.val) ∧
      (0 < r.val → limbAt a.val (r.val - 1) ≠ limbAt b.val (r.val - 1)) ⦄ := by
  unfold math.naturals.differing math.naturals.differing_loop
  apply loop.spec_decr_nat
    (measure := fun (c : Usize) => c.val)
    (inv := fun c => c.val ≤ a.val.length ∧ nat (a.val.drop c.val) = nat (b.val.drop c.val))
  · rintro c ⟨hc, hv⟩
    unfold math.naturals.differing_loop.body
    step as ⟨s, hs⟩
    split_ifs with h
    · obtain ⟨h0, hz⟩ := hs.mp h
      step as ⟨c', hc'⟩
      refine ⟨by omega, ?_, by omega⟩
      have ha : c.val - 1 < a.val.length := by omega
      have hb : c.val - 1 < b.val.length := by omega
      rw [limbAt_of_lt ha, limbAt_of_lt hb] at hz
      rw [hc', nat_drop _ ha, nat_drop _ hb, hz, show c.val - 1 + 1 = c.val by omega, hv]
    · simp only [spec_ok]
      exact ⟨hc, hv, fun h0 he => h (hs.mpr ⟨h0, he⟩)⟩
  · have : (Slice.len a).val = a.val.length := by scalar_tac
    rw [this, List.drop_length, hl, List.drop_length]
    simp

/-- The limb at a position decides, when the ones after it are the same. -/
theorem nat_lt_of_limb {a b : List U32} {i : ℕ} (hd : nat (a.drop (i + 1)) = nat (b.drop (i + 1)))
    (h : limbAt a i < limbAt b i) : nat a < nat b := by
  rw [nat_take_drop a (i + 1), nat_take_drop b (i + 1), hd, nat_take_succ, nat_take_succ]
  have h1 : nat (a.take i) < base ^ i := by
    refine lt_of_lt_of_le (nat_lt _) (Nat.pow_le_pow_right base_pos ?_)
    simp
  have h2 : base ^ i * (limbAt a i + 1) ≤ base ^ i * limbAt b i := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

@[step]
theorem compare_same_spec (a b : Slice U32) (hl : a.val.length = b.val.length) :
    math.naturals.compare_same a b ⦃ r => OrderOf (nat a.val) (nat b.val) r ⦄ := by
  unfold math.naturals.compare_same
  step as ⟨c, hc, hv, hd⟩
  split_ifs with h
  · simp only [spec_ok, OrderOf]
    rw [h] at hv
    simpa using hv
  · step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have h0 : 0 < c.val := by scalar_tac
    have hd := hd h0
    have hai : i.val < a.val.length := by omega
    have hbi : i.val < b.val.length := by omega
    rw [show c.val = i.val + 1 by omega] at hv
    have hxa : limbAt a.val i.val = x.val := by rw [limbAt_of_lt hai, hx]
    have hyb : limbAt b.val i.val = y.val := by rw [limbAt_of_lt hbi, hy]
    rw [← hi, hxa, hyb] at hd
    unfold math.orders.compare_words
    split_ifs with h1 h2
    · rw [spec_ok]
      exact nat_lt_of_limb hv (by rw [hxa, hyb]; scalar_tac)
    · exact absurd (by rw [h2]) hd
    · rw [spec_ok]
      exact nat_lt_of_limb hv.symm (by rw [hxa, hyb]; scalar_tac)

@[step]
theorem compare_natural_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.compare a b ⦃ r => OrderOf (Natural.value a) (Natural.value b) r ⦄ := by
  unfold math.naturals.compare
  simp only
  split_ifs with h1 h2
  · have : a.limbs.val.length < b.limbs.val.length := by scalar_tac
    rw [spec_ok]
    exact NoZero.lt hb this
  · have := compare_same_spec (alloc.vec.Vec.deref a.limbs) (alloc.vec.Vec.deref b.limbs)
      (by rw [deref_val, deref_val]; scalar_tac)
    rw [deref_val, deref_val] at this
    exact this
  · have : b.limbs.val.length < a.limbs.val.length := by scalar_tac
    rw [spec_ok]
    exact NoZero.lt ha this

/-! ### Sums, differences and products -/

@[step]
theorem add_scaled_spec (work : alloc.vec.Vec U32) (other : Slice U32) (factor : U32)
    (offset count : Usize) (start : U32) (h : offset.val + count.val ≤ work.val.length) :
    math.naturals.add_scaled work other factor offset count start ⦃ r carry =>
      r.val.length = work.val.length ∧
      r.val.drop (offset.val + count.val) = work.val.drop (offset.val + count.val) ∧
      nat r.val + base ^ (offset.val + count.val) * carry.val = nat work.val +
        base ^ offset.val * (factor.val * nat (other.val.take count.val) + start.val) ⦄ := by
  unfold math.naturals.add_scaled math.naturals.add_scaled_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × U32 × Usize) => count.val - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ count.val ∧ p.1.val.length = work.val.length ∧
      p.1.val.drop (offset.val + count.val) = work.val.drop (offset.val + count.val) ∧
      nat p.1.val + base ^ (offset.val + p.2.2.val) * p.2.1.val = nat work.val +
        base ^ offset.val * (factor.val * nat (other.val.take p.2.2.val) + start.val))
  · rintro ⟨w, c, i⟩ ⟨hi, hl, hd, hv⟩
    unfold math.naturals.add_scaled_loop.body
    simp only at hi hl hd hv ⊢
    split_ifs with hc
    · have hci : i.val < count.val := by scalar_tac
      step as ⟨k, hk⟩
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨s, d, hs⟩
      step as ⟨z, back, hz, hb⟩
      step as ⟨i', hi'⟩
      have hkl : k.val < w.val.length := by omega
      have hset := nat_set w.val hkl s
      rw [hb]
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      refine ⟨by omega, hl, ?_, ?_, by omega⟩
      · rw [List.drop_set_of_lt (by omega), hd]
      · rw [hi', nat_take_succ, ← hy]
        rw [← hx] at hset
        rw [← Nat.add_assoc, Nat.pow_succ]
        rw [hk, Nat.pow_add] at hset
        rw [hk]
        rw [Nat.pow_add] at hv ⊢
        linear_combination hset + hv + base ^ offset.val * base ^ i.val * hs
    · simp only [spec_ok]
      have hci : i.val = count.val := by scalar_tac
      rw [hci] at hv
      exact ⟨hl, hd, hv⟩
  · simp

@[step]
theorem subtract_scaled_spec (work : alloc.vec.Vec U32) (other : Slice U32) (factor : U32)
    (offset count : Usize) (h : offset.val + count.val ≤ work.val.length) :
    math.naturals.subtract_scaled work other factor offset count ⦃ r borrow =>
      r.val.length = work.val.length ∧
      r.val.drop (offset.val + count.val) = work.val.drop (offset.val + count.val) ∧
      nat r.val + base ^ offset.val * (factor.val * nat (other.val.take count.val)) =
        nat work.val + base ^ (offset.val + count.val) * borrow.val ⦄ := by
  unfold math.naturals.subtract_scaled math.naturals.subtract_scaled_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × U32 × Usize) => count.val - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ count.val ∧ p.1.val.length = work.val.length ∧
      p.1.val.drop (offset.val + count.val) = work.val.drop (offset.val + count.val) ∧
      nat p.1.val + base ^ offset.val * (factor.val * nat (other.val.take p.2.2.val)) =
        nat work.val + base ^ (offset.val + p.2.2.val) * p.2.1.val)
  · rintro ⟨w, c, i⟩ ⟨hi, hl, hd, hv⟩
    unfold math.naturals.subtract_scaled_loop.body
    simp only at hi hl hd hv ⊢
    split_ifs with hc
    · have hci : i.val < count.val := by scalar_tac
      step as ⟨k, hk⟩
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨s, d, hs⟩
      step as ⟨z, back, hz, hb⟩
      step as ⟨i', hi'⟩
      have hkl : k.val < w.val.length := by omega
      have hset := nat_set w.val hkl s
      rw [hb]
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      refine ⟨by omega, hl, ?_, ?_, by omega⟩
      · rw [List.drop_set_of_lt (by omega), hd]
      · rw [hi', nat_take_succ, ← hy]
        rw [← hx] at hset
        rw [← Nat.add_assoc, Nat.pow_succ]
        rw [hk, Nat.pow_add] at hset
        rw [hk]
        rw [Nat.pow_add] at hv ⊢
        linear_combination hset + hv + base ^ offset.val * base ^ i.val * hs
    · simp only [spec_ok]
      have hci : i.val = count.val := by scalar_tac
      rw [hci] at hv
      exact ⟨hl, hd, hv⟩
  · simp

@[step]
theorem scale_spec (a : Slice U32) (factor more : U32) (h : a.val.length < Usize.max) :
    math.naturals.scale a factor more ⦃ r => Natural.Wf r ∧
      Natural.value r = factor.val * nat a.val + more.val ⦄ := by
  unfold math.naturals.scale
  step as ⟨z, hz⟩
  step as ⟨w, c, hl, _, hv⟩
  have hzl : z.val.length = a.val.length := by simp [hz]
  step as ⟨l, hl'⟩
  step as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, hl', nat_concat, hl, hzl]
  simpa [hz, nat_replicate] using hv

theorem copy_limbs (v : alloc.vec.Vec U32) :
    math.naturals.first_into (alloc.vec.Vec.new U32) v.deref v.len = ok v := by
  obtain ⟨copy,call,eq⟩ := spec_imp_exists (first_into_spec v.deref v.len (by simp [deref_val]))
  have h : copy = v := alloc.vec.Vec.ext _ _ (by simpa [deref_val] using eq)
  exact h ▸ call

theorem add_shorter_checked {a b : math.naturals.Natural} (h : b.limbs.val.length ≤ a.limbs.val.length)
    (hm : a.limbs.val.length < Usize.max) :
    ∃ r, Natural.Wf r ∧ Natural.value r = Natural.value a + Natural.value b ∧
      r.limbs.val.length ≤ a.limbs.val.length + 1 ∧
      LimbCall (fun slot state => math.naturals.add_shorter slot state a b) r
        (limbEvents (a.limbs.val.length + 1) r.limbs.val.length) := by
  obtain ⟨capacity,inc,size⟩ := limb_capacity a.limbs.len 1#usize (by simp; omega)
  simp at size
  obtain ⟨⟨w,c⟩,sum,hl,_,hv⟩ := spec_imp_exists
    (add_scaled_spec a.limbs b.limbs.deref 1#u32 0#usize a.limbs.len 0#u32 (by simp))
  obtain ⟨l,push,hl'⟩ := spec_imp_exists (with_spec w c (by simpa [hl] using hm))
  have val : nat l.val = Natural.value a + Natural.value b := by
    rw [hl',nat_concat,hl]
    simpa [Natural.value,deref_val,List.take_of_length_le h] using hv
  rw [← val, ← size]
  apply limb_work _ capacity l (by simp [hl',hl,size])
  · intro M slot s next call
    simp only [math.naturals.add_shorter,inc,lift,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,copy_limbs,sum,push]
  · intro M slot s next reason denied
    simp only [math.naturals.add_shorter,inc,lift,denied,bind_ok,uncurry]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem add_checked (a b : math.naturals.Natural) (ha : a.limbs.val.length < Usize.max)
    (hb : b.limbs.val.length < Usize.max) :
    ∃ r, Natural.Wf r ∧ Natural.value r = Natural.value a + Natural.value b ∧
      r.limbs.val.length ≤ max a.limbs.val.length b.limbs.val.length + 1 ∧
      LimbCall (fun slot state => math.naturals.try_add slot state a b) r
        (addLimbEvents a.limbs.val.length b.limbs.val.length r.limbs.val.length) := by
  by_cases lt : a.limbs.val.length < b.limbs.val.length
  · have cmp : a.limbs.len < b.limbs.len := by scalar_tac
    simpa only [math.naturals.try_add,cmp,↓reduceIte,addLimbEvents,max_eq_right lt.le,
      Nat.add_comm (Natural.value a)] using add_shorter_checked (a := b) (b := a) lt.le hb
  · have cmp : ¬ a.limbs.len < b.limbs.len := by scalar_tac
    simpa only [math.naturals.try_add,cmp,↓reduceIte,addLimbEvents,max_eq_left (le_of_not_gt lt)]
      using add_shorter_checked (a := a) (b := b) (le_of_not_gt lt) ha

@[step]
theorem add_natural_spec (a b : math.naturals.Natural) (ha : a.limbs.val.length < Usize.max)
    (hb : b.limbs.val.length < Usize.max) : math.naturals.add a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a + Natural.value b ⦄ := by
  obtain ⟨r,wf,value,_,checked⟩ := add_checked a b ha hb
  have call := checked.direct
  simp only [math.naturals.add,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

@[step]
theorem double_spec (a : math.naturals.Natural) (ha : a.limbs.val.length < Usize.max) :
    math.naturals.double a ⦃ r => Natural.Wf r ∧ Natural.value r = 2 * Natural.value a ⦄ := by
  unfold math.naturals.double
  step as ⟨r, hr, hv⟩
  · rw [deref_val]; exact ha
  exact ⟨hr, by simpa [Natural.value] using hv⟩

theorem subtract_checked {a b : math.naturals.Natural} (hb : Natural.Wf b)
    (h : Natural.value b ≤ Natural.value a) :
    ∃ r, Natural.Wf r ∧ Natural.value r = Natural.value a - Natural.value b ∧
      r.limbs.val.length ≤ a.limbs.val.length ∧
      LimbCall (fun slot state => math.naturals.try_subtract slot state a b) r
        (subtractLimbEvents a.limbs.val.length r.limbs.val.length) := by
  obtain ⟨⟨w,c⟩,sub,hl,_,hv⟩ := spec_imp_exists
    (subtract_scaled_spec a.limbs b.limbs.deref 1#u32 0#usize a.limbs.len (by simp))
  have val : nat w.val = Natural.value a - Natural.value b := by
    have hbl : b.limbs.val.length ≤ a.limbs.val.length := hb.length_le (lt_of_le_of_lt h (nat_lt _))
    have hw := nat_lt w.val
    simp only [alloc.vec.Vec.len_val, deref_val, List.take_of_length_le hbl] at hv
    unfold Natural.value at *
    rw [hl] at hw
    have hv : nat w.val + nat b.limbs.val =
        nat a.limbs.val + base ^ a.limbs.val.length * c.val := by simpa using hv
    have hc : c.val = 0 := by
      by_contra hc
      have : base ^ a.limbs.val.length * 1 ≤ base ^ a.limbs.val.length * c.val :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [hc] at hv
    omega

  rw [← val]
  unfold subtractLimbEvents
  apply limb_work _ a.limbs.len w (by simp [hl])
  · intro M slot s next call
    simp only [math.naturals.try_subtract,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,copy_limbs,sub]
  · intro M slot s next reason denied
    unfold math.naturals.try_subtract
    simp only [denied, bind_ok, uncurry]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

@[step]
theorem subtract_natural_spec {a b : math.naturals.Natural} (hb : Natural.Wf b)
    (h : Natural.value b ≤ Natural.value a) : math.naturals.subtract a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a - Natural.value b ⦄ := by
  obtain ⟨r,wf,value,_,checked⟩ := subtract_checked hb h
  have call := checked.direct
  simp only [math.naturals.subtract,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

@[step]
theorem product_spec (a b : Slice U32) (h : a.val.length + b.val.length ≤ Usize.max) :
    math.naturals.product (alloc.vec.Vec.new U32) a b ⦃ r =>
      r.val.length = a.val.length + b.val.length ∧ nat r.val = nat a.val * nat b.val ⦄ := by
  unfold math.naturals.product math.naturals.product_loop
  step as ⟨z, hz⟩
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × Usize) => a.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ a.val.length ∧ p.1.val.length = p.2.val + b.val.length ∧
      nat p.1.val = nat (a.val.take p.2.val) * nat b.val)
  · rintro ⟨s, i⟩ ⟨hi, hl, hv⟩
    unfold math.naturals.product_loop.body
    simp only at hi hl hv ⊢
    split_ifs with hc
    · have hci : i.val < a.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨w, c, hwl, _, hwv⟩
      step as ⟨l, hl'⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hl', List.length_append, hwl, hl, hi']
        simp
        omega
      · rw [hl', hi', nat_concat, hwl, hl, nat_take_succ, limbAt_of_lt hci, ← hx]
        have hb : b.len.val = b.val.length := by simp
        rw [hb, List.take_length, hv] at hwv
        rw [hwv]
        simp
        ring
    · have hci : i.val = a.val.length := by scalar_tac
      rw [hci, List.take_length] at hv
      simp only [spec_ok, hv, hl, hci, and_self]
  · simp [hz, nat_replicate]

theorem multiply_checked (a b : math.naturals.Natural)
    (h : a.limbs.val.length + b.limbs.val.length ≤ Usize.max) :
    ∃ r, Natural.Wf r ∧ Natural.value r = Natural.value a * Natural.value b ∧
      r.limbs.val.length ≤ a.limbs.val.length + b.limbs.val.length ∧
      LimbCall (fun slot state => math.naturals.try_multiply slot state a b) r
        (productLimbEvents a.limbs.val.length b.limbs.val.length r.limbs.val.length) := by
  obtain ⟨capacity,inc,size⟩ := limb_capacity a.limbs.len b.limbs.len (by simpa using h)
  simp only [alloc.vec.Vec.len_val] at size
  obtain ⟨l,prod,hl,val⟩ := spec_imp_exists
    (product_spec a.limbs.deref b.limbs.deref (by simpa [deref_val] using h))
  rw [deref_val,deref_val] at hl val
  change nat l.val = Natural.value a * Natural.value b at val
  unfold productLimbEvents
  rw [← val, ← size]
  apply limb_work _ capacity l (hl.trans size.symm)
  · intro M slot s next call
    simp only [math.naturals.try_multiply,inc,lift,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,prod]
  · intro M slot s next reason denied
    simp only [math.naturals.try_multiply,inc,lift,denied,bind_ok,uncurry]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

@[step]
theorem multiply_natural_spec (a b : math.naturals.Natural)
    (h : a.limbs.val.length + b.limbs.val.length ≤ Usize.max) :
    math.naturals.multiply a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a * Natural.value b ⦄ := by
  obtain ⟨r,wf,value,_,checked⟩ := multiply_checked a b h
  have call := checked.direct
  simp only [math.naturals.multiply,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

/-! ### Division -/

theorem divide_small_spec (a : Slice U32) (d : U32) (hd : 0 < d.val) :
    math.naturals.divide_small a d ⦃ q r => Natural.Wf q ∧
      Natural.value q * d.val + r.val = nat a.val ∧ r.val < d.val ⦄ := by
  unfold math.naturals.divide_small
  step as ⟨z, hz⟩
  have hz : z.val = a.val := by simpa using hz
  have hloop : math.naturals.divide_small_loop d z 0#u32 a.len ⦃ w r =>
      nat w.val * d.val + r.val = nat a.val ∧ r.val < d.val ⦄ := by
    unfold math.naturals.divide_small_loop
    apply loop.spec_decr_nat
      (measure := fun (p : alloc.vec.Vec U32 × U32 × Usize) => p.2.2.val)
      (inv := fun p => p.2.2.val ≤ a.val.length ∧ p.1.val.length = a.val.length ∧
        p.1.val.take p.2.2.val = a.val.take p.2.2.val ∧ p.2.1.val < d.val ∧
        nat (p.1.val.drop p.2.2.val) * d.val + p.2.1.val = nat (a.val.drop p.2.2.val))
    · rintro ⟨w, r, i⟩ ⟨hi, hl, ht, hr, hv⟩
      unfold math.naturals.divide_small_loop.body
      simp only at hi hl ht hr hv ⊢
      split_ifs with hc
      · have hci : 0 < i.val := by scalar_tac
        step as ⟨k, hk⟩
        step as ⟨x, hx⟩
        step as ⟨q, r', hq, hr'⟩
        step as ⟨y, back, hy, hb⟩
        have hkw : k.val < w.val.length := by omega
        have hka : k.val < a.val.length := by omega
        have hxa : x = a.val[k.val] := by
          have h1 : (w.val.take i.val)[k.val]'(by simp; omega) =
              (a.val.take i.val)[k.val]'(by simp; omega) := by simp only [ht]
          simpa [← hx] using h1
        rw [hb]
        simp only [alloc.vec.Vec.set_val_eq, List.length_set]
        refine ⟨by omega, hl, ?_, hr', ?_, by omega⟩
        · rw [List.take_set_of_le (by omega)]
          have := congrArg (List.take k.val) ht
          simpa [List.take_take, show min k.val i.val = k.val by omega] using this
        · rw [nat_drop _ (by simpa using hkw), nat_drop _ hka,
            show k.val + 1 = i.val by omega, List.getElem_set_self,
            List.drop_set_of_lt (by omega), ← hxa]
          linear_combination hq + base * hv
      · have hci : i.val = 0 := by scalar_tac
        rw [spec_ok]
        rw [hci] at hv
        exact ⟨by simpa using hv, hr⟩
    · simp [hz, hd]
  step with hloop as ⟨w, r, hw, hr⟩
  step as ⟨n, hn, hnv⟩
  exact ⟨hn, by rw [hnv]; exact hw, hr⟩

theorem estimate_spec (work : Slice U32) (top : U32) (position : Usize) (ht : 0 < top.val)
    (h0 : 0 < position.val) (h : position.val < work.val.length) :
    math.naturals.estimate work top position ⦃ r => r.val =
      min ((limbAt work.val position.val * base + limbAt work.val (position.val - 1)) / top.val)
        (base - 1) ⦄ := by
  unfold math.naturals.estimate
  step as ⟨x, hx⟩
  have hxb := limb_lt x
  rw [base_eq] at hxb
  step as ⟨x', hx'⟩
  have hx' : x'.val = x.val := by simp [hx']
  step as ⟨p, hp⟩
  step as ⟨i, hi⟩
  step as ⟨y, hy⟩
  have hyb := limb_lt y
  rw [base_eq] at hyb
  step as ⟨y', hy'⟩
  have hy' : y'.val = y.val := by simp [hy']
  step as ⟨s, hs⟩
  step as ⟨t, ht'⟩
  have ht' : t.val = top.val := by simp [ht']
  step as ⟨d, hd⟩
  rw [limbAt_of_lt h, limbAt_of_lt (show position.val - 1 < work.val.length by omega)]
  have he : (work.val[position.val].val * base + work.val[position.val - 1].val) / top.val
      = d.val := by
    rw [hd, hs, hp, hy', ht', hx', hy, hx]
    simp only [hi, base_eq]
  rw [he]
  split_ifs with hc
  · simp only [spec_ok]
    have : base - 1 ≤ d.val := by rw [base_eq]; scalar_tac
    rw [Nat.min_eq_right this]
    rfl
  · have : d.val ≤ base - 1 := by rw [base_eq]; scalar_tac
    step as ⟨r, hr⟩
    rw [Nat.min_eq_left this, hr, Nat.mod_eq_of_lt]
    have := base_pos
    omega

theorem correct_spec (work : alloc.vec.Vec U32) (divisor : Slice U32) (offset : Usize)
    (digit borrow : U32) {total : ℕ}
    (hl : offset.val + divisor.val.length + 1 ≤ work.val.length)
    (hz : nat (work.val.drop (offset.val + divisor.val.length + 1)) = 0)
    (he : nat work.val + base ^ offset.val * (digit.val * nat divisor.val) =
      total + base ^ (offset.val + divisor.val.length + 1) * borrow.val)
    (hd : total < base ^ offset.val * ((digit.val + 1) * nat divisor.val)) :
    math.naturals.correct work divisor offset digit borrow ⦃ r d =>
      r.val.length = work.val.length ∧
      nat r.val + base ^ offset.val * (d.val * nat divisor.val) = total ∧
      nat r.val < base ^ offset.val * nat divisor.val ⦄ := by
  unfold math.naturals.correct
  step as ⟨count, hcount⟩
  unfold math.naturals.correct_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × U32 × U32) => p.2.1.val)
    (inv := fun p => p.1.val.length = work.val.length ∧
      nat (p.1.val.drop (offset.val + divisor.val.length + 1)) = 0 ∧
      nat p.1.val + base ^ offset.val * (p.2.1.val * nat divisor.val) =
        total + base ^ (offset.val + divisor.val.length + 1) * p.2.2.val ∧
      total < base ^ offset.val * ((p.2.1.val + 1) * nat divisor.val))
  · rintro ⟨w, d, b⟩ ⟨hwl, hwz, hwe, hwd⟩
    unfold math.naturals.correct_loop.body
    simp only at hwl hwz hwe hwd ⊢
    have hwlt := nat_lt_of_drop hwz
    split_ifs with hc
    · have hb : 0 < b.val := by scalar_tac
      step as ⟨n, c, hnl, hnd, hne⟩
      have hcv : count.val = divisor.val.length + 1 := by simpa using hcount
      rw [hcv, ← Nat.add_assoc] at hnd hne
      have htake : divisor.val.take (divisor.val.length + 1) = divisor.val :=
        List.take_of_length_le (by omega)
      rw [htake] at hne
      have hne : nat n.val + base ^ (offset.val + divisor.val.length + 1) * c.val =
          nat w.val + base ^ offset.val * nat divisor.val := by simpa using hne
      have hdv : base ^ offset.val * nat divisor.val <
          base ^ (offset.val + divisor.val.length + 1) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_succ]
        refine Nat.mul_lt_mul_of_pos_left ?_ (pow_base_pos _)
        have := nat_lt divisor.val
        have := base_pos
        nlinarith
      have hc1 : c.val ≤ 1 := by
        by_contra hc1
        have : base ^ (offset.val + divisor.val.length + 1) * 2 ≤
          base ^ (offset.val + divisor.val.length + 1) * c.val := Nat.mul_le_mul_left _ (by omega)
        omega
      have hb1 : base ^ (offset.val + divisor.val.length + 1) * 1 ≤
          base ^ (offset.val + divisor.val.length + 1) * b.val := Nat.mul_le_mul_left _ hb
      have htot : total < base ^ offset.val * (d.val * nat divisor.val) := by omega
      have hd0 : 0 < d.val := by
        by_contra hd0
        rw [show d.val = 0 by omega] at htot
        simp at htot
      step as ⟨d', hd'⟩
      step as ⟨b', hb'⟩
      refine ⟨by omega, by rw [hnd, hwz], ?_, ?_, by omega⟩
      · have h1 : d.val = d'.val + 1 := by omega
        have h2 : b.val = b'.val + c.val := by omega
        rw [h1, h2] at hwe
        linear_combination hwe + hne
      · rw [show d'.val + 1 = d.val by omega]
        exact htot
    · have hb : b.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [hb, Nat.mul_zero, Nat.add_zero] at hwe
      refine ⟨hwl, hwe, ?_⟩
      rw [← hwe, Nat.add_mul, Nat.mul_add, Nat.one_mul] at hwd
      omega
  · exact ⟨rfl, hz, he, hd⟩

/-- The estimate of a digit is never too small. -/
theorem estimate_enough {w v : List U32} {o : ℕ} (hn : 0 < v.length)
    (hl : o + v.length < w.length) (hw : nat w < base ^ (o + 1) * nat v)
    (ht : 0 < limbAt v (v.length - 1)) :
    nat w < base ^ o * ((min ((limbAt w (o + v.length) * base + limbAt w (o + v.length - 1)) /
      limbAt v (v.length - 1)) (base - 1) + 1) * nat v) := by
  have hb := base_pos
  rcases min_choice ((limbAt w (o + v.length) * base + limbAt w (o + v.length - 1)) /
      limbAt v (v.length - 1)) (base - 1) with h | h
  · rw [h]
    obtain ⟨m, hm⟩ : ∃ m, v.length = m + 1 := ⟨v.length - 1, by omega⟩
    rw [hm] at ht ⊢
    rw [show o + (m + 1) - 1 = o + m by omega, show m + 1 - 1 = m by omega] at *
    have hz : nat (w.drop (o + m + 2)) = 0 := by
      apply nat_drop_eq_zero
      refine hw.trans ?_
      have := nat_lt v
      rw [hm] at this
      rw [show o + m + 2 = (o + 1) + (m + 1) by omega,
        Nat.pow_add base (o + 1)]
      exact Nat.mul_lt_mul_of_pos_left this (pow_base_pos _)
    have hw1 : nat w < base ^ (o + m) *
        (limbAt w (o + (m + 1)) * base + limbAt w (o + m) + 1) := by
      have h1 : nat (w.drop (o + m)) = limbAt w (o + (m + 1)) * base + limbAt w (o + m) := by
        rw [nat_drop w (show o + m < w.length by omega),
          nat_drop w (show o + m + 1 < w.length by omega), hz,
          limbAt_of_lt (show o + (m + 1) < w.length by omega),
          limbAt_of_lt (show o + m < w.length by omega)]
        simp only [Nat.mul_zero, Nat.add_zero, ← Nat.add_assoc]
        ring
      rw [nat_take_drop w (o + m), h1, Nat.mul_add _ _ 1, Nat.mul_one]
      have : nat (w.take (o + m)) < base ^ (o + m) := by
        refine lt_of_lt_of_le (nat_lt _) (Nat.pow_le_pow_right base_pos ?_)
        simp
      omega
    generalize limbAt w (o + (m + 1)) * base + limbAt w (o + m) = t at *
    have h2 : t + 1 ≤ (t / limbAt v m + 1) * limbAt v m := by
      have := Nat.div_add_mod t (limbAt v m)
      have := Nat.mod_lt t ht
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hv : base ^ m * limbAt v m ≤ nat v := by
      have := nat_take_succ v m
      rw [List.take_of_length_le (by omega)] at this
      omega
    calc nat w < base ^ (o + m) * (t + 1) := hw1
      _ ≤ base ^ (o + m) * ((t / limbAt v m + 1) * limbAt v m) := Nat.mul_le_mul_left _ h2
      _ = base ^ o * ((t / limbAt v m + 1) * (base ^ m * limbAt v m)) := by
        rw [Nat.pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
  · rw [h, Nat.sub_add_cancel hb, ← Nat.mul_assoc, ← Nat.pow_succ]
    exact hw

theorem divide_digit_spec (work : alloc.vec.Vec U32) (divisor : Slice U32) (offset : Usize)
    (hn : 0 < divisor.val.length)
    (hl : offset.val + divisor.val.length + 1 ≤ work.val.length)
    (hw : nat work.val < base ^ (offset.val + 1) * nat divisor.val)
    (ht : 0 < limbAt divisor.val (divisor.val.length - 1)) :
    math.naturals.divide_digit work divisor offset ⦃ r d =>
      r.val.length = work.val.length ∧
      nat r.val + base ^ offset.val * (d.val * nat divisor.val) = nat work.val ∧
      nat r.val < base ^ offset.val * nat divisor.val ⦄ := by
  unfold math.naturals.divide_digit
  have hwl : work.val.length ≤ Usize.max := work.property
  simp only
  step as ⟨i, hi⟩
  step as ⟨top, htop⟩
  have hi : i.val = divisor.val.length - 1 := by simpa using hi
  have htop : limbAt divisor.val (divisor.val.length - 1) = top.val := by
    rw [limbAt_of_lt (by omega), htop]
    simp only [hi]
  rw [htop] at ht
  step as ⟨p, hp⟩
  have hp : p.val = offset.val + divisor.val.length := by simpa using hp
  have hes := estimate_spec (alloc.vec.Vec.deref work) top p ht (by omega)
    (by rw [deref_val]; omega)
  step with hes as ⟨digit, hdigit⟩
  step as ⟨count, hcount⟩
  have hcount : count.val = divisor.val.length + 1 := by simpa using hcount
  step as ⟨w, b, hwl', hwd, hwe⟩
  have hen := estimate_enough hn (by omega) hw (by rw [htop]; exact ht)
  rw [deref_val, hp] at hdigit
  rw [htop, ← hdigit] at hen
  rw [hcount, ← Nat.add_assoc] at hwd hwe
  rw [List.take_of_length_le (by omega)] at hwe
  have hz : nat (work.val.drop (offset.val + divisor.val.length + 1)) = 0 := by
    apply nat_drop_eq_zero
    refine hw.trans ?_
    rw [show offset.val + divisor.val.length + 1 = (offset.val + 1) + divisor.val.length by omega,
      Nat.pow_add base (offset.val + 1)]
    exact Nat.mul_lt_mul_of_pos_left (nat_lt _) (pow_base_pos _)
  have hcs := correct_spec w divisor offset digit b (total := nat work.val)
    (by omega) (by rw [hwd, hz]) hwe hen
  rw [hwl'] at hcs
  exact hcs

theorem NoZero.top {l : List U32} (h : NoZero l) (hn : 0 < l.length) :
    0 < limbAt l (l.length - 1) := by
  have := h (List.ne_nil_of_length_pos hn)
  rw [List.getLast_eq_getElem] at this
  rw [limbAt_of_lt (by omega)]
  omega

theorem divide_digits_spec (work : alloc.vec.Vec U32) (divisor : Slice U32) {m : ℕ}
    (hn : 0 < divisor.val.length) (hl : work.val.length = m + divisor.val.length)
    (hw : nat work.val < base ^ m * nat divisor.val)
    (ht : 0 < limbAt divisor.val (divisor.val.length - 1)) :
    math.naturals.divide_digits work divisor ⦃ q r =>
      nat q.val * nat divisor.val + nat r.val = nat work.val ∧ nat r.val < nat divisor.val ⦄ := by
  unfold math.naturals.divide_digits
  simp only
  step as ⟨o, ho⟩
  step as ⟨z, hz⟩
  have ho : o.val = m := by simp at ho; omega
  rw [ho] at hz
  unfold math.naturals.divide_digits_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32) => p.2.1.val)
    (inv := fun p => p.2.1.val ≤ m ∧ p.1.val.length = work.val.length ∧
      p.2.2.val.length = m ∧ nat p.1.val < base ^ p.2.1.val * nat divisor.val ∧
      nat (p.2.2.val.take p.2.1.val) = 0 ∧
      nat p.2.2.val * nat divisor.val + nat p.1.val = nat work.val)
  · rintro ⟨w, o, q⟩ ⟨hom, hwl, hql, hwv, hq0, he⟩
    unfold math.naturals.divide_digits_loop.body
    simp only at hom hwl hql hwv hq0 he ⊢
    split_ifs with hc
    · have h0 : 0 < o.val := by scalar_tac
      step as ⟨o', ho'⟩
      have hoo : o.val = o'.val + 1 := by omega
      have hds := divide_digit_spec w divisor o' hn (by omega) (by rw [← hoo]; exact hwv) ht
      step with hds as ⟨w', d, hw'l, hw'e, hw'v⟩
      step as ⟨y, back, hy, hb⟩
      rw [hb]
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      have hoq : o'.val < q.val.length := by omega
      rw [hoo, nat_take_succ, limbAt_of_lt hoq] at hq0
      have h1 : nat (q.val.take o'.val) = 0 := by omega
      have h2 : base ^ o'.val * q.val[o'.val].val = 0 := by omega
      have hset := nat_set q.val hoq d
      rw [h2, Nat.add_zero] at hset
      refine ⟨by omega, by omega, hql, hw'v, ?_, ?_, by omega⟩
      · rw [List.take_set_of_le (by omega), h1]
      · rw [hset, ← he, ← hw'e]
        ring
    · have h0 : o.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [h0] at hwv
      exact ⟨he, by simpa using hwv⟩
  · simp only [hz, ho, List.length_replicate, List.take_replicate, nat_replicate]
    simpa using hw

theorem normalizer_spec (divisor : Slice U32) (hn : 0 < divisor.val.length)
    (ht : 0 < limbAt divisor.val (divisor.val.length - 1)) :
    math.naturals.normalizer divisor ⦃ r => 0 < r.val ⦄ := by
  unfold math.naturals.normalizer
  simp only
  step as ⟨i, hi⟩
  have hi : i.val = divisor.val.length - 1 := by simpa using hi
  step as ⟨x, hx⟩
  have hxt : limbAt divisor.val (divisor.val.length - 1) = x.val := by
    rw [limbAt_of_lt (by omega), hx]
    simp only [hi]
  rw [hxt] at ht
  have hxb := limb_lt x
  rw [base_eq] at hxb
  step as ⟨x', hx'⟩
  have hx' : x'.val = x.val := by simp [hx']
  step as ⟨y, hy⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  have h1 : 1 ≤ 4294967296 / (x.val + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have h2 : 4294967296 / (x.val + 1) < 4294967296 := Nat.div_lt_self (by omega) (by omega)
  have hdv : d.val = 4294967296 / (x.val + 1) := by rw [hd, hy, hx']
  rw [hr, base_eq, hdv, Nat.mod_eq_of_lt h2]
  omega

theorem divide_long_spec {a b : math.naturals.Natural} (hb : Natural.Wf b)
    (h0 : 0 < Natural.value b) (h : Natural.value b ≤ Natural.value a)
    (hm : a.limbs.val.length + 1 < Usize.max) :
    math.naturals.divide_long a b ⦃ d => Natural.Wf d.quotient ∧ Natural.Wf d.remainder ∧
      Natural.value d.quotient = Natural.value a / Natural.value b ∧
      Natural.value d.remainder = Natural.value a % Natural.value b ⦄ := by
  unfold math.naturals.divide_long
  have hbl : b.limbs.val.length ≤ a.limbs.val.length := hb.length_le (lt_of_le_of_lt h (nat_lt _))
  have hbn : 0 < b.limbs.val.length := Natural.length_pos h0
  have hns := normalizer_spec (alloc.vec.Vec.deref b.limbs) (by rw [deref_val]; exact hbn)
    (by rw [deref_val]; exact hb.top hbn)
  step with hns as ⟨f, hf⟩
  step as ⟨u, hu, huv⟩
  · rw [deref_val]; omega
  step as ⟨v, hv, hvv⟩
  · rw [deref_val]; omega
  rw [deref_val] at huv hvv
  have huv' : Natural.value u = f.val * nat a.limbs.val := by simpa using huv
  have hvv' : Natural.value v = f.val * nat b.limbs.val := by simpa using hvv
  have huv : Natural.value u = f.val * Natural.value a := huv'
  have hvv : Natural.value v = f.val * Natural.value b := hvv'
  have hfb := limb_lt f
  have hul : u.limbs.val.length ≤ a.limbs.val.length + 1 := by
    rw [Natural.length_iff hu, huv, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_lt_mul'' (nat_lt a.limbs.val) hfb
  have hv0 : 0 < Natural.value v := by rw [hvv]; exact Nat.mul_pos hf h0
  have hvu : Natural.value v ≤ Natural.value u := by
    rw [hvv, huv]; exact Nat.mul_le_mul_left _ h
  have hvl : v.limbs.val.length ≤ u.limbs.val.length :=
    hv.length_le (lt_of_le_of_lt hvu (nat_lt _))
  have hvn : 0 < v.limbs.val.length := Natural.length_pos hv0
  step as ⟨w, hw⟩
  have hwv : nat w.val = Natural.value u := by rw [hw, nat_concat]; simp [Natural.value]
  have hds := divide_digits_spec w (alloc.vec.Vec.deref v.limbs)
    (m := u.limbs.val.length + 1 - v.limbs.val.length) (by rw [deref_val]; exact hvn)
    (by rw [deref_val, hw]; simp; omega)
    (by
      rw [deref_val, hwv]
      have h1 := nat_lt u.limbs.val
      have h2 := hv.le (List.ne_nil_of_length_pos hvn)
      calc Natural.value u < base ^ u.limbs.val.length := h1
        _ = base ^ (u.limbs.val.length + 1 - v.limbs.val.length) *
            base ^ (v.limbs.val.length - 1) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_left _ h2)
    (by rw [deref_val]; exact hv.top hvn)
  step with hds as ⟨q, r, hqr, hr⟩
  rw [deref_val] at hqr hr
  rw [hwv] at hqr
  change nat q.val * Natural.value v + nat r.val = Natural.value u at hqr
  change nat r.val < Natural.value v at hr
  step as ⟨n, hn, hnv⟩
  have hss := divide_small_spec (alloc.vec.Vec.deref r) f hf
  step with hss as ⟨n', s, hn', hns, hs⟩
  rw [deref_val] at hns
  have hq : nat q.val = Natural.value a / Natural.value b := by
    have h1 : nat q.val = Natural.value u / Natural.value v := by
      rw [← hqr, Nat.add_comm, Nat.add_mul_div_right _ _ hv0, Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [h1, huv, hvv, Nat.mul_div_mul_left _ _ hf]
  have hrm : nat r.val = f.val * (Natural.value a % Natural.value b) := by
    rw [← Nat.mul_mod_mul_left, ← huv, ← hvv, ← hqr, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hr]
  refine ⟨hn, hn', hnv.trans hq, ?_⟩
  rw [hrm] at hns
  have : Natural.value n' = f.val * (Natural.value a % Natural.value b) / f.val := by
    rw [← hns, Nat.add_comm, Nat.add_mul_div_right _ _ hf, Nat.div_eq_of_lt hs, Nat.zero_add]
  rw [this, Nat.mul_div_cancel_left _ hf]

@[step]
theorem divide_natural_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b)
    (h0 : 0 < Natural.value b) (hm : a.limbs.val.length + 1 < Usize.max) :
    math.naturals.divide a b ⦃ d => Natural.Wf d.quotient ∧ Natural.Wf d.remainder ∧
      Natural.value d.quotient = Natural.value a / Natural.value b ∧
      Natural.value d.remainder = Natural.value a % Natural.value b ⦄ := by
  unfold math.naturals.divide
  simp only
  split_ifs with h
  · have h1 : b.limbs.val.length = 1 := by scalar_tac
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    have hbv : Natural.value b = x.val := by simp [Natural.value, hx]
    step as ⟨y, hy⟩
    have hyx : y = x := by simpa [hx] using hy
    rw [hyx]
    have hds := divide_small_spec (alloc.vec.Vec.deref a.limbs) x (by omega)
    step with hds as ⟨q, r, hq, hqr, hr⟩
    step as ⟨n, hn, hnv⟩
    rw [deref_val] at hqr
    rw [hbv, hnv]
    change Natural.value q * x.val + r.val = Natural.value a at hqr
    refine ⟨hq, hn, ?_, ?_⟩
    · rw [← hqr, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr,
        Nat.zero_add]
    · rw [← hqr, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · step as ⟨o, ho⟩
    cases o with
    | Less =>
      simp only [OrderOf] at ho ⊢
      step as ⟨z, hz, hzv⟩
      step as ⟨c, hc⟩
      rw [hc]
      exact ⟨hz, ha, by rw [hzv, Nat.div_eq_of_lt ho], by rw [Nat.mod_eq_of_lt ho]⟩
    | Equal =>
      simp only [OrderOf] at ho ⊢
      step as ⟨z, hz, hzv⟩
      step as ⟨c, hc, hcv⟩
      exact ⟨hz, hc, by rw [hzv, ho, Nat.div_self h0], by rw [hcv, ho, Nat.mod_self]⟩
    | Greater => exact divide_long_spec hb h0 (Nat.le_of_lt ho) hm

@[step]
theorem gcd_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b)
    (hma : a.limbs.val.length + 1 < Usize.max) (hmb : b.limbs.val.length + 1 < Usize.max) :
    math.naturals.gcd a b ⦃ d => Natural.Wf d ∧
      Natural.value d = Nat.gcd (Natural.value a) (Natural.value b) ⦄ := by
  unfold math.naturals.gcd
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  subst hx hy
  unfold math.naturals.gcd_loop
  apply loop.spec_decr_nat
    (measure := fun (p : math.naturals.Natural × math.naturals.Natural) => Natural.value p.2)
    (inv := fun p => Natural.Wf p.1 ∧ Natural.Wf p.2 ∧
      p.1.limbs.val.length + 1 < Usize.max ∧ p.2.limbs.val.length + 1 < Usize.max ∧
      Nat.gcd (Natural.value p.1) (Natural.value p.2) =
        Nat.gcd (Natural.value x) (Natural.value y))
  · rintro ⟨u, v⟩ ⟨hu, hv, hul, hvl, hg⟩
    unfold math.naturals.gcd_loop.body
    simp only at hu hv hul hvl hg ⊢
    step as ⟨z, hz⟩
    split_ifs with hc
    · simp only [spec_ok]
      rw [hz.mp hc, Nat.gcd_zero_right] at hg
      exact ⟨hu, hg⟩
    · have hv0 : 0 < Natural.value v := Nat.pos_of_ne_zero fun h => hc (hz.mpr h)
      step as ⟨d, _, hr, _, hrv⟩
      have hlt : Natural.value d.remainder < Natural.value v := by
        rw [hrv]; exact Nat.mod_lt _ hv0
      refine ⟨hv, hr, hvl, ?_, ?_, hlt⟩
      · have := hr.length_le (hlt.trans (nat_lt v.limbs.val))
        omega
      · rw [← hg, hrv, Nat.gcd_comm (Natural.value v), ← Nat.gcd_rec, Nat.gcd_comm]
  · exact ⟨ha, hb, hma, hmb, rfl⟩

/-! ### Bits -/

theorem size_div_two {x : ℕ} (h : 0 < x) : Nat.size x = Nat.size (x / 2) + 1 := by
  have key : ∀ n, Nat.size x ≤ n + 1 ↔ Nat.size (x / 2) ≤ n := by
    intro n
    rw [Nat.size_le, Nat.size_le, Nat.pow_succ, Nat.div_lt_iff_lt_mul (by omega)]
  have h1 := (key (Nat.size (x / 2))).mpr (Nat.le_refl _)
  have h2 : 0 < Nat.size x := Nat.size_pos.mpr h
  have h3 := (key (Nat.size x - 1)).mp (by omega)
  omega

theorem size_add {x m t : ℕ} (hx : x < 2 ^ m) (ht : 0 < t) :
    Nat.size (x + 2 ^ m * t) = m + Nat.size t := by
  have key : ∀ n, Nat.size (x + 2 ^ m * t) ≤ m + n ↔ Nat.size t ≤ n := by
    intro n
    rw [Nat.size_le, Nat.size_le, Nat.pow_add]
    constructor
    · intro h
      by_contra hn
      have : 2 ^ m * 2 ^ n ≤ 2 ^ m * t := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hn)
      omega
    · intro h
      have : 2 ^ m * (t + 1) ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  have h1 := (key (Nat.size t)).mpr (Nat.le_refl _)
  have h2 : m < Nat.size (x + 2 ^ m * t) := by
    rw [Nat.lt_size]
    have : 2 ^ m * 1 ≤ 2 ^ m * t := Nat.mul_le_mul_left _ ht
    omega
  have h3 := (key (Nat.size (x + 2 ^ m * t) - m)).mp (by omega)
  omega

theorem base_pow (k : ℕ) : base ^ k = 2 ^ (32 * k) := by
  rw [Nat.pow_mul]; rfl

@[step]
theorem limb_bits_spec (x : U32) : math.naturals.limb_bits x ⦃ r => r.val = Nat.size x.val ∧
    r.val ≤ 32 ⦄ := by
  unfold math.naturals.limb_bits math.naturals.limb_bits_loop
  have hs : Nat.size x.val ≤ 32 := by
    rw [Nat.size_le]
    exact limb_lt x
  apply loop.spec_decr_nat
    (measure := fun (p : U32 × Usize) => p.1.val)
    (inv := fun p => p.2.val + Nat.size p.1.val = Nat.size x.val)
  · rintro ⟨y, c⟩ h
    unfold math.naturals.limb_bits_loop.body
    simp only at h ⊢
    split_ifs with hc
    · have h0 : 0 < y.val := by scalar_tac
      step as ⟨y', hy'⟩
      step as ⟨c', hc'⟩
      have := size_div_two h0
      rw [hy', hc']
      exact ⟨by omega, by omega⟩
    · have h0 : y.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [h0, Nat.size_zero] at h
      omega
  · simp

@[step]
theorem bit_length_spec {a : math.naturals.Natural} (ha : Natural.Wf a)
    (hm : a.limbs.val.length * 32 ≤ Usize.max) :
    math.naturals.bit_length a ⦃ r => r.val = Nat.size (Natural.value a) ⦄ := by
  unfold math.naturals.bit_length
  simp only
  split_ifs with h
  · have : a.limbs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [Natural.value, this]
  · have hn : 0 < a.limbs.val.length := by scalar_tac
    step as ⟨i, hi⟩
    have hi : i.val = a.limbs.val.length - 1 := by simpa using hi
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨b, hb, hb32⟩
    step as ⟨r, hr⟩
    have hne := List.ne_nil_of_length_pos hn
    have hxl : x = a.limbs.val.getLast hne := by
      rw [List.getLast_eq_getElem, hx]
      simp only [hi]
    have hx0 : 0 < x.val := by
      rw [hxl]; exact Nat.pos_of_ne_zero (ha hne)
    have hv : Natural.value a = nat a.limbs.val.dropLast + 2 ^ (32 * i.val) * x.val := by
      rw [Natural.value, hxl, ← base_pow, hi]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [nat_concat, List.length_dropLast]
    rw [hv, size_add _ hx0, hr, hj, hb]
    · simp; omega
    · rw [← base_pow, hi, ← List.length_dropLast]
      exact nat_lt _

@[step]
theorem shifted_spec (x : U32) (count : Usize) :
    math.naturals.shifted x count ⦃ r => r.val = x.val / 2 ^ count.val ⦄ := by
  unfold math.naturals.shifted math.naturals.shifted_loop
  apply loop.spec_decr_nat
    (measure := fun (p : U32 × Usize) => count.val - p.2.val)
    (inv := fun p => p.2.val ≤ count.val ∧ p.1.val = x.val / 2 ^ p.2.val)
  · rintro ⟨y, i⟩ ⟨hi, h⟩
    unfold math.naturals.shifted_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hci : i.val < count.val := by scalar_tac
      step as ⟨y', hy'⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi', Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← h, hy']
    · have hci : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [h, hci]
  · simp

@[step]
theorem bit_spec (a : math.naturals.Natural) (i : Usize) :
    math.naturals.bit a i ⦃ r => r = true ↔ Natural.value a / 2 ^ i.val % 2 = 1 ⦄ := by
  unfold math.naturals.bit
  have hv : Natural.value a / 2 ^ i.val =
      nat (a.limbs.val.drop (i.val / 32)) / 2 ^ (i.val % 32) := by
    conv_lhs => rw [← Nat.div_add_mod i.val 32]
    rw [Nat.pow_add, ← base_pow, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Natural.value, nat_take_drop _ (i.val / 32), Nat.add_mul_div_left _ _ (pow_base_pos _),
      Nat.div_eq_of_lt, Nat.zero_add]
    refine lt_of_lt_of_le (nat_lt _) (Nat.pow_le_pow_right base_pos ?_)
    simp
  rw [hv]
  step as ⟨k, hk⟩
  have hk : k.val = i.val / 32 := by simpa using hk
  split_ifs with hc
  · have hkl : k.val < a.limbs.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    step as ⟨y, hy⟩
    step as ⟨b, hb⟩
    rw [← hk, nat_drop _ hkl, ← hx]
    have hs32 : i.val % 32 < 32 := Nat.mod_lt _ (by omega)
    have he : base = 2 ^ (i.val % 32) * (2 * 2 ^ (31 - i.val % 32)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      have : i.val % 32 + (31 - i.val % 32).succ = 32 := by omega
      rw [this]; rfl
    rw [he, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
    have hy : y.val = x.val / 2 ^ (i.val % 32) := by rw [hy]; simp [hs]
    rw [← hy]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; scalar_tac
    · intro h; scalar_tac
  · have hkl : a.limbs.val.length ≤ k.val := by scalar_tac
    rw [← hk, List.drop_eq_nil_of_le hkl]
    simp

/-! ### The limit -/

/-- How many bits the limit of exact arithmetic allows (`bits`). -/
def limitBits : ℕ := 32768

/-- The limit of exact arithmetic (`Fits`): the least number with more bits. -/
def limit : ℕ := 2 ^ limitBits

theorem limit_eq : limit = base ^ 1024 := by
  rw [limit, show limitBits = 32 * 1024 by decide, base_pow]

theorem one_lt_limit : 1 < limit := by
  unfold limit
  exact Nat.one_lt_two_pow (by decide)

/-- Below the limit: at most 32768 bits. -/
theorem lt_limit_iff {n : ℕ} : n < limit ↔ Nat.size n ≤ limitBits := by
  rw [limit, Nat.size_le]

theorem Natural.lt_limit {a : math.naturals.Natural} (ha : Natural.Wf a) :
    a.limbs.val.length ≤ 1024 ↔ Natural.value a < limit := by
  rw [limit_eq, Natural.length_iff ha]

@[step]
theorem within_natural_spec {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.within a ⦃ r => r = true ↔ Natural.value a < limit ⦄ := by
  unfold math.naturals.within
  rw [← Natural.lt_limit ha]
  simp only [spec_ok, decide_eq_true_eq]
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

/-- A number when it is below the limit, or none when it is not. -/
def Limited (n : ℕ) : Option math.naturals.Natural → Prop
  | some a => Natural.Wf a ∧ Natural.value a = n ∧ n < limit
  | none => limit ≤ n

@[step]
theorem limited_spec {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.limited a ⦃ r => Limited (Natural.value a) r ⦄ := by
  unfold math.naturals.limited
  step as ⟨b, hb⟩
  split_ifs with h
  · simp only [spec_ok]
    exact ⟨ha, rfl, hb.mp h⟩
  · simp only [spec_ok, Limited]
    exact Nat.le_of_not_lt fun hn => h (hb.mpr hn)

theorem limit_le_pow {b k e : ℕ} (hk : k ≤ e) (h : limit ≤ b ^ k) : limit ≤ b ^ e := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have h1 := one_lt_limit
      have : 0 ^ k ≤ 1 := by cases k <;> simp
      omega
    · exact hb
  exact h.trans (Nat.pow_le_pow_right hb hk)

theorem power_step_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b)
    (hal : Natural.value a < limit) (hbl : Natural.value b < limit) (set : Bool) :
    math.naturals.power_step a b set ⦃ r =>
      match r with
      | some c => Limited (Natural.value a * Natural.value a *
          (if set then Natural.value b else 1)) (some c)
      | none => limit ≤ Natural.value a * Natural.value a ∨
          limit ≤ Natural.value a * Natural.value a * (if set then Natural.value b else 1) ⦄ := by
  unfold math.naturals.power_step
  have h1 := (Natural.lt_limit ha).mpr hal
  have h2 := (Natural.lt_limit hb).mpr hbl
  step as ⟨s, hs, hsv⟩
  step as ⟨o, ho⟩
  rw [hsv] at ho
  cases o with
  | none =>
    simp only [spec_ok]
    exact Or.inl ho
  | some q =>
    obtain ⟨hq, hqv, hql⟩ := ho
    unfold math.naturals.multiply_when
    have h3 := (Natural.lt_limit hq).mpr (by rw [hqv]; exact hql)
    cases set with
    | true =>
      simp only [ite_true]
      step as ⟨p, hp, hpv⟩
      step as ⟨r, hr⟩
      rw [hpv, hqv] at hr
      cases r with
      | some c => exact hr
      | none => exact Or.inr hr
    | false =>
      simp only [Bool.false_eq_true, ite_false, spec_ok, Nat.mul_one]
      exact ⟨hq, hqv, hql⟩

@[step]
theorem goes_on_spec (s : Option math.naturals.Natural) (i : Usize) :
    math.naturals.goes_on s i ⦃ r => r = true ↔ s.isSome = true ∧ 0 < i.val ⦄ := by
  unfold math.naturals.goes_on core.option.Option.is_some
  cases s with
  | none => simp
  | some a =>
    simp only [Option.isSome_some, ite_true, spec_ok, decide_eq_true_eq, true_and]
    constructor
    · intro h; scalar_tac
    · intro h; scalar_tac

@[step]
theorem power_natural_spec {b e : math.naturals.Natural} (hb : Natural.Wf b) (he : Natural.Wf e)
    (hbl : Natural.value b < limit) (hel : Natural.value e < limit) :
    math.naturals.power b e ⦃ r => Limited (Natural.value b ^ Natural.value e) r ⦄ := by
  unfold math.naturals.power
  have h2 := (Natural.lt_limit he).mpr hel
  step as ⟨o, ho, hov⟩
  step as ⟨n, hn⟩
  unfold math.naturals.power_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Option math.naturals.Natural × Usize) => p.2.val)
    (inv := fun p => match p.1 with
      | some a => Limited (Natural.value b ^ (Natural.value e / 2 ^ p.2.val)) (some a)
      | none => limit ≤ Natural.value b ^ Natural.value e)
  · rintro ⟨s, i⟩ h
    unfold math.naturals.power_loop.body
    step as ⟨g, hg⟩
    cases s with
    | none =>
      have : g = false := by simpa using hg
      simpa [this, Limited] using h
    | some a =>
      obtain ⟨ha, hav, hal⟩ := h
      simp only [Option.isSome_some, true_and] at ha hav hal hg ⊢
      split_ifs with hc
      · have hc := hg.mp hc
        step as ⟨j, hj⟩
        step as ⟨t, ht⟩
        have hps := power_step_spec ha hb (by rw [hav]; exact hal) hbl t
        step with hps as ⟨r, hr⟩
        have hdiv : Natural.value e / 2 ^ j.val = 2 * (Natural.value e / 2 ^ i.val) +
            (if t then 1 else 0) := by
          have h1 : Natural.value e / 2 ^ i.val = Natural.value e / 2 ^ j.val / 2 := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show j.val.succ = i.val by omega]
          have h3 : Natural.value e / 2 ^ j.val % 2 = if t then 1 else 0 := by
            split_ifs with h
            · exact ht.mp h
            · have : ¬ _ := fun hx => h (ht.mpr hx)
              omega
          rw [h1, ← h3]
          omega
        have hpow : Natural.value b ^ (Natural.value e / 2 ^ j.val) =
            Natural.value a * Natural.value a * (if t then Natural.value b else 1) := by
          rw [hdiv, hav, Nat.pow_add, Nat.two_mul, Nat.pow_add]
          split_ifs <;> simp
        have hle : Natural.value e / 2 ^ j.val ≤ Natural.value e := Nat.div_le_self _ _
        have hle2 : 2 * (Natural.value e / 2 ^ i.val) ≤ Natural.value e := by omega
        cases r with
        | some c =>
          simp only
          refine ⟨?_, by omega⟩
          rw [hpow]
          exact hr
        | none =>
          simp only
          refine ⟨?_, by omega⟩
          rcases hr with hr | hr
          · refine limit_le_pow hle2 ?_
            rw [Nat.two_mul, Nat.pow_add, ← hav]
            exact hr
          · refine limit_le_pow hle ?_
            rw [hpow]
            exact hr
      · have hc : i.val = 0 := by
          by_contra hn
          exact hc (hg.mpr (by omega))
        simp only [spec_ok]
        rw [hc, Nat.pow_zero, Nat.div_one] at hav hal
        exact ⟨ha, hav, hal⟩
  · refine ⟨ho, ?_, ?_⟩ <;> simp only [hn]
    · rw [hov, Nat.div_eq_of_lt (Nat.lt_size_self _), Nat.pow_zero]
    · rw [Nat.div_eq_of_lt (Nat.lt_size_self _), Nat.pow_zero]
      exact one_lt_limit

end Lemma.Proofs
