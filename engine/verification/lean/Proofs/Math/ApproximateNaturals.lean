module
public import Proofs.Math.Rationals

/-! Natural numbers as units, for the approximate functions (`approximate`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

theorem nat_drop_eq_div (l : List U32) (k : ℕ) : nat (l.drop k) = nat l / base ^ k := by
  rw [nat_take_drop l k]
  have h : nat (l.take k) < base ^ k :=
    lt_of_lt_of_le (nat_lt _) (Nat.pow_le_pow_right base_pos (by simp))
  rw [Nat.add_mul_div_left _ _ (pow_base_pos k), Nat.div_eq_of_lt h, Nat.zero_add]

@[step]
theorem limb_count_spec (a : math.naturals.Natural) :
    math.naturals.limb_count a ⦃ r => r.val = a.limbs.val.length ⦄ := by
  unfold math.naturals.limb_count
  simp only [spec_ok]
  scalar_tac

@[step]
theorem lowest_limb_spec (a : math.naturals.Natural) :
    math.naturals.lowest_limb a ⦃ r => r.val = limbAt a.limbs.val 0 ⦄ := by
  unfold math.naturals.lowest_limb
  step as ⟨r, hr⟩
  rw [hr, deref_val]

theorem limbAt_zero_mod (l : List U32) : limbAt l 0 = nat l % base := by
  cases l with
  | nil => simp [limbAt]
  | cons x l =>
    simp only [limbAt, List.length_cons, Nat.zero_lt_succ, _root_.dite_true, List.getElem_cons_zero,
      nat_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (limb_lt x)]

theorem lowest_limb_value {a : math.naturals.Natural} (h : Natural.value a < base) :
    math.naturals.lowest_limb a ⦃ r => r.val = Natural.value a ⦄ := by
  step with lowest_limb_spec as ⟨r, hr⟩
  rw [hr, limbAt_zero_mod]
  exact Nat.mod_eq_of_lt h

open Lemma.Link Lemma.Ir.Execution

theorem without_checked (a : math.naturals.Natural) (count : Usize) :
    ∃ r, Natural.Wf r ∧ Natural.value r = Natural.value a / base ^ count.val ∧
      r.limbs.val.length ≤ a.limbs.val.length - count.val ∧
      LimbCall (fun slot state => math.naturals.try_without slot state a count) r
        (highLimbEvents a.limbs.val.length count.val r.limbs.val.length) := by
  by_cases empty : count ≥ a.limbs.len
  · have le : a.limbs.val.length ≤ count.val := by scalar_tac
    obtain ⟨z,call,wf,value⟩ := spec_imp_exists zero_spec
    have length : z.limbs.val = [] := (NoZero.eq_nil wf).mpr value
    refine ⟨z,wf,?_,by simp [length],?_⟩
    · rw [value,Natural.value,← nat_drop_eq_div,List.drop_eq_nil_of_le le,nat_nil]
    intro M trace slot state prior fresh here
    simp [math.naturals.try_without,empty,call,highLimbEvents,limbEvents,length,
      Nat.sub_eq_zero_of_le le,freshEvents]
    exact CopyTrace.done _ here
  obtain ⟨n,sub,hn⟩ := spec_imp_exists
    (UScalar.sub_spec (x := a.limbs.len) (y := count) (by scalar_tac))
  have size : n.val = a.limbs.val.length - count.val := by scalar_tac
  have slice : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32)
      a.limbs {start := count} = ok (Slice.drop a.limbs.slice count) := by
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · rfl
    · rename_i no
      exact False.elim (no (show count.val ≤ a.limbs.val.length by scalar_tac))
  have len : (Slice.drop a.limbs.slice count).val.length = n.val := by simp [Slice.drop,size,alloc.vec.Vec.val]
  obtain ⟨w,copy,contents⟩ := spec_imp_exists
    (first_into_spec (Slice.drop a.limbs.slice count) n len.ge)
  rw [List.take_of_length_le len.le] at contents
  obtain ⟨r,wf,value,few,run⟩ := limb_work
    (fun slot s => math.naturals.try_without slot s a count) n w (by rw [contents,len])
    (by
      intro M slot s next granted
      simp [math.naturals.try_without,empty,sub,granted,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,slice,copy])
    (by
      intro M slot s next reason denied
      simp [math.naturals.try_without,empty,sub,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  rw [size] at few run
  exact ⟨r,wf,by rw [value,contents]; simp [Slice.drop,Natural.value,alloc.vec.Vec.val,nat_drop_eq_div],few,run⟩

@[step]
theorem without_spec (a : math.naturals.Natural) (count : Usize) :
    math.naturals.without a count ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a / base ^ count.val ⦄ := by
  obtain ⟨r,wf,value,_,checked⟩ := without_checked a count
  have call := checked.direct
  simp only [math.naturals.without,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

@[step]
theorem two_to_spec (exponent : Usize) (h : exponent.val < 32) :
    math.naturals.two_to exponent ⦃ r => r.val = 2 ^ exponent.val ⦄ := by
  unfold math.naturals.two_to math.naturals.two_to_loop
  apply loop.spec_decr_nat
    (measure := fun (p : U32 × Usize) => exponent.val - p.2.val)
    (inv := fun p => p.2.val ≤ exponent.val ∧ p.1.val = 2 ^ p.2.val)
  · rintro ⟨x, i⟩ ⟨hi, hx⟩
    unfold math.naturals.two_to_loop.body
    simp only at hi hx ⊢
    split_ifs with hc
    · have hlt : i.val < exponent.val := by scalar_tac
      have hp : 2 ^ i.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      step as ⟨y, hy⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hy, hj, hx, Nat.pow_succ]
    · simp only [spec_ok, hx]
      congr 1
      scalar_tac
  · simp

theorem power_of_two_checked (exponent : Usize) (h : exponent.val < 65536) :
    ∃ r, Natural.Wf r ∧ Natural.value r = 2 ^ exponent.val ∧
      LimbCall (fun slot state => math.naturals.try_power_of_two slot state exponent) r
        (shiftedDigitEvents (exponent.val / 32)) := by
  obtain ⟨i,div,hi⟩ := UScalar.div_spec exponent (y := 32#usize) (by decide)
  obtain ⟨j,mod,hj⟩ := spec_imp_exists
    (UScalar.rem_spec (x := exponent) (y := 32#usize) (by decide))
  change i.val = exponent.val / 32 at hi
  change j.val = exponent.val % 32 at hj
  obtain ⟨t,two,ht⟩ := spec_imp_exists (two_to_spec j (by omega))
  obtain ⟨r,wf,value,_,call⟩ := shifted_digit_checked i t
    (by scalar_tac) (by rw [ht]; exact pow_ne_zero _ (by decide))
  rw [hi] at call
  refine ⟨r,wf,?_,?_⟩
  · rw [value,ht,base_pow,← Nat.pow_add,hi,hj,Nat.div_add_mod]
  intro M trace slot state prior fresh here
  simp only [math.naturals.try_power_of_two,div,mod,two,bind_ok]
  exact call fresh here

theorem difference_checked {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    ∃ r events, Natural.Wf r ∧ Natural.value r = Natural.value a - Natural.value b ∧
      LimbWrites a.limbs.val.length events ∧ events.length ≤ 2 ∧
      LimbCall (fun slot state => math.naturals.try_difference slot state a b) r events := by
  obtain ⟨o,cmp,ho⟩ := spec_imp_exists (compare_natural_spec ha hb)
  cases o with
  | Greater =>
    have lt : Natural.value b < Natural.value a := ho
    obtain ⟨r,wf,value,few,run⟩ := subtract_checked hb lt.le
    refine ⟨r,_,wf,value,.work few le_rfl,limb_length _ _,?_⟩
    intro M trace slot state prior fresh here
    simp only [math.naturals.try_difference,cmp,bind_ok]
    exact run fresh here
  | Less | Equal =>
    obtain ⟨z,call,wf,value⟩ := spec_imp_exists zero_spec
    refine ⟨z,[],wf,?_,.empty,by simp,?_⟩
    · first | (change Natural.value a < Natural.value b at ho; omega)
            | (change Natural.value a = Natural.value b at ho; omega)
    intro M trace slot state prior fresh here
    simp [math.naturals.try_difference,cmp,call]
    exact CopyTrace.done _ here

@[step]
theorem difference_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.difference a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a - Natural.value b ⦄ := by
  obtain ⟨r,_,wf,value,_,_,checked⟩ := difference_checked ha hb
  have call := checked.direct
  simp only [math.naturals.difference,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

@[step]
theorem at_most_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.at_most a b ⦃ r => r = true ↔ Natural.value a ≤ Natural.value b ⦄ := by
  unfold math.naturals.at_most
  step with compare_natural_spec ha hb as ⟨o, ho⟩
  cases o with
  | Less =>
    have ho : Natural.value a < Natural.value b := ho
    simp only [spec_ok, true_iff]; omega
  | Equal =>
    have ho : Natural.value a = Natural.value b := ho
    simp only [spec_ok, true_iff]; omega
  | Greater =>
    have ho : Natural.value b < Natural.value a := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]; omega

@[step]
theorem same_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.same a b ⦃ r => r = true ↔ Natural.value a = Natural.value b ⦄ := by
  unfold math.naturals.same
  step with compare_natural_spec ha hb as ⟨o, ho⟩
  cases o with
  | Less =>
    have ho : Natural.value a < Natural.value b := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]; omega
  | Equal =>
    have ho : Natural.value a = Natural.value b := ho
    simp only [spec_ok, true_iff]; omega
  | Greater =>
    have ho : Natural.value b < Natural.value a := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]; omega

theorem double_sized {a : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (h : k + 1 ≤ 65536) :
    math.naturals.double a ⦃ r => LimbsWithin (k + 1) r ∧
      Natural.value r = 2 * Natural.value a ⦄ := by
  have := usize_large
  have h1 := ha.length
  step as ⟨r, hr, hv⟩
  refine ⟨LimbsWithin.of_lt hr ?_, hv⟩
  have h3 := ha.lt
  rw [hv, Nat.pow_succ, base_eq] at *
  omega

theorem _root_.Lemma.Proofs.LimbsWithin.le {k : ℕ} {a b : math.naturals.Natural} (hb : LimbsWithin k b)
    (ha : Natural.Wf a) (h : Natural.value a ≤ Natural.value b) : LimbsWithin k a :=
  LimbsWithin.of_lt ha (lt_of_le_of_lt h hb.lt)

theorem _root_.Lemma.Proofs.LimbsWithin.unit {k : ℕ} {a : math.naturals.Natural} (ha : Natural.Wf a)
    (h : Natural.value a = base ^ k) : LimbsWithin (k + 1) a :=
  LimbsWithin.of_lt ha (by rw [h]; exact Nat.pow_lt_pow_right (by decide) (by omega))

theorem _root_.Lemma.Proofs.LimbsWithin.small {a : math.naturals.Natural} (ha : Natural.Wf a)
    (h : Natural.value a < base) : LimbsWithin 1 a :=
  LimbsWithin.of_lt ha (by rw [pow_one]; exact h)

/-- The size of a natural number in limbs. -/
theorem limb_count_bounds {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.limb_count a ⦃ r => Natural.value a < base ^ r.val ∧
      (0 < Natural.value a → 0 < r.val ∧ base ^ (r.val - 1) ≤ Natural.value a) ∧
      r.val = a.limbs.val.length ⦄ := by
  step as ⟨r, hr⟩
  rw [hr]
  refine ⟨nat_lt _, fun h0 => ?_, rfl⟩
  have hl := Natural.length_pos h0
  exact ⟨hl, NoZero.le ha (List.ne_nil_of_length_pos hl)⟩

end Lemma.Proofs.Approximate
