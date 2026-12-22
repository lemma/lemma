module
public import Proofs.Math.LimbCalls

/-! Natural numbers of at most four limbs as machine numbers of 128 bits
(`engine/src/core/math/naturals.rs`: `from_u128`, `below_top`, `to_u128`), and powers of the base
(`unit`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- The number of a list of at most four limbs, limb by limb. -/
theorem nat_of_four {l : List U32} (h : l.length ≤ 4) :
    nat l = limbAt l 0 + base * limbAt l 1 + base ^ 2 * limbAt l 2 + base ^ 3 * limbAt l 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals first
    | (simp only [List.length_cons] at h; omega)
    | (simp [limbAt]; done)
    | (simp [limbAt]; ring)

@[step]
theorem low_of_spec (x : U128) : math.naturals.low_of x ⦃ r => r.val = x.val % base ⦄ := by
  unfold math.naturals.low_of
  rw [base_eq]
  step*

open Lemma.Link Lemma.Ir.Execution

theorem digits_append (w : alloc.vec.Vec U32) (x : U128) (room : w.val.length ≤ 4) :
    math.naturals.digits w x ⦃ r => r.val.length = w.val.length + 4 ∧
      nat r.val = nat w.val + base ^ w.val.length * x.val ⦄ := by
  unfold math.naturals.digits
  step as ⟨l0, hl0⟩
  step with with_spec w l0 (by scalar_tac) as ⟨v0, hv0⟩
  step as ⟨q1, hq1⟩
  step as ⟨l1, hl1⟩
  step with with_spec v0 l1 (by simp [hv0]; scalar_tac) as ⟨v1, hv1⟩
  step as ⟨q2, hq2⟩
  step as ⟨l2, hl2⟩
  step with with_spec v1 l2 (by simp [hv0,hv1]; scalar_tac) as ⟨v2, hv2⟩
  step as ⟨q3, hq3⟩
  step as ⟨l3, hl3⟩
  step with with_spec v2 l3 (by simp [hv0,hv1,hv2]; scalar_tac) as ⟨v3, hv3⟩
  have hx : x.val < 2 ^ 128 := by scalar_tac
  have value : nat [l0,l1,l2,l3] = x.val := by
    simp [hl0,hl1,hl2,hl3,hq1,hq2,hq3,base_eq]
    omega
  have eq : v3.val = w.val ++ [l0,l1,l2,l3] := by simp [hv3,hv2,hv1,hv0]
  rw [eq,nat_append,value]
  simp

theorem digits_spec (x : U128) :
    math.naturals.digits (alloc.vec.Vec.new _) x ⦃ r => r.val.length = 4 ∧ nat r.val = x.val ⦄ := by
  obtain ⟨r,build,len,value⟩ := spec_imp_exists (digits_append (alloc.vec.Vec.new U32) x (by simp))
  rw [build,spec_ok]
  exact ⟨by simpa using len,by simpa using value⟩

theorem from_halves_checked (low high : U128) :
    ∃ r, Natural.Wf r ∧ Natural.value r = high.val * 2 ^ 128 + low.val ∧ r.limbs.val.length ≤ 8 ∧
      LimbCall (fun slot state => math.naturals.try_from_halves slot state low high) r
        (limbEvents 8 r.limbs.val.length) := by
  obtain ⟨w,build,len,val⟩ := spec_imp_exists (digits_spec low)
  obtain ⟨v,extend,len',val'⟩ := spec_imp_exists (digits_append w high len.le)
  rw [len] at len' val'
  have eq : nat v.val = high.val * 2 ^ 128 + low.val := by
    rw [val',val,show base ^ 4 = 2 ^ 128 by rw [base_eq]; norm_num]
    ring
  rw [← eq]
  apply limb_work _ 8#usize v len'
  · intro M slot s next call
    simp only [math.naturals.try_from_halves,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,build,extend]
  · intro M slot s next reason denied
    simp [math.naturals.try_from_halves,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem from_u128_checked (x : U128) :
    ∃ r, Natural.Wf r ∧ Natural.value r = x.val ∧ r.limbs.val.length ≤ 4 ∧
      LimbCall (fun slot state => math.naturals.try_from_u128 slot state x) r
        (limbEvents 4 r.limbs.val.length) := by
  obtain ⟨w,build,len,val⟩ := spec_imp_exists (digits_spec x)
  rw [← val]
  apply limb_work _ 4#usize w len
  · intro M slot s next call
    simp only [math.naturals.try_from_u128,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,build]
  · intro M slot s next reason denied
    simp [math.naturals.try_from_u128,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

@[step]
theorem from_u128_spec (x : U128) :
    math.naturals.from_u128 x ⦃ r => Natural.Wf r ∧ Natural.value r = x.val ⦄ := by
  obtain ⟨r,wf,value,_,checked⟩ := from_u128_checked x
  have call := checked.direct
  simp only [math.naturals.from_u128,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

@[step]
theorem below_top_spec {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.below_top a ⦃ r => r = true ↔ Natural.value a < 2 ^ 127 ⦄ := by
  unfold math.naturals.below_top
  dsimp only
  split_ifs with h1 h2
  · simp only [spec_ok, true_iff]
    have h3 : a.limbs.val.length ≤ 3 := by scalar_tac
    have := (Natural.length_iff ha (k := 3)).mp h3
    rw [base_eq] at this
    omega
  · have h4 : a.limbs.val.length = 4 := by scalar_tac
    step as ⟨x, hx⟩
    have hsplit := nat_take_drop a.limbs.val 3
    have hdrop : a.limbs.val.drop 3 = [a.limbs.val[3]] := by
      apply List.ext_getElem
      · simp [h4]
      · intro i h h'
        simp at h'
        simp [h4] at h
        have : i = 0 := by omega
        subst this
        simp
    have htake : nat (a.limbs.val.take 3) < base ^ 3 := by
      have := nat_lt (a.limbs.val.take 3)
      simpa [h4] using this
    rw [hdrop] at hsplit
    simp only [nat_cons, nat_nil, mul_zero, add_zero] at hsplit
    have hx' : x = a.limbs.val[3] := by simpa using hx
    have hv : Natural.value a = nat (a.limbs.val.take 3) + base ^ 3 * x.val := by
      rw [Natural.value, hsplit, hx']
    rw [hv]
    rw [base_eq] at htake ⊢
    simp only [decide_eq_true_eq]
    constructor
    · intro hl; scalar_tac
    · intro hl
      by_contra hc
      have : 2147483648 ≤ x.val := by scalar_tac
      omega
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_lt]
    have h5 : ¬ a.limbs.val.length ≤ 4 := by scalar_tac
    have := (Natural.length_iff ha (k := 4)).not.mp h5
    rw [base_eq] at this
    omega

@[step]
theorem to_u128_spec (a : math.naturals.Natural) (h : a.limbs.val.length ≤ 4) :
    math.naturals.to_u128 a ⦃ r => r.val = Natural.value a ⦄ := by
  unfold math.naturals.to_u128
  have h0 := limbAt_lt a.limbs.val 0
  have h1 := limbAt_lt a.limbs.val 1
  have h2 := limbAt_lt a.limbs.val 2
  have h3 := limbAt_lt a.limbs.val 3
  rw [base_eq] at h0 h1 h2 h3
  step as ⟨x0, hx0⟩
  step as ⟨y0, hy0⟩
  step as ⟨x1, hx1⟩
  step as ⟨y1, hy1⟩
  step as ⟨z1, hz1⟩
  step as ⟨s1, hs1⟩
  step as ⟨x2, hx2⟩
  step as ⟨y2, hy2⟩
  step as ⟨z2, hz2⟩
  step as ⟨s2, hs2⟩
  step as ⟨x3, hx3⟩
  step as ⟨y3, hy3⟩
  step as ⟨z3, hz3⟩
  step as ⟨s3, hs3⟩
  rw [hs3, Natural.value, nat_of_four h, base_eq]
  simp only [deref_val] at hx0 hx1 hx2 hx3
  scalar_tac

open Lemma.Link Lemma.Ir.Execution

/-- All pushes after the single request fit in its returned buffer.
The final digit makes the result canonical. -/
theorem shifted_digit_checked (count : Usize) (digit : U32)
    (room : count.val + 1 ≤ Usize.max) (nz : digit.val ≠ 0) :
    ∃ r, Natural.Wf r ∧ Natural.value r = base ^ count.val * digit.val ∧
      r.limbs.val.length = count.val + 1 ∧
      LimbCall (fun slot state => math.naturals.shifted_digit slot state count digit) r
        (shiftedDigitEvents count.val) := by
  obtain ⟨len,add,size⟩ := limb_capacity count 1#usize room
  obtain ⟨z,zeros,hz⟩ := spec_imp_exists (zeros_into_spec count)
  obtain ⟨v,push,hv⟩ := spec_imp_exists (with_spec z digit (by rw [hz,List.length_replicate]; omega))
  refine ⟨⟨v⟩,by simp [Natural.Wf,NoZero,hv,nz],?_,by simp [hv,hz],?_⟩
  · simp [Natural.value,hv,nat_concat,hz,nat_replicate]
  intro M trace slot state prior fresh here
  change len.val = count.val + 1 at size
  simp only [math.naturals.shifted_digit,add,lift,bind_ok,shiftedDigitEvents,← size]
  apply (fresh here len).map
  · intro next success
    simp [success,uncurry,core.result.Result.Insts.CoreOpsTry.branch,zeros,push]
  · intro next reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem unit_checked (count : Usize) (h : count.val < 65536) :
    ∃ r, Natural.Wf r ∧ Natural.value r = base ^ count.val ∧
      LimbCall (fun slot state => math.naturals.try_unit slot state count) r
        (shiftedDigitEvents count.val) := by
  obtain ⟨r,wf,value,_,call⟩ := shifted_digit_checked count 1#u32 (by scalar_tac) (by decide)
  exact ⟨r,wf,by simpa using value,call⟩

@[step]
theorem unit_spec (count : Usize) (h : count.val < 65536) :
    math.naturals.unit count ⦃ r => Natural.Wf r ∧ Natural.value r = base ^ count.val ⦄ := by
  obtain ⟨r,wf,value,checked⟩ := unit_checked count h
  have call := checked.direct
  simp only [math.naturals.unit,call,bind_ok,uncurry,math.naturals.direct,spec_ok]
  exact ⟨wf,value⟩

end Lemma.Proofs
