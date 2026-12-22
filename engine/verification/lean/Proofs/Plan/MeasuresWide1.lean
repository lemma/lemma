module
public import Proofs.Plan.MeasuresWideDefs
public import Proofs.Math.NaturalStorage
public import Proofs.Plan.CheckedStorage
public import Proofs.Math.Rationals

/-! The arithmetic on `Wide` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

theorem wide_len_le {a : math.naturals.Natural} (ha : Natural.Wf a)
    (h : Small (Natural.value a)) : a.limbs.val.length ≤ wideLimbs := by
  rw [Natural.length_iff ha, base_pow]
  exact h

theorem wint_natAbs (w : plan.measures.Wide) : (wint w).natAbs = Natural.value w.magnitude := by
  unfold wint; split_ifs <;> simp


theorem wint_eq_zero (w : plan.measures.Wide) : wint w = 0 ↔ Natural.value w.magnitude = 0 := by
  rw [← wint_natAbs]; omega

open SC.DiscoveryWriter Lemma.Ir.Execution

private theorem from_limbs {run : NaturalRun} {n : math.naturals.Natural} {capacity : Nat}
    (call : LimbCall run n (limbEvents capacity n.limbs.val.length))
    (short : n.limbs.val.length ≤ capacity) (room : capacity ≤ 2 * wideLimbs) :
    LocalRead (fun inst state => run inst.MeasureBufferInst.premisesTableBufferSelfU32Inst state) n := by
  have wide := wideLimbs_bounds
  refine Checks.fixed call.direct (fun _ => ⟨_,⟨fun _ => limb_addressable short (by omega),?_⟩,?_⟩)
  · intro _ _
    apply limb_addressable short
    unfold wideLimbs at room
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] at room ⊢ <;> norm_num at room ⊢ <;> omega
  · intro M host m live state prior physical here passed
    exact call.host physical.limbs physical.width here passed

private theorem signed_result {run : NaturalRun} {n : math.naturals.Natural} {capacity : Nat}
    (call : LimbCall run n (limbEvents capacity n.limbs.val.length))
    (short : n.limbs.val.length ≤ capacity) (room : capacity ≤ 2 * wideLimbs)
    (target : ReadCall plan.measures.Wide) (negative : Bool)
    (success : ∀ {M : Type} (inst : plan.reports.ReportBuffer M) (s next : M),
      run inst.MeasureBufferInst.premisesTableBufferSelfU32Inst s = ok (.Ok n,next) →
      target inst s = ok (.Ok ⟨negative,n⟩,next))
    (failure : ∀ {M : Type} (inst : plan.reports.ReportBuffer M) (s : M) reason next,
      run inst.MeasureBufferInst.premisesTableBufferSelfU32Inst s = ok (.Err reason,next) →
      target inst s = ok (.Err reason,next)) :
    LocalRead target ⟨negative,n⟩ :=
  (from_limbs call short room).thenCall (Checks.pure _) success failure

theorem wide_of_checked (x : I64) :
    ∃ w, LocalRead (fun inst s => plan.measures.try_wide_of inst.MeasureBufferInst s x) w ∧
      Natural.Wf w.magnitude ∧ wint w = x.val := by
  obtain ⟨i,mag,hi⟩ := spec_imp_exists (magnitude_spec x)
  obtain ⟨n,hn,hv,len,call⟩ := from_u64_checked i
  refine ⟨⟨decide (x < 0#i64),n⟩,?_,hn,?_⟩
  · apply signed_result call len (by have := wideLimbs_bounds; omega)
    · intro M inst s next done
      simp [plan.measures.try_wide_of,mag,done,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst s reason next denied
      simp [plan.measures.try_wide_of,mag,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · simp only [wint, hv, hi]
    split_ifs with h1
    · rw [decide_eq_true_eq] at h1
      have : x.val < 0 := by scalar_tac
      omega
    · rw [decide_eq_true_eq] at h1
      have : ¬ x.val < 0 := by scalar_tac
      omega

theorem wide_of_proof (x : I64) :
    plan.measures.wide_of x ⦃ w => Natural.Wf w.magnitude ∧ wint w = x.val ⦄ := by
  obtain ⟨w,check,wf,val⟩ := wide_of_checked x
  have call := check.1
  change plan.measures.try_wide_of plan.occurrences.Direct.Insts.Lemma_irPlanReportsMeasureBuffer
    () x = ok (.Ok w,()) at call
  simp only [plan.measures.wide_of,call,bind_ok,uncurry,spec_ok]
  exact ⟨wf,val⟩

theorem wide_is_zero_proof (a : plan.measures.Wide) (ha : Natural.Wf a.magnitude) :
    plan.measures.wide_is_zero a ⦃ b => b = true ↔ wint a = 0 ⦄ := by
  unfold plan.measures.wide_is_zero
  step with is_zero_spec ha as ⟨b, hb⟩
  rw [hb, wint_eq_zero]

theorem wide_add_core (a b : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hb : Natural.Wf b.magnitude)
    (hla : Small (Natural.value a.magnitude)) (hlb : Small (Natural.value b.magnitude)) :
    ∃ r, LocalRead (fun inst s => plan.measures.wide_add inst.MeasureBufferInst s a b) r ∧
      Natural.Wf r.magnitude ∧ wint r = wint a + wint b := by
  have la := wide_len_le ha hla
  have lb := wide_len_le hb hlb
  have bounds := wideLimbs_bounds
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb la lb
  by_cases same : na = nb
  · obtain ⟨n,hn,hv,len,call⟩ := add_checked ma mb (by omega) (by omega)
    refine ⟨⟨na,n⟩,?_,hn,?_⟩
    · apply signed_result call len (by omega)
      · intro M inst s next done
        simp [plan.measures.wide_add,same,done,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst s reason next denied
        simp [plan.measures.wide_add,same,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · subst nb
      cases na <;> simp [wint,hv]; omega
  · obtain ⟨o,cmp,ho⟩ := spec_imp_exists (compare_natural_spec ha hb)
    cases o with
    | Equal =>
      have eq : Natural.value ma = Natural.value mb := ho
      obtain ⟨z,zero,wf,val⟩ := spec_imp_exists zero_spec
      refine ⟨⟨false,z⟩,Checks.constant _ ?_,wf,?_⟩
      · intro M inst s
        simp [plan.measures.wide_add,same,cmp,zero]
      · cases na <;> cases nb <;> simp_all [wint]
    | Less =>
      have lt : Natural.value ma < Natural.value mb := ho
      obtain ⟨n,hn,hv,len,call⟩ := subtract_checked ha lt.le
      refine ⟨⟨nb,n⟩,?_,hn,?_⟩
      · apply signed_result call len (by omega)
        · intro M inst s next done
          simp [plan.measures.wide_add,same,cmp,done,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M inst s reason next denied
          simp [plan.measures.wide_add,same,cmp,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · cases na <;> cases nb <;> simp_all [wint] <;> omega
    | Greater =>
      have lt : Natural.value mb < Natural.value ma := ho
      obtain ⟨n,hn,hv,len,call⟩ := subtract_checked hb lt.le
      refine ⟨⟨na,n⟩,?_,hn,?_⟩
      · apply signed_result call len (by omega)
        · intro M inst s next done
          simp [plan.measures.wide_add,same,cmp,done,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M inst s reason next denied
          simp [plan.measures.wide_add,same,cmp,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · cases na <;> cases nb <;> simp_all [wint] <;> omega

theorem wide_add_spec (a b : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hb : Natural.Wf b.magnitude)
    (hla : Small (Natural.value a.magnitude)) (hlb : Small (Natural.value b.magnitude)) :
    ∃ r, LocalRead (fun inst s => plan.measures.wide_add inst.MeasureBufferInst s a b) r ∧
      Natural.Wf r.magnitude ∧ wint r = wint a + wint b ∧
      (wint r).natAbs ≤ (wint a).natAbs + (wint b).natAbs := by
  obtain ⟨r,checks,wf,value⟩ := wide_add_core a b ha hb hla hlb
  exact ⟨r,checks,wf,value,by rw [value]; exact Int.natAbs_add_le _ _⟩

theorem wide_mul_spec (a b : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hb : Natural.Wf b.magnitude)
    (hla : Small (Natural.value a.magnitude)) (hlb : Small (Natural.value b.magnitude)) :
    ∃ r, LocalRead (fun inst s => plan.measures.wide_mul inst.MeasureBufferInst s a b) r ∧
      Natural.Wf r.magnitude ∧ wint r = wint a * wint b ∧
      (wint r).natAbs = (wint a).natAbs * (wint b).natAbs := by
  have la := wide_len_le ha hla
  have lb := wide_len_le hb hlb
  have bounds := wideLimbs_bounds
  obtain ⟨n,wf,value,len,call⟩ := multiply_checked a.magnitude b.magnitude (by omega)
  obtain ⟨z,zero,hz⟩ := spec_imp_exists (is_zero_spec wf)
  refine ⟨⟨a.negative != b.negative && !z,n⟩,?_,wf,?_,?_⟩
  · apply signed_result call len (by omega)
    · intro M inst s next done
      simp [plan.measures.wide_mul,done,uncurry,core.result.Result.Insts.CoreOpsTry.branch,zero]
      split <;> simp_all
    · intro M inst s reason next denied
      simp [plan.measures.wide_mul,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · cases az : a.negative <;> cases bz : b.negative <;> cases z <;>
      simp [wint,az,bz,value] <;> simp_all
    all_goals rcases hz with h | h <;> simp [h]
  · rw [wint_natAbs,wint_natAbs,wint_natAbs]
    exact value

end Lemma.Link.Meas
