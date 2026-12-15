module
public import Proofs.Plan.MeasuresWideDefs
public import Proofs.Math.Naturals
public import Proofs.Math.Rationals

/-! Package PM-B: the arithmetic on `Wide` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

theorem usize_max_64 (hp : Lemma.Ir.Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := hp
  have h2 : UScalarTy.Usize.numBits = 64 := h
  simp [Usize.max, Usize.numBits, h2]

/-- A natural number below `2^(2^39)` has at most `2^34` limbs. -/
theorem wide_len_le {a : math.naturals.Natural} (ha : Natural.Wf a)
    (h : Small (Natural.value a)) : a.limbs.val.length ≤ 2 ^ 34 := by
  rw [Natural.length_iff ha, base_pow]
  have : (2 : Nat) ^ 39 = 32 * 2 ^ 34 := by norm_num
  unfold Small at h
  rwa [← this]

theorem wint_natAbs (w : plan.measures.Wide) : (wint w).natAbs = Natural.value w.magnitude := by
  unfold wint; split_ifs <;> simp


theorem wint_eq_zero (w : plan.measures.Wide) : wint w = 0 ↔ Natural.value w.magnitude = 0 := by
  rw [← wint_natAbs]; omega

theorem wide_of_proof (x : I64) :
    plan.measures.wide_of x ⦃ w => Natural.Wf w.magnitude ∧ wint w = x.val ⦄ := by
  unfold plan.measures.wide_of
  step as ⟨i, hi⟩
  step as ⟨n, hn, hv⟩
  refine ⟨hn, ?_⟩
  simp only [wint, hv, hi]
  split_ifs with h1
  · rw [decide_eq_true_eq] at h1
    have : x.val < 0 := by scalar_tac
    omega
  · rw [decide_eq_true_eq] at h1
    have : ¬ x.val < 0 := by scalar_tac
    omega

theorem wide_is_zero_proof (a : plan.measures.Wide) (ha : Natural.Wf a.magnitude) :
    plan.measures.wide_is_zero a ⦃ b => b = true ↔ wint a = 0 ⦄ := by
  unfold plan.measures.wide_is_zero
  step with is_zero_spec ha as ⟨b, hb⟩
  rw [hb, wint_eq_zero]

theorem wide_add_core (hp : Lemma.Ir.Platform64) (a b : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hb : Natural.Wf b.magnitude)
    (hla : Small (Natural.value a.magnitude)) (hlb : Small (Natural.value b.magnitude)) :
    plan.measures.wide_add a b ⦃ r => Natural.Wf r.magnitude ∧ wint r = wint a + wint b ⦄ := by
  unfold plan.measures.wide_add
  have la := wide_len_le ha hla
  have lb := wide_len_le hb hlb
  have hm := usize_max_64 hp
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb la lb ⊢
  split_ifs with hs
  · step with add_natural_spec ma mb (by omega) (by omega) as ⟨n, hn, hv⟩
    refine ⟨hn, ?_⟩
    subst hs
    simp only [wint, hv]
    split_ifs <;> push_cast <;> omega
  · step with compare_natural_spec ha hb as ⟨o, ho⟩
    cases o with
    | Less =>
      have ho : Natural.value ma < Natural.value mb := ho
      step with subtract_natural_spec ha ho.le as ⟨n, hn, hv⟩
      refine ⟨hn, ?_⟩
      simp only [wint, hv]
      cases na <;> cases nb <;> simp_all <;> omega
    | Equal =>
      have ho : Natural.value ma = Natural.value mb := ho
      step as ⟨n, hn, hv⟩
      refine ⟨hn, ?_⟩
      simp only [wint, hv]
      cases na <;> cases nb <;> simp_all
    | Greater =>
      have ho : Natural.value mb < Natural.value ma := ho
      step with subtract_natural_spec hb ho.le as ⟨n, hn, hv⟩
      refine ⟨hn, ?_⟩
      simp only [wint, hv]
      cases na <;> cases nb <;> simp_all <;> omega

theorem wide_add_spec (hp : Lemma.Ir.Platform64) (a b : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hb : Natural.Wf b.magnitude)
    (hla : Small (Natural.value a.magnitude)) (hlb : Small (Natural.value b.magnitude)) :
    plan.measures.wide_add a b ⦃ r => Natural.Wf r.magnitude ∧ wint r = wint a + wint b ∧
      (wint r).natAbs ≤ (wint a).natAbs + (wint b).natAbs ⦄ := by
  refine spec_mono (wide_add_core hp a b ha hb hla hlb) fun r ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩
  rw [h2]; exact Int.natAbs_add_le _ _

theorem wide_mul_spec (hp : Lemma.Ir.Platform64) (a b : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hb : Natural.Wf b.magnitude)
    (hla : Small (Natural.value a.magnitude)) (hlb : Small (Natural.value b.magnitude)) :
    plan.measures.wide_mul a b ⦃ r => Natural.Wf r.magnitude ∧ wint r = wint a * wint b ∧
      (wint r).natAbs = (wint a).natAbs * (wint b).natAbs ⦄ := by
  unfold plan.measures.wide_mul
  have la := wide_len_le ha hla
  have lb := wide_len_le hb hlb
  have hm := usize_max_64 hp
  step with multiply_natural_spec a.magnitude b.magnitude (by omega) as ⟨m, hmw, hmv⟩
  have hmv' : Natural.value m = Natural.value a.magnitude * Natural.value b.magnitude := hmv
  have hnat : ∀ r : plan.measures.Wide, r.magnitude = m → (wint r).natAbs =
      (wint a).natAbs * (wint b).natAbs := by
    intro r hr
    rw [wint_natAbs, wint_natAbs, wint_natAbs, hr, hmv']
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at hnat hmv' ⊢
  split_ifs with hs
  · step with is_zero_spec hmw as ⟨z, hz⟩
    refine ⟨hmw, ?_, hnat _ rfl⟩
    simp only [wint, hmv']
    cases na <;> cases nb <;> simp_all <;> intro h <;>
      by_cases h0 : Natural.value ma = 0 <;> simp_all
  · simp only [spec_ok]
    refine ⟨hmw, ?_, hnat _ rfl⟩
    simp only [bne_iff_ne, ne_eq, not_not] at hs
    subst hs
    simp only [wint, hmv']
    cases na <;> simp_all

end Lemma.Link.Meas
