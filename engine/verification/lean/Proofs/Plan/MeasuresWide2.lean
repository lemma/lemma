module
public import Proofs.Plan.MeasuresWide1

/-! Package PM-B: `wide_same`, `wide_to_i64`, `wide_dim_same` and `narrow_dim`
(`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

theorem wide_nat_same_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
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

theorem wide_same_spec (a b : plan.measures.Wide) (ha : Natural.Wf a.magnitude)
    (hb : Natural.Wf b.magnitude) :
    plan.measures.wide_same a b ⦃ r => r = true → wint a = wint b ⦄ := by
  unfold plan.measures.wide_same
  obtain ⟨na, ma⟩ := a
  obtain ⟨nb, mb⟩ := b
  simp only at ha hb ⊢
  split_ifs with hs
  · step with wide_nat_same_spec ha hb as ⟨r, hr⟩
    rename_i h
    have := hr.mp h
    subst hs
    simp only [wint, this]
  · simp

theorem nat_two {l : List U32} (h : l.length ≤ 2) : nat l = limbAt l 0 + base * limbAt l 1 := by
  match l, h with
  | [], _ => simp [limbAt]
  | [x], _ => simp [limbAt]
  | [x, y], _ => simp [limbAt]

theorem wide_low_u64_spec (a : math.naturals.Natural) :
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

theorem fits_i64_spec (x : I128) :
    plan.types.fits_i64 x ⦃ b => b = true ↔ (-(2 ^ 63 : Int) ≤ x.val ∧ x.val < 2 ^ 63) ⦄ := by
  unfold plan.types.fits_i64
  split_ifs with h
  · have : x.val < -(2 ^ 63 : Int) := by scalar_tac
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    omega
  · have : ¬ x.val < -(2 ^ 63 : Int) := by scalar_tac
    simp only [spec_ok, decide_eq_true_eq]
    constructor
    · intro h2
      have : x.val ≤ 9223372036854775807 := by scalar_tac
      omega
    · intro h2
      have : x.val ≤ 9223372036854775807 := by omega
      scalar_tac

theorem wide_finish_spec (x : I128) (w : Int) (hx : x.val = w) :
    (do
      let b ← plan.types.fits_i64 x
      if b = true then do
          let i2 ← lift (IScalar.cast IScalarTy.I64 x)
          ok (some i2)
        else ok none : Result (Option I64)) ⦃ o => match o with
      | some y => y.val = w
      | none => ¬ (-(2 ^ 63 : Int) ≤ w ∧ w < 2 ^ 63) ⦄ := by
  step with fits_i64_spec as ⟨b, hb⟩
  split_ifs with h
  · have hr := hb.mp h
    step with IScalar.cast_inBounds_spec IScalarTy.I64 x (by
      simp only [IScalar.min, IScalar.max]
      scalar_tac) as ⟨y, hy⟩
    omega
  · simp only [spec_ok]
    intro h2
    exact h (hb.mpr (by omega))

theorem wide_to_i64_spec (hp : Lemma.Ir.Platform64) (a : plan.measures.Wide)
    (ha : Natural.Wf a.magnitude) (hs : Small (Natural.value a.magnitude)) :
    plan.measures.wide_to_i64 a ⦃ o => match o with
      | some x => x.val = wint a
      | none => ¬ (-(2 ^ 63 : Int) ≤ wint a ∧ wint a < 2 ^ 63) ⦄ := by
  unfold plan.measures.wide_to_i64
  have la := wide_len_le ha hs
  have hm := usize_max_64 hp
  have hn := wint_natAbs a
  step with bit_length_spec ha (by omega) as ⟨i, hi⟩
  by_cases h : i > 64#usize
  · simp only [h, ite_true, spec_ok]
    have : ¬ Nat.size (Natural.value a.magnitude) ≤ 64 := by scalar_tac
    rw [Nat.size_le] at this
    omega
  · simp only [h, ite_false]
    have hsz : Nat.size (Natural.value a.magnitude) ≤ 64 := by scalar_tac
    rw [Nat.size_le] at hsz
    have hlen : a.magnitude.limbs.val.length ≤ 2 := by
      rw [Natural.length_iff ha, base_pow]; simpa using hsz
    step with wide_low_u64_spec as ⟨i1, hi1⟩
    have hv : i1.val = Natural.value a.magnitude := by
      rw [hi1, ← nat_two hlen]; rfl
    step with UScalar.hcast_inBounds_spec IScalarTy.I128 i1 (by
      simp only [IScalar.max]; scalar_tac) as ⟨m, hmv⟩
    have hwint : wint a = if a.negative = true then -(Natural.value a.magnitude : Int) else
        (Natural.value a.magnitude : Int) := rfl
    by_cases hng : a.negative = true
    · simp only [hng, ite_true]
      step as ⟨x, hx⟩
      exact wide_finish_spec x (wint a) (by rw [hwint]; split_ifs; omega)
    · have hng' : a.negative = false := by simpa using hng
      simp only [hng', Bool.false_eq_true, ite_false]
      simp only [bind_ok]
      exact wide_finish_spec m (wint a) (by rw [hwint]; split_ifs; omega)


/-- One entry of a `WideDim` equal to the same entry of another. -/
def WEntry (p q : Usize × plan.measures.Wide) : Prop := p.1 = q.1 ∧ wint p.2 = wint q.2

theorem wide_dim_same_loop_spec (a b : Slice (Usize × plan.measures.Wide))
    (ha : ∀ p ∈ a.val, Natural.Wf p.2.magnitude) (hb : ∀ p ∈ b.val, Natural.Wf p.2.magnitude)
    (s0 : Bool) (i0 : Usize) (hi0 : i0.val ≤ a.val.length)
    (hl : s0 = true → a.val.length = b.val.length) :
    loop (fun (q : Bool × Usize) => plan.measures.wide_dim_same_loop.body a b q.1 q.2) (s0, i0) ⦃ r =>
      r = true → s0 = true ∧ a.val.length = b.val.length ∧
        ∀ (j : Nat) (h1 : j < a.val.length) (h2 : j < b.val.length), i0.val ≤ j →
          WEntry a.val[j] b.val[j] ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => i0.val ≤ q.2.val ∧ q.2.val ≤ a.val.length ∧
      (q.1 = true → s0 = true ∧ a.val.length = b.val.length ∧
        ∀ (j : Nat) (h1 : j < a.val.length) (h2 : j < b.val.length), i0.val ≤ j → j < q.2.val →
          WEntry a.val[j] b.val[j]))
  · rintro ⟨s, k⟩ ⟨hk0, hk, hs⟩
    simp only at hk0 hk hs
    unfold plan.measures.wide_dim_same_loop.body
    by_cases hsame : s = true
    · simp only [hsame, ite_true]
      obtain ⟨hs0, hlen, hall⟩ := hs hsame
      by_cases hc : k.val < a.val.length
      · have hc' : k < Slice.len a := by scalar_tac
        simp only [hc', ite_true]
        step as ⟨p, hp, hpe⟩
        step as ⟨q, hq, hqe⟩
        have hkb : k.val < b.val.length := by omega
        have e1 : a.val[k.val] = (p, hp) := hpe.symm
        have e2 : b.val[k.val] = (q, hq) := hqe.symm
        have wp : Natural.Wf hp.magnitude := ha (p, hp) (by rw [← e1]; exact List.getElem_mem _)
        have wq : Natural.Wf hq.magnitude := hb (q, hq) (by rw [← e2]; exact List.getElem_mem _)
        have hmain : ∀ (s1 : Bool) (i4 : Usize), i4.val = k.val + 1 →
            (s1 = true → p = q ∧ wint hp = wint hq) →
            i0.val ≤ i4.val ∧ i4.val ≤ a.val.length ∧
              (s1 = true → s0 = true ∧ a.val.length = b.val.length ∧
                ∀ (j : ℕ) (h1 : j < a.val.length) (h2 : j < b.val.length),
                  i0.val ≤ j → j < i4.val → WEntry a.val[j] b.val[j]) ∧
              a.val.length - i4.val < a.val.length - k.val := by
          intro s1 i4 hi4 h1
          refine ⟨by omega, by omega, fun hs1 => ⟨hs0, hlen, fun j h1' h2' hj hjk => ?_⟩, by omega⟩
          by_cases hjj : j < k.val
          · exact hall j h1' h2' hj hjj
          · have hj' : j = k.val := by omega
            subst hj'
            obtain ⟨h3, h4⟩ := h1 hs1
            have f1 := congrArg Prod.fst e1
            have f2 := congrArg Prod.fst e2
            have g1 := congrArg (fun x => wint x.2) e1
            have g2 := congrArg (fun x => wint x.2) e2
            simp only at f1 f2 g1 g2
            exact ⟨f1.trans (h3.trans f2.symm), g1.trans (h4.trans g2.symm)⟩
        by_cases hpq : p = q
        · simp only [hpq, ite_true]
          step with wide_same_spec hp hq wp wq as ⟨s1, hs1⟩
          step as ⟨i4, hi4⟩
          exact hmain s1 i4 hi4 (fun h => ⟨hpq, hs1 h⟩)
        · simp only [hpq, ite_false, bind_ok]
          step as ⟨i4, hi4⟩
          exact hmain false i4 hi4 (fun h => absurd h (by simp))
      · have hc' : ¬ k < Slice.len a := by scalar_tac
        simp only [hc', ite_false, spec_ok]
        have hk' : k.val = a.val.length := by omega
        intro _
        refine ⟨hs0, hlen, fun j h1 h2 hj => hall j h1 h2 hj (by omega)⟩
    · have : s = false := by simpa using hsame
      simp only [this, Bool.false_eq_true, ite_false, spec_ok]
      simp
  · exact ⟨le_rfl, hi0, fun h => ⟨h, hl h, fun j _ _ hj hj' => absurd hj' (by simp only; omega)⟩⟩

theorem wide_dim_same_proof (a b : Slice (Usize × plan.measures.Wide))
    (ha : ∀ p ∈ a.val, Natural.Wf p.2.magnitude) (hb : ∀ p ∈ b.val, Natural.Wf p.2.magnitude) :
    plan.measures.wide_dim_same a b ⦃ r => r = true →
      a.val.map (fun p => (p.1.val, wint p.2)) = b.val.map (fun p => (p.1.val, wint p.2)) ⦄ := by
  unfold plan.measures.wide_dim_same
  simp only [Slice.len]
  refine spec_mono (wide_dim_same_loop_spec a b ha hb _ 0#usize (by simp) ?_) fun r hr hrt => ?_
  · intro h
    have h' := congrArg (fun x : Usize => x.val) (of_decide_eq_true h)
    simpa [Slice.len] using h'
  · obtain ⟨_, hlen, hall⟩ := hr hrt
    apply List.ext_getElem (by simpa using hlen)
    intro j h1 h2
    have h1' : j < a.val.length := by simpa using h1
    have h2' : j < b.val.length := by simpa using h2
    obtain ⟨e1, e2⟩ := hall j h1' h2' (by simp)
    simp only [List.getElem_map, e2, e1]


/-- The relation between a wide entry and its narrowed entry. -/
def NEntry (p : Usize × plan.measures.Wide) (q : Usize × I64) : Prop :=
  q.1 = p.1 ∧ q.2.val = wint p.2

theorem narrow_dim_loop_spec (hp : Lemma.Ir.Platform64) (a : Slice (Usize × plan.measures.Wide))
    (ha : ∀ p ∈ a.val, Natural.Wf p.2.magnitude)
    (hs : ∀ p ∈ a.val, Small (Natural.value p.2.magnitude)) :
    plan.measures.narrow_dim_loop a (alloc.vec.Vec.new (Usize × I64)) true 0#usize ⦃ r =>
      (r.2 = true → List.Forall₂ NEntry a.val r.1.val) ∧
      (r.2 = false → ∃ p ∈ a.val, ¬ (-(2 ^ 63 : Int) ≤ wint p.2 ∧ wint p.2 < 2 ^ 63)) ⦄ := by
  unfold plan.measures.narrow_dim_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Bool × Usize) =>
      if q.2.1 = true then a.val.length - q.2.2.val else 0)
    (inv := fun q => q.2.2.val ≤ a.val.length ∧
      (q.2.1 = true → List.Forall₂ NEntry (a.val.take q.2.2.val) q.1.val) ∧
      (q.2.1 = false → ∃ p ∈ a.val, ¬ (-(2 ^ 63 : Int) ≤ wint p.2 ∧ wint p.2 < 2 ^ 63)))
  · rintro ⟨out, ok1, k⟩ ⟨hk, hf, hn⟩
    simp only at hk hf hn
    unfold plan.measures.narrow_dim_loop.body
    by_cases hok : ok1 = true
    · simp only [hok, ite_true]
      have hf := hf hok
      by_cases hc : k.val < a.val.length
      · have hc' : k < Slice.len a := by scalar_tac
        simp only [hc', ite_true]
        step as ⟨pp, hpp, hpe⟩
        have e1 : a.val[k.val] = (pp, hpp) := hpe.symm
        have hmem : (pp, hpp) ∈ a.val := by rw [← e1]; exact List.getElem_mem _
        step with wide_to_i64_spec hp hpp (ha _ hmem) (hs _ hmem) as ⟨o, ho⟩
        have hlen : out.val.length = k.val := by
          have := hf.length_eq
          simpa [List.length_take, Nat.min_eq_left hk] using this.symm
        cases o with
        | none =>
          simp only
          step as ⟨i3, hi3⟩
          refine ⟨by omega, fun h => by simp at h, fun _ => ⟨(pp, hpp), hmem, ho⟩, by simp; omega⟩
        | some x =>
          simp only
          step as ⟨out2, hout2⟩
          step as ⟨i3, hi3⟩
          refine ⟨by omega, fun _ => ?_, fun h => by simp at h, by simp; omega⟩
          rw [hout2, hi3, List.take_succ_eq_append_getElem hc]
          have f1 := congrArg Prod.fst e1
          have g1 := congrArg (fun x => wint x.2) e1
          simp only at f1 g1
          exact List.rel_append hf (.cons ⟨f1.symm, ho.trans g1.symm⟩ .nil)
      · have hc' : ¬ k < Slice.len a := by scalar_tac
        simp only [hc', ite_false, spec_ok]
        have hk' : k.val = a.val.length := by omega
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        simpa [hk'] using hf
    · have : ok1 = false := by simpa using hok
      subst this
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      exact ⟨fun h => absurd h (by simp), fun _ => hn rfl⟩
  · exact ⟨by simp, fun h => by simp, fun h => by simp at h⟩


theorem narrow_dim_proof (hp : Lemma.Ir.Platform64) (a : Slice (Usize × plan.measures.Wide))
    (ha : ∀ p ∈ a.val, Natural.Wf p.2.magnitude)
    (hs : ∀ p ∈ a.val, Small (Natural.value p.2.magnitude)) :
    plan.measures.narrow_dim a ⦃ o => match o with
      | some v => List.Forall₂ (fun (p : Usize × plan.measures.Wide) (q : Usize × I64) =>
          q.1 = p.1 ∧ q.2.val = wint p.2) a.val v.val
      | none => ∃ p ∈ a.val, ¬ (-(2 ^ 63 : Int) ≤ wint p.2 ∧ wint p.2 < 2 ^ 63) ⦄ := by
  unfold plan.measures.narrow_dim
  step with narrow_dim_loop_spec hp a ha hs as ⟨out, ok1, hr1, hr2⟩
  by_cases h : ok1 = true
  · simp only [h, ite_true, spec_ok]
    exact hr1 h
  · have h' : ok1 = false := by simpa using h
    subst h'
    simp only [Bool.false_eq_true, ite_false, spec_ok]
    exact hr2 rfl

end Lemma.Link.Meas
