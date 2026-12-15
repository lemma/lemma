module
public import Proofs.Steps.GivenShapeText

/-! Package F2-B: `same_wide_dimension` decides whether a dimension in `i128` is a dimension of `i64`,
and the dimensions that two such lists stand for are equal exactly when the lists are. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The measures and exponents of a wide list. -/
def wideList (v : List (Usize × I128)) : List (Nat × Int) := v.map fun p => (p.1.val, p.2.val)

/-- The measures and exponents of a narrow list. -/
def narrowList (v : List (Usize × I64)) : List (Nat × Int) := v.map fun p => (p.1.val, p.2.val)

theorem gs_wide_eq_of_prefix (w : List (Usize × I128)) (d : List (Usize × I64)) (n : Nat)
    (hl : w.length = d.length) (hn : n = d.length)
    (h : ∀ k, k < n → (wideList w)[k]? = (narrowList d)[k]?) : wideList w = narrowList d := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · exact h k hk
  · have h1 : (wideList w)[k]? = none := by
      simp only [wideList, List.getElem?_map, List.getElem?_eq_none_iff.mpr (by omega : w.length ≤ k)]
      rfl
    have h2 : (narrowList d)[k]? = none := by
      simp only [narrowList, List.getElem?_map, List.getElem?_eq_none_iff.mpr (by omega : d.length ≤ k)]
      rfl
    rw [h1, h2]

theorem gs_same_wide_loop (wide : Slice (Usize × I128)) (d : Slice (Usize × I64)) (same : Bool)
    (i : Usize) (hi : i.val ≤ d.val.length)
    (hs : same = true ↔ wide.val.length = d.val.length ∧
      ∀ k, k < i.val → (wideList wide.val)[k]? = (narrowList d.val)[k]?) :
    eval.context.same_wide_dimension_loop wide d same i
      ⦃ b => b = true ↔ wideList wide.val = narrowList d.val ⦄ := by
  unfold eval.context.same_wide_dimension_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      (q.1 = true ↔ wide.val.length = d.val.length ∧
        ∀ k, k < q.2.val → (wideList wide.val)[k]? = (narrowList d.val)[k]?))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold eval.context.same_wide_dimension_loop.body
    by_cases h1 : o = true
    · simp only [h1, ↓reduceIte]
      have hall := ho.mp h1
      by_cases h2 : j.val < d.val.length
      · have h3 : j < Slice.len d := by simp [Slice.len]; scalar_tac
        simp only [h3, ↓reduceIte]
        have hw : j.val < wide.val.length := by omega
        step as ⟨p, hp, hpw⟩
        step as ⟨q, hq, hqd⟩
        have hwj : (wideList wide.val)[j.val]? = some (p.val, hp.val) := by
          have : wide.val[j.val]? = some (p, hp) := by
            rw [List.getElem?_eq_getElem hw]; simp [← hpw]
          simp [wideList, List.getElem?_map, this]
        have hdj : (narrowList d.val)[j.val]? = some (q.val, hq.val) := by
          have : d.val[j.val]? = some (q, hq) := by
            rw [List.getElem?_eq_getElem h2]; simp [← hqd]
          simp [narrowList, List.getElem?_map, this]
        obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, j + 1#usize = ok i3 ∧ i3.val = j.val + 1 := by
          obtain ⟨i3, hi3, hv⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
            (by scalar_tac))
          exact ⟨i3, hi3, by simpa using hv⟩
        have hcast : lift (IScalar.cast IScalarTy.I128 hq) = ok (IScalar.cast IScalarTy.I128 hq) := by
          simp [lift]
        have hcv : (IScalar.cast IScalarTy.I128 hq).val = hq.val :=
          IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])
        have fin : ∀ s1 : Bool, (s1 = true ↔ p.val = q.val ∧ hp.val = hq.val) →
            i3.val ≤ d.val.length ∧
              (s1 = true ↔ wide.val.length = d.val.length ∧ ∀ k, k < i3.val →
                (wideList wide.val)[k]? = (narrowList d.val)[k]?) ∧
              d.val.length - i3.val < d.val.length - j.val := by
          intro s1 hs1
          refine ⟨by omega, ?_, by omega⟩
          rw [hs1]
          constructor
          · rintro ⟨h4, h5⟩
            refine ⟨hall.1, fun k hk => ?_⟩
            by_cases hkj : k = j.val
            · subst hkj
              rw [hwj, hdj, h4, h5]
            · exact hall.2 k (by omega)
          · rintro ⟨-, h⟩
            have := h j.val (by omega)
            rw [hwj, hdj] at this
            simp only [Option.some.injEq, Prod.mk.injEq] at this
            exact this
        by_cases hpq : p = q
        · simp only [hpq, ↓reduceIte, hcast, bind_ok, hi3, spec_ok]
          refine fin _ ?_
          simp only [hpq, true_and, decide_eq_true_eq]
          constructor
          · intro h; rw [h, hcv]
          · intro h; exact IScalar.eq_of_val_eq (h.trans hcv.symm)
        · simp only [hpq, ↓reduceIte, bind_ok, hi3, spec_ok]
          refine fin false ?_
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro h
          exact absurd (UScalar.val_eq_imp _ _ h) hpq
      · have hjl : j.val = d.val.length := by omega
        have h3 : ¬ j < Slice.len d := by simp [Slice.len]; omega
        simp only [h3, ↓reduceIte, spec_ok, true_iff]
        exact gs_wide_eq_of_prefix wide.val d.val j.val hall.1 hjl hall.2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        exfalso
        apply h1
        rw [ho]
        have hl : wide.val.length = d.val.length := by
          have := congrArg List.length h
          simpa [wideList, narrowList] using this
        exact ⟨hl, fun k _ => by rw [h]⟩
  · exact ⟨hi, hs⟩

/-- The exponent of a measure in a list of measures and exponents. -/
def dimAtZ (v : List (Nat × Int)) (m : Nat) : Int :=
  ((v.find? fun p => p.1 == m).map fun p => p.2).getD 0

theorem dimAtZ_cons (k : Nat) (e : Int) (l : List (Nat × Int)) (m : Nat) :
    dimAtZ ((k, e) :: l) m = if k = m then e else dimAtZ l m := by
  by_cases h : k = m <;> simp [dimAtZ, h]

theorem dimAtZ_cons_eq (k : Nat) (e : Int) (l : List (Nat × Int)) (m : Nat) (h : k = m) :
    dimAtZ ((k, e) :: l) m = e := by simp [dimAtZ_cons, h]

theorem dimAtZ_cons_ne (k : Nat) (e : Int) (l : List (Nat × Int)) (m : Nat) (h : k ≠ m) :
    dimAtZ ((k, e) :: l) m = dimAtZ l m := by simp [dimAtZ_cons, h]

theorem dimAtZ_nil (m : Nat) : dimAtZ [] m = 0 := by simp [dimAtZ]

theorem dimAtZ_gt {l : List (Nat × Int)} {m : Nat} (h : ∀ p ∈ l, m < p.1) : dimAtZ l m = 0 := by
  have : l.find? (fun p => p.1 == m) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := h p hp
    simp; omega
  simp [dimAtZ, this]

theorem dimZ_inj : ∀ (v w : List (Nat × Int)),
    (v.map (·.1)).Pairwise (· < ·) → (w.map (·.1)).Pairwise (· < ·) →
    (∀ p ∈ v, p.2 ≠ 0) → (∀ p ∈ w, p.2 ≠ 0) → (∀ m, dimAtZ v m = dimAtZ w m) → v = w
  | [], [], _, _, _, _, _ => rfl
  | [], (k, e) :: w, _, _, _, hw, h => by
    have := h k
    rw [dimAtZ_nil, dimAtZ_cons] at this
    simp at this
    exact absurd this.symm (hw (k, e) (by simp))
  | (k, e) :: v, [], _, _, hv, _, h => by
    have := h k
    rw [dimAtZ_nil, dimAtZ_cons] at this
    simp at this
    exact absurd this (hv (k, e) (by simp))
  | (k, e) :: v, (k', e') :: w, sv, sw, hv, hw, h => by
    rw [List.map_cons, List.pairwise_cons] at sv sw
    have hvgt : ∀ p ∈ v, k < p.1 := fun p hp => sv.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hwgt : ∀ p ∈ w, k' < p.1 := fun p hp => sw.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hkk : k = k' := by
      rcases lt_trichotomy k k' with hl | hl | hl
      · have := h k
        rw [dimAtZ_cons_eq _ _ _ _ rfl, dimAtZ_cons_ne _ _ _ _ (by omega),
          dimAtZ_gt (fun p hp => lt_trans hl (hwgt p hp))] at this
        exact absurd this (hv (k, e) (by simp))
      · exact hl
      · have := h k'
        rw [dimAtZ_cons_ne _ _ _ _ (by omega), dimAtZ_cons_eq _ _ _ _ rfl,
          dimAtZ_gt (fun p hp => lt_trans hl (hvgt p hp))] at this
        exact absurd this.symm (hw (k', e') (by simp))
    subst hkk
    have hee : e = e' := by
      have := h k
      rwa [dimAtZ_cons_eq _ _ _ _ rfl, dimAtZ_cons_eq _ _ _ _ rfl] at this
    subst hee
    have := dimZ_inj v w sv.2 sw.2 (fun p hp => hv p (by simp [hp]))
      (fun p hp => hw p (by simp [hp])) (by
        intro m
        by_cases hm : k = m
        · rw [dimAtZ_gt (fun p hp => by have := hvgt p hp; omega),
            dimAtZ_gt (fun p hp => by have := hwgt p hp; omega)]
        · have := h m
          rwa [dimAtZ_cons_ne _ _ _ _ hm, dimAtZ_cons_ne _ _ _ _ hm] at this)
    rw [this]

/-- A list stands for a dimension. -/
def DimZ (L : List (Nat × Int)) (D : Dimension) : Prop :=
  (L.map (·.1)).Pairwise (· < ·) ∧ (∀ p ∈ L, p.2 ≠ 0) ∧ ∀ m, D m = dimAtZ L m

theorem DimZ.inj {L L' : List (Nat × Int)} {D : Dimension} (h : DimZ L D) (h' : DimZ L' D) :
    L = L' :=
  dimZ_inj L L' h.1 h'.1 h.2.1 h'.2.1 fun m => by rw [← h.2.2 m, ← h'.2.2 m]

theorem DimZ.functional {L : List (Nat × Int)} {D D' : Dimension} (h : DimZ L D) (h' : DimZ L D') :
    D = D' := by
  ext m
  rw [h.2.2 m, h'.2.2 m]

theorem dimZ_of_narrow {d : List (Usize × I64)} {D : Dimension} (h : DimListRep d D) :
    DimZ (narrowList d) D := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa [narrowList, List.map_map, Function.comp_def] using h.1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (h.2.1 q hq).2
  · rw [h.2.2 m]
    simp [dimAtZ, narrowList, List.find?_map, Function.comp_def]

theorem dimZ_of_wide {d : List (Usize × I128)} {D : Dimension}
    (h : WideDimRep (d.map fun p => (p.1, p.2.val)) D) : DimZ (wideList d) D := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa [wideList, List.map_map, Function.comp_def] using h1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (h2 (q.1, q.2.val) (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
  · rw [h3 m]
    simp [dimAtZ, wideList, List.find?_map, Function.comp_def]

/-- `same_wide_dimension` decides whether the dimensions that two lists stand for are the same. -/
theorem gs_same_wide (wide : Slice (Usize × I128)) (d : Slice (Usize × I64)) (D1 D2 : Dimension)
    (h1 : WideDimRep (wide.val.map fun p => (p.1, p.2.val)) D1) (h2 : DimListRep d.val D2) :
    eval.context.same_wide_dimension wide d ⦃ b => b = true ↔ D1 = D2 ⦄ := by
  unfold eval.context.same_wide_dimension
  have hw := dimZ_of_wide h1
  have hn := dimZ_of_narrow h2
  refine spec_mono (gs_same_wide_loop wide d _ 0#usize (by simp) ?_) ?_
  · have hl : (Slice.len wide = Slice.len d) ↔ wide.val.length = d.val.length := by
      constructor
      · intro h; simpa [Slice.len] using congrArg UScalar.val h
      · intro h; exact UScalar.val_eq_imp _ _ (by simpa [Slice.len] using h)
    simp [hl]
  · intro b hb
    rw [hb]
    constructor
    · intro he
      rw [he] at hw
      exact hw.functional hn
    · rintro rfl
      exact hw.inj hn

end Lemma.Link
