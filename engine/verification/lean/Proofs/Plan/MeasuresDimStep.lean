module
public import Proofs.Plan.MeasuresDimSem

/-! One step of `dim_wide`: `dim_of_step`, `dim_step`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem derived_inj {P : Program} {x : Nat} {fs gs : List (Nat × Int)}
    (h1 : P.measures[x]? = some (.derived fs)) (h2 : P.measures[x]? = some (.derived gs)) :
    fs = gs := by
  rw [h1] at h2; exact MeasureDecl.derived.inj (Option.some.inj h2)

theorem step_inner {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice (alloc.vec.Vec (Usize × plan.measures.Wide))) (i x : Usize)
    (hix : ids.val[i.val]? = some x) (hcl : Closed P ids.val)
    (hcur : CurOk P P.measures.length k ids.val cur.val)
    (fs : List (Nat × Int)) (hfs : P.measures[x.val]? = some (.derived fs))
    (hfl : fs.length < nameLimit) (d : alloc.vec.Vec (Usize × plan.measures.Wide)) (j : Usize)
    (hj : j.val ≤ fs.length)
    (hd : WDimOk P.measures.length (j.val * (2 ^ 31 * 2 ^ (63 * k))) d.val)
    (hv : ∀ m, wval d.val m = dsum P k fs j.val m) :
    plan.measures.dim_of_step_loop rp ids cur i d j ⦃ r =>
      WDimOk P.measures.length (fs.length * (2 ^ 31 * 2 ^ (63 * k))) r.val ∧
        ∀ m, wval r.val m = dsum P k fs fs.length m ⦄ := by
  unfold plan.measures.dim_of_step_loop
  have hfc : fcount P x.val = fs.length := by simp [fcount, hfs]
  have capacity := hp.2.1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.measures.Wide) × Usize) =>
      fs.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.length ∧
      WDimOk P.measures.length (q.2.val * (2 ^ 31 * 2 ^ (63 * k))) q.1.val ∧
      ∀ m, wval q.1.val m = dsum P k fs q.2.val m)
  · rintro ⟨d1, j1⟩ ⟨hj1, hd1, hv1⟩
    simp only at hj1 hd1 hv1
    dsimp only
    unfold plan.measures.dim_of_step_loop.body
    rw [Lemma.Link.slice_at i hix]
    simp only [bind_ok]
    step with factor_count_spec h x as ⟨c, hc⟩
    by_cases hjc : j1 < c
    · simp only [hjc, ↓reduceIte]
      have hjl : j1.val < fs.length := by scalar_tac
      step with factor_measure_spec h x j1 (by omega) as ⟨f, fs', y, hfs', hfy, hf⟩
      have := derived_inj hfs hfs'
      subst this
      have hxm : x ∈ ids.val := List.mem_of_getElem? hix
      have hcov := hcl x hxm j1.val (by rw [hfc]; exact hjl) fs y hfs hfy
      have hdsum := dsum_succ P k fs j1.val y hfy
      have hKM : j1.val * (2 ^ 31 * 2 ^ (63 * k)) ≤ (j1.val + 1) * (2 ^ 31 * 2 ^ (63 * k)) :=
        Nat.mul_le_mul_right _ (by omega)
      step with position_spec ids f as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [bind_ok]
        step as ⟨j', hj'⟩
        have hy0 : P.dimFuel k y.1 = 0 := by
          apply dimFuel_none
          rw [List.getElem?_eq_none_iff]
          by_contra hcon
          obtain ⟨z, hz, hzy⟩ := hcov (by omega)
          exact ho z hz (UScalar.eq_of_val_eq (by rw [hzy, hf.1]))
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hj']; exact hd1.mono hKM
        · intro m; rw [hv1 m, hj', hdsum m, hy0]; simp
      | some p =>
        step with factor_exponent_spec h x j1 (by omega) as ⟨z, fs2, y2, hfs2, hfy2, hz⟩
        have := derived_inj hfs hfs2
        subst this
        have hy2 : y = y2 := by rw [hfy] at hfy2; exact (Option.some.inj hfy2)
        subst hy2
        step as ⟨w, hw1, hw2⟩
        have hpl : p.val < cur.val.length := by
          have := (List.getElem?_eq_some_iff.mp ho).1
          rw [← hcur.1] at this
          have := hcur.1; omega
        obtain ⟨v, hvp⟩ : ∃ v, cur.val[p.val]? = some v := ⟨cur.val[p.val], List.getElem?_eq_getElem hpl⟩
        rw [Lemma.Link.slice_at p hvp]
        simp only [bind_ok]
        have hcv := hcur.2 p.val f v ho hvp
        have hexp := hz.2
        have hzabs : (wint w).natAbs ≤ 2 ^ 31 := by
          rw [hw2, hz.1]; unfold Exponent exponentLimit at hexp; omega
        have hjn : j1.val < 2 ^ 32 := by
          have : fs.length < nameLimit := hfl
          unfold nameLimit at this; omega
        have hsd : Small (j1.val * (2 ^ 31 * 2 ^ (63 * k))) := by
          refine small_of_le (e := 63 + 63 * k) ?_ ?_
          · calc j1.val * (2 ^ 31 * 2 ^ (63 * k)) ≤ 2 ^ 32 * (2 ^ 31 * 2 ^ (63 * k)) :=
                Nat.mul_le_mul_right _ (by omega)
              _ = 2 ^ (63 + 63 * k) := by rw [← pow_add, ← pow_add]; ring_nf
          · omega
        have hsk : Small (2 ^ 31) := small_of_le (e := 31) le_rfl (by omega)
        have hse : Small (2 ^ (63 * k)) := small_of_le (e := 63 * k) le_rfl (by omega)
        have hs : Small (j1.val * (2 ^ 31 * 2 ^ (63 * k)) + 2 ^ 31 * 2 ^ (63 * k)) := by
          refine small_of_le (e := 63 + 63 * k) ?_ ?_
          · calc j1.val * (2 ^ 31 * 2 ^ (63 * k)) + 2 ^ 31 * 2 ^ (63 * k)
                = (j1.val + 1) * (2 ^ 31 * 2 ^ (63 * k)) := by ring
              _ ≤ 2 ^ 32 * (2 ^ 31 * 2 ^ (63 * k)) := Nat.mul_le_mul_right _ (by omega)
              _ = 2 ^ (63 + 63 * k) := by rw [← pow_add, ← pow_add]; ring_nf
          · omega
        have hax := wide_dim_axpy_spec (alloc.vec.Vec.deref d1) (alloc.vec.Vec.deref v) w
          P.measures.length _ _ _ hp.1 (by simpa using hd1)
          (by simpa using hcv.1) hw1 hzabs hsd hsk hse hs
        step with hax as ⟨out, hout1, hout2⟩
        step as ⟨j', hj'⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hj']
          refine hout1.mono (le_of_eq ?_)
          ring
        · intro m
          rw [hout2 m, hj', hdsum m]
          rw [hw2, hz.1]
          have h1 := hv1 m
          have h3 := hcv.2 m
          have hfv : f.val = y.1 := hf.1
          rw [hfv] at h3
          simp only [deref_val]
          rw [h1, h3]
    · simp only [hjc, ↓reduceIte, spec_ok]
      have : j1.val = fs.length := by scalar_tac
      exact ⟨by rw [← this]; exact hd1, fun m => by rw [← this]; exact hv1 m⟩
  · exact ⟨hj, hd, hv⟩

/-- The basis vector of an own measure is its dimension at every positive fuel. -/
theorem own_dim_spec {P : Program} (x : Usize) (hxn : x.val < P.measures.length)
    (hown : P.measures[x.val]? = some .own) (k : Nat) :
    (do let w ← plan.measures.wide_of 1#i64
        (alloc.vec.Vec.new _).push (x, w)) ⦃ v =>
      WDimOk P.measures.length (2 ^ (63 * (k + 1))) v.val ∧
        ∀ m, wval v.val m = P.dimFuel (k + 1) x.val m ⦄ := by
  step as ⟨w, hw1, hw2⟩
  step as ⟨v, hv⟩
  have hvl : v.val = [(x, w)] := by simpa using hv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hvl]; simp
  · intro q hq
    rw [hvl] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨hxn, hw1, ?_, ?_⟩
    · simp [hw2]
    · have : (wint w).natAbs = 1 := by simp [hw2]
      rw [this]; exact Nat.one_le_two_pow
  · intro m
    rw [dimFuel_own P k x.val hown, hvl]
    unfold wval
    by_cases hx : x.val = m
    · simp [hx, hw2]
    · simp [hx]

theorem dim_of_step_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length)
    (hC : ∀ md ∈ P.measures, md.Counted) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice (alloc.vec.Vec (Usize × plan.measures.Wide))) (i x : Usize)
    (hix : ids.val[i.val]? = some x) (hcl : Closed P ids.val)
    (hlt : ∀ y ∈ ids.val, y.val < P.measures.length)
    (hcur : CurOk P P.measures.length k ids.val cur.val) :
    plan.measures.dim_of_step rp ids cur i ⦃ v =>
      WDimOk P.measures.length (2 ^ (63 * (k + 1))) v.val ∧
        ∀ m, wval v.val m = P.dimFuel (k + 1) x.val m ⦄ := by
  unfold plan.measures.dim_of_step
  rw [Lemma.Link.slice_at i hix]
  simp only [bind_ok]
  have hxn : x.val < P.measures.length := hlt x (List.mem_of_getElem? hix)
  step with is_own_spec h x as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    have hown := hb.mp hbt
    exact own_dim_spec x hxn hown k
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨pm, hpm⟩ : ∃ pm, P.measures[x.val]? = some pm := ⟨P.measures[x.val], by simp [hxn]⟩
    cases pm with
    | own => exact absurd (hb.mpr hpm) hbt
    | derived fs =>
      have hfl : fs.length < nameLimit := by
        have hmem : MeasureDecl.derived fs ∈ P.measures := List.mem_of_getElem? hpm
        exact hC _ hmem
      have := step_inner h hp k hk ids cur i x hix hcl hcur fs hpm hfl
        (alloc.vec.Vec.new (Usize × plan.measures.Wide)) 0#usize (by simp)
        (by simp [WDimOk, alloc.vec.Vec.new]) (by intro m; simp [wval, dsum, alloc.vec.Vec.new])
      step with this as ⟨r, hr1, hr2⟩
      refine ⟨hr1.mono ?_, fun m => by rw [hr2 m, ← dsum_full P k m fs x.val hpm]⟩
      calc fs.length * (2 ^ 31 * 2 ^ (63 * k)) ≤ 2 ^ 32 * (2 ^ 31 * 2 ^ (63 * k)) :=
            Nat.mul_le_mul_right _ (by unfold nameLimit at hfl; omega)
        _ = 2 ^ (63 * (k + 1)) := by rw [← pow_add, ← pow_add]; ring_nf

theorem dim_step_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length)
    (hC : ∀ md ∈ P.measures, md.Counted) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice (alloc.vec.Vec (Usize × plan.measures.Wide)))
    (hcl : Closed P ids.val) (hlt : ∀ y ∈ ids.val, y.val < P.measures.length)
    (hcur : CurOk P P.measures.length k ids.val cur.val) :
    plan.measures.dim_step rp ids cur ⦃ next => CurOk P P.measures.length (k + 1) ids.val next.val ⦄ := by
  unfold plan.measures.dim_step plan.measures.dim_step_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.measures.Wide)) × Usize) =>
      ids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ids.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ (i' : Nat) (x : Usize) (v : alloc.vec.Vec (Usize × plan.measures.Wide)),
        i' < q.2.val → ids.val[i']? = some x → q.1.val[i']? = some v →
        WDimOk P.measures.length (2 ^ (63 * (k + 1))) v.val ∧
          ∀ m, wval v.val m = P.dimFuel (k + 1) x.val m)
  · rintro ⟨nx, i⟩ ⟨hi, hl, hall⟩
    simp only at hi hl hall
    dsimp only
    unfold plan.measures.dim_step_loop.body
    by_cases hlt2 : i.val < ids.val.length
    · have hl2 : i < Slice.len ids := by scalar_tac
      simp only [hl2, ↓reduceIte]
      have hel : ids.val[i.val]? = some ids.val[i.val] := List.getElem?_eq_getElem hlt2
      step with dim_of_step_spec h hp hC k hk ids cur i ids.val[i.val] hel hcl hlt hcur as ⟨v, hv1, hv2⟩
      have hmax : ids.val.length ≤ Usize.max := ids.property
      step as ⟨nx', hnx⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hnx]; simp [hl]; omega
      · intro i2 x2 v2 hi2 hx2 hv2'
        rw [hi'] at hi2
        rcases Nat.lt_or_ge i2 i.val with hlt3 | hge
        · apply hall i2 x2 v2 hlt3 hx2
          rw [hnx, List.getElem?_append_left (by omega)] at hv2'; exact hv2'
        · have : i2 = i.val := by omega
          subst this
          rw [hnx, List.getElem?_append_right (by omega)] at hv2'
          have h0 : i.val - nx.val.length = 0 := by omega
          rw [h0] at hv2'
          simp at hv2'
          rw [hel] at hx2
          have hx3 : x2 = ids.val[i.val] := (Option.some.inj hx2).symm
          rw [← hv2', hx3]
          exact ⟨hv1, hv2⟩
    · have hl2 : ¬ i < Slice.len ids := by scalar_tac
      simp only [hl2, ↓reduceIte, spec_ok]
      have : i.val = ids.val.length := by omega
      refine ⟨by omega, ?_⟩
      intro i2 x2 v2 hx2 hv2
      exact hall i2 x2 v2 (by rw [this]; exact (List.getElem?_eq_some_iff.mp hx2).1) hx2 hv2
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], ?_⟩
    intro i' x v hi'; simp at hi'

end Lemma.Link.Meas
