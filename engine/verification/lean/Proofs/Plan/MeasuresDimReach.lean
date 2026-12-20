module
public import Proofs.Plan.MeasuresDimLoops

/-! `reachable_measures`: the measures a measure is declared from, directly or through
others, and itself: closed under the factors that are measures of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- The factor `j` of the measure `x`, if it is a measure of the program, is in `l`. -/
def Covered (P : Program) (l : List Usize) (x j : Nat) : Prop :=
  ∀ fs y, P.measures[x]? = some (.derived fs) → fs[j]? = some y → y.1 < P.measures.length →
    ∃ z ∈ l, z.val = y.1

theorem Covered.mono {P : Program} {l l' : List Usize} {x j : Nat} (h : Covered P l x j)
    (hl : l ⊆ l') : Covered P l' x j := by
  intro fs y h1 h2 h3
  obtain ⟨z, hz, hzy⟩ := h fs y h1 h2 h3
  exact ⟨z, hl hz, hzy⟩

/-- The list is of distinct measures of the program. -/
def Nd (n : Nat) (l : List Usize) : Prop := (l.map (·.val)).Nodup ∧ ∀ x ∈ l, x.val < n

theorem reach_inner {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hn : P.measures.length < nameLimit) (i : Usize)
    (seen : alloc.vec.Vec Usize) (x : Usize) (hix : seen.val[i.val]? = some x) (j : Usize)
    (hnd : Nd P.measures.length seen.val) (hj : j.val ≤ fcount P x.val)
    (hdone : ∀ j' < j.val, Covered P seen.val x.val j') :
    plan.measures.reachable_measures_loop0_loop0 rp seen i j ⦃ r => r.1 = rp ∧
      seen.val <+: r.2.val ∧ Nd P.measures.length r.2.val ∧
      ∀ j' < fcount P x.val, Covered P r.2.val x.val j' ⦄ := by
  unfold plan.measures.reachable_measures_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => fcount P x.val - q.2.val)
    (inv := fun q => q.2.val ≤ fcount P x.val ∧ seen.val <+: q.1.val ∧
      Nd P.measures.length q.1.val ∧ ∀ j' < q.2.val, Covered P q.1.val x.val j')
  · rintro ⟨s1, k⟩ ⟨hk, hpre, hnd1, hcov⟩
    simp only at hk hpre hnd1 hcov
    dsimp only
    unfold plan.measures.reachable_measures_loop0_loop0.body
    have hix1 : s1.val[i.val]? = some x := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht] at *
      have : i.val < seen.val.length := (List.getElem?_eq_some_iff.mp hix).1
      rw [List.getElem?_append_left this]; exact hix
    rw [Lemma.Link.vec_at i hix1]
    simp only [bind_ok]
    step with factor_count_spec h x as ⟨c, hc⟩
    by_cases hkc : k < c
    · simp only [hkc, ↓reduceIte]
      have hkc' : k.val < fcount P x.val := by scalar_tac
      have hfm := factor_measure_spec h x k hkc'
      step with hfm as ⟨f, fs, y, hfs, hfy, hf⟩
      have hn1 : s1.val.length ≤ P.measures.length := nd_len hnd1.1 hnd1.2
      have hmax := hp.1
      have hxk : Covered P s1.val x.val k.val → ∀ j' < k.val + 1, Covered P s1.val x.val j' := by
        intro hk1 j' hj'
        rcases Nat.lt_or_ge j' k.val with hl | hl
        · exact hcov j' hl
        · have : j' = k.val := by omega
          subst this; exact hk1
      have hfinish : ∀ (s2 : alloc.vec.Vec Usize) (k' : Usize), k'.val = k.val + 1 →
          s1.val ⊆ s2.val → s1.val <+: s2.val → Nd P.measures.length s2.val →
          Covered P s2.val x.val k.val →
          k'.val ≤ fcount P x.val ∧ seen.val <+: s2.val ∧ Nd P.measures.length s2.val ∧
            (∀ j' < k'.val, Covered P s2.val x.val j') ∧
            fcount P x.val - k'.val < fcount P x.val - k.val := by
        intro s2 k' hk' hsub hpre2 hnd2 hcv
        refine ⟨by omega, hpre.trans hpre2, hnd2, ?_, by omega⟩
        intro j' hj'
        rcases Nat.lt_or_ge j' k.val with hl | hl
        · exact (hcov j' hl).mono hsub
        · have : j' = k.val := by omega
          subst this; exact hcv
      have hlen : f.val < rp.measures.val.length ↔ f < rp.measures.len := by
        constructor <;> intro hh <;> scalar_tac
      by_cases hf1 : f < rp.measures.len
      · simp only [hf1, ↓reduceIte]
        step with Lemma.Link.Tt_contains_slice s1.deref f as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte, bind_ok]
          have hmem : f ∈ s1.val := by simpa [alloc.vec.Vec.deref] using hb.mp hbt
          step as ⟨k', hk'⟩
          refine hfinish s1 k' hk' (fun a ha => ha) (List.prefix_refl _) hnd1 ?_
          intro fs' y' hfs' hfy' hy'
          have : fs' = fs := by
            rw [hfs] at hfs'; exact (MeasureDecl.derived.inj (Option.some.inj hfs')).symm
          subst this
          have : y' = y := by rw [hfy] at hfy'; exact (Option.some.inj hfy').symm
          subst this
          exact ⟨f, hmem, hf.1⟩
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          have hnm : f ∉ s1.val := by
            intro hm; exact hbt (hb.mpr (by simpa [alloc.vec.Vec.deref] using hm))
          have hlt : s1.val.length < Usize.max := by
            have : P.measures.length < nameLimit := hn
            unfold nameLimit at this; omega
          step as ⟨s2, hs2⟩
          have hfl : f.val < P.measures.length := by
            have := hlen.mpr hf1; rw [meas_len h] at this; exact this
          step as ⟨k', hk'⟩
          refine hfinish s2 k' hk' ?_ ?_ ⟨?_, ?_⟩ ?_
          · intro a ha; rw [hs2]; simp [ha]
          · rw [hs2]; exact List.prefix_append _ _
          · rw [hs2]; simp only [List.map_append, List.map_cons, List.map_nil]
            refine List.Nodup.append hnd1.1 (List.nodup_singleton _) ?_
            intro a ha hb2
            simp only [List.mem_singleton] at hb2
            obtain ⟨z, hz, hza⟩ := List.mem_map.mp ha
            apply hnm
            have : z = f := UScalar.eq_of_val_eq (hza.trans hb2)
            exact this ▸ hz
          · rw [hs2]; intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hnd1.2 a ha
            · simp at ha; subst ha; exact hfl
          · intro fs' y' hfs' hfy' hy'
            have : fs' = fs := by
              rw [hfs] at hfs'; exact (MeasureDecl.derived.inj (Option.some.inj hfs')).symm
            subst this
            have : y' = y := by rw [hfy] at hfy'; exact (Option.some.inj hfy').symm
            subst this
            exact ⟨f, by rw [hs2]; simp, hf.1⟩
      · simp only [hf1, ↓reduceIte, bind_ok]
        step as ⟨k', hk'⟩
        refine hfinish s1 k' hk' (fun a ha => ha) (List.prefix_refl _) hnd1 ?_
        intro fs' y' hfs' hfy' hy'
        have : fs' = fs := by
          rw [hfs] at hfs'; exact (MeasureDecl.derived.inj (Option.some.inj hfs')).symm
        subst this
        have : y' = y := by rw [hfy] at hfy'; exact (Option.some.inj hfy').symm
        subst this
        exfalso
        have := hlen.mp (by rw [← hf.1] at hy'; rw [meas_len h]; exact hy'  )
        exact hf1 this
    · simp only [hkc, ↓reduceIte, spec_ok]
      have : k.val = fcount P x.val := by scalar_tac
      refine ⟨trivial, hpre, hnd1, fun j' hj' => hcov j' (by omega)⟩
  · refine ⟨hj, List.prefix_refl _, hnd, hdone⟩

/-- The measures `l` and the factors of each that are measures of the program. -/
def Closed (P : Program) (l : List Usize) : Prop :=
  ∀ x ∈ l, ∀ j < fcount P x.val, Covered P l x.val j

theorem reach_outer {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hn : P.measures.length < nameLimit) (seen : alloc.vec.Vec Usize)
    (i : Usize) (hnd : Nd P.measures.length seen.val) (hi : i.val ≤ seen.val.length)
    (hproc : ∀ x ∈ seen.val.take i.val, ∀ j < fcount P x.val, Covered P seen.val x.val j) :
    plan.measures.reachable_measures_loop0 rp seen i ⦃ ids =>
      seen.val <+: ids.val ∧ Nd P.measures.length ids.val ∧ Closed P ids.val ⦄ := by
  unfold plan.measures.reachable_measures_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Program × alloc.vec.Vec Usize × Usize) =>
      P.measures.length - q.2.2.val)
    (inv := fun q => q.1 = rp ∧ q.2.2.val ≤ q.2.1.val.length ∧ seen.val <+: q.2.1.val ∧
      Nd P.measures.length q.2.1.val ∧
      ∀ x ∈ q.2.1.val.take q.2.2.val, ∀ j < fcount P x.val, Covered P q.2.1.val x.val j)
  · rintro ⟨pr, s1, k⟩ ⟨hpr, hk, hpre, hnd1, hproc1⟩
    simp only at hpr hk hpre hnd1 hproc1
    subst hpr
    dsimp only
    unfold plan.measures.reachable_measures_loop0.body
    by_cases hlt : k.val < s1.val.length
    · have hl : k < alloc.vec.Vec.len s1 := by scalar_tac
      simp only [hl, ↓reduceIte]
      have hel : s1.val[k.val]? = some s1.val[k.val] := List.getElem?_eq_getElem hlt
      have hin := reach_inner h hp hn k s1 s1.val[k.val] hel 0#usize hnd1 (by simp)
        (by intro j' hj'; simp at hj')
      step with hin as ⟨pr', sv, hr1, hr2, hr3, hr4⟩
      step as ⟨k', hk'⟩
      have hn1 : s1.val.length ≤ P.measures.length := nd_len hnd1.1 hnd1.2
      have hn2 : sv.val.length ≤ P.measures.length := nd_len hr3.1 hr3.2
      have hsub : s1.val ⊆ sv.val := hr2.subset
      have hlens : s1.val.length ≤ sv.val.length := hr2.length_le
      refine ⟨hr1, by omega, hpre.trans hr2, hr3, ?_, by omega⟩
      intro x hx j hj
      have htk : sv.val.take (k.val + 1) = s1.val.take (k.val + 1) := by
        obtain ⟨t, ht⟩ := hr2
        rw [← ht, List.take_append_of_le_length (by omega)]
      rw [hk', htk, List.take_add_one, List.getElem?_eq_getElem hlt] at hx
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact (hproc1 x hx j hj).mono hsub
      · subst hx; exact hr4 j hj
    · have hl : ¬ k < alloc.vec.Vec.len s1 := by scalar_tac
      simp only [hl, ↓reduceIte, spec_ok]
      refine ⟨hpre, hnd1, ?_⟩
      intro x hx j hj
      apply hproc1 x _ j hj
      rw [List.take_of_length_le (by omega)]; exact hx
  · refine ⟨rfl, hi, List.prefix_refl _, hnd, hproc⟩

theorem reachable_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hn : P.measures.length < nameLimit) (m : Usize)
    (hm : m.val < P.measures.length) :
    plan.measures.reachable_measures rp m ⦃ ids =>
      ids.val.head? = some m ∧ Nd P.measures.length ids.val ∧ Closed P ids.val ⦄ := by
  unfold plan.measures.reachable_measures
  step with single_spec m as ⟨seen, hseen⟩
  have hnd : Nd P.measures.length seen.val := by
    rw [hseen]; refine ⟨by simp, ?_⟩; intro a ha; simp at ha; subst ha; exact hm
  have := reach_outer h hp hn seen 0#usize hnd (by simp) (by intro x hx; simp at hx)
  step with this as ⟨ids, hpre, hnd2, hcl⟩
  refine ⟨?_, hnd2, hcl⟩
  rw [hseen] at hpre
  obtain ⟨t, ht⟩ := hpre
  rw [← ht]; simp

end Lemma.Link.Meas
