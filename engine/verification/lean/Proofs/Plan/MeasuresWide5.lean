module
public import Proofs.Plan.MeasuresWide4

/-! Package PM-B: one step of the merge loop of `wide_dim_axpy` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

/-- The end of a step of the loop: the sum of the entries of the measure, pushed when not zero. -/
def axpy_tail (d : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (e : Slice (Usize × plan.measures.Wide)) (out : alloc.vec.Vec (Usize × plan.measures.Wide))
    (i j : Usize) (from_d from_e : Bool) (measure : Usize) :
    Result (ControlFlow ((alloc.vec.Vec (Usize × plan.measures.Wide)) × Usize × Usize)
      (alloc.vec.Vec (Usize × plan.measures.Wide))) := do
  let n ← math.naturals.zero
  let (i4, sum) ← axpy_stage1 d i from_d n
  let (j1, sum1) ← axpy_stage2 e k j from_e sum
  let b ← plan.measures.wide_is_zero sum1
  if b
  then ok (cont (out, i4, j1))
  else
    let out1 ← alloc.vec.Vec.push out (measure, sum1)
    ok (cont (out1, i4, j1))

theorem axpy_tail_spec (hp : Lemma.Ir.Platform64) (d e : Slice (Usize × plan.measures.Wide))
    (k : plan.measures.Wide) (out : alloc.vec.Vec (Usize × plan.measures.Wide)) (i j : Usize)
    (fd fe : Bool) (mk : Usize) (Bd Be K : Nat) (hk : Natural.Wf k.magnitude)
    (hK : (wint k).natAbs ≤ K) (hsd : Small Bd) (hsk : Small K) (hse : Small Be)
    (hs : Small (Bd + K * Be)) (hfd : fd = true → i.val < d.val.length)
    (hfe : fe = true → j.val < e.val.length)
    (hd : ∀ p ∈ d.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Bd)
    (he : ∀ p ∈ e.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Be)
    (hout : out.val.length < Usize.max) :
    axpy_tail d k e out i j fd fe mk ⦃ r => ∃ (out' : alloc.vec.Vec (Usize × plan.measures.Wide))
      (s : plan.measures.Wide) (i' j' : Usize), r = cont (out', i', j') ∧
      i'.val = i.val + (if fd then 1 else 0) ∧ j'.val = j.val + (if fe then 1 else 0) ∧
      Natural.Wf s.magnitude ∧
      wint s = (if fd then wd d.val i.val else 0) + wint k * (if fe then wd e.val j.val else 0) ∧
      (wint s).natAbs ≤ Bd + K * Be ∧
      ((wint s = 0 ∧ out'.val = out.val) ∨ (wint s ≠ 0 ∧ out'.val = out.val ++ [(mk, s)])) ⦄ := by
  unfold axpy_tail
  step as ⟨n, hn, hnv⟩
  step with axpy_stage1_spec hp d i fd n hn hnv Bd hsd hfd hd as ⟨i4, sum, h1, h2, h3, h4⟩
  step with axpy_stage2_spec hp e k j fe sum hk K Be Bd hK hsk hse hs h2 h4 hfe he
    as ⟨j1, sum1, g1, g2, g3, g4⟩
  step with wide_is_zero_proof sum1 g2 as ⟨b, hb⟩
  have hw : wint sum1 = (if fd then wd d.val i.val else 0) + wint k * (if fe then wd e.val j.val else 0) := by
    rw [g3, h3]
    by_cases hfe' : fe = true <;> simp [hfe']
  by_cases hbz : b = true
  · simp only [hbz, ite_true, spec_ok]
    exact ⟨out, sum1, i4, j1, rfl, h1, g1, g2, hw, g4, Or.inl ⟨hb.mp hbz, rfl⟩⟩
  · have hbf : b = false := by simpa using hbz
    subst hbf
    simp only [Bool.false_eq_true, ite_false]
    have hnz : wint sum1 ≠ 0 := fun h => hbz (hb.mpr h)
    step as ⟨out1, hout1⟩
    exact ⟨out1, sum1, i4, j1, rfl, h1, g1, g2, hw, g4, Or.inr ⟨hnz, hout1⟩⟩

/-- Whether the entry of `d` at the position has the first measure. -/
def axpy_pick_d (d e : Slice (Usize × plan.measures.Wide)) (i j : Usize) : Result Bool :=
  let i2 := Slice.len e
  if j >= i2
  then ok true
  else
    let i3 := Slice.len d
    if i < i3
    then
      do
      let (i4, _) ← Slice.index_usize d i
      let (i5, _) ← Slice.index_usize e j
      ok (i4 <= i5)
    else ok false

/-- Whether the entry of `e` at the position has the first measure. -/
def axpy_pick_e (d e : Slice (Usize × plan.measures.Wide)) (i j : Usize) : Result Bool :=
  let i3 := Slice.len d
  if i >= i3
  then ok true
  else
    let i4 := Slice.len e
    if j < i4
    then
      do
      let (i5, _) ← Slice.index_usize e j
      let (i6, _) ← Slice.index_usize d i
      ok (i5 <= i6)
    else ok false

/-- The first measure. -/
def axpy_pick_m (d e : Slice (Usize × plan.measures.Wide)) (i j : Usize) (from_d : Bool) :
    Result Usize :=
  if from_d
  then do
       let (measure1, _) ← Slice.index_usize d i
       ok measure1
  else do
       let (measure1, _) ← Slice.index_usize e j
       ok measure1

theorem axpy_pick_d_spec (d e : Slice (Usize × plan.measures.Wide)) (i j : Usize) :
    axpy_pick_d d e i j ⦃ fd => fd = true ↔ kk d.val i.val ≤ kk e.val j.val ⦄ := by
  unfold axpy_pick_d
  by_cases hj : j.val < e.val.length
  · have hj' : ¬ j ≥ Slice.len e := by scalar_tac
    simp only [hj', ite_false]
    by_cases hi : i.val < d.val.length
    · have hi' : i < Slice.len d := by scalar_tac
      simp only [hi', ite_true]
      step as ⟨p, w, hpe⟩
      step as ⟨q, v, hqe⟩
      have e1 : d.val[i.val] = (p, w) := hpe.symm
      have e2 : e.val[j.val] = (q, v) := hqe.symm
      rw [kk_of_entry hi e1, kk_of_entry hj e2]
      simp only [decide_eq_true_eq]
      scalar_tac
    · have hi' : ¬ i < Slice.len d := by scalar_tac
      simp only [hi', ite_false, spec_ok, Bool.false_eq_true, false_iff, not_le]
      rw [kk_of_le (l := d.val) (i := i.val) (by omega), kk_of_lt hj]
      exact WithTop.coe_lt_top _
  · have hj' : j ≥ Slice.len e := by scalar_tac
    simp only [hj', ite_true, spec_ok, true_iff]
    rw [kk_of_le (l := e.val) (i := j.val) (by omega)]
    exact le_top

theorem axpy_pick_e_spec (d e : Slice (Usize × plan.measures.Wide)) (i j : Usize) :
    axpy_pick_e d e i j ⦃ fe => fe = true ↔ kk e.val j.val ≤ kk d.val i.val ⦄ := by
  unfold axpy_pick_e
  by_cases hi : i.val < d.val.length
  · have hi' : ¬ i ≥ Slice.len d := by scalar_tac
    simp only [hi', ite_false]
    by_cases hj : j.val < e.val.length
    · have hj' : j < Slice.len e := by scalar_tac
      simp only [hj', ite_true]
      step as ⟨q, v, hqe⟩
      step as ⟨p, w, hpe⟩
      have e1 : d.val[i.val] = (p, w) := hpe.symm
      have e2 : e.val[j.val] = (q, v) := hqe.symm
      rw [kk_of_entry hi e1, kk_of_entry hj e2]
      simp only [decide_eq_true_eq]
      scalar_tac
    · have hj' : ¬ j < Slice.len e := by scalar_tac
      simp only [hj', ite_false, spec_ok, Bool.false_eq_true, false_iff, not_le]
      rw [kk_of_le (l := e.val) (i := j.val) (by omega), kk_of_lt hi]
      exact WithTop.coe_lt_top _
  · have hi' : i ≥ Slice.len d := by scalar_tac
    simp only [hi', ite_true, spec_ok, true_iff]
    rw [kk_of_le (l := d.val) (i := i.val) (by omega)]
    exact le_top

theorem axpy_pick_m_spec (d e : Slice (Usize × plan.measures.Wide)) (i j : Usize) (fd : Bool)
    (hne : i.val < d.val.length ∨ j.val < e.val.length)
    (hfd : fd = true ↔ kk d.val i.val ≤ kk e.val j.val) :
    axpy_pick_m d e i j fd ⦃ m => ((m.val : Nat) : WithTop Nat) = min (kk d.val i.val) (kk e.val j.val) ∧
      (fd = true → i.val < d.val.length) ∧ (fd = false → j.val < e.val.length) ⦄ := by
  unfold axpy_pick_m
  by_cases hf : fd = true
  · have hle := hfd.mp hf
    have hi : i.val < d.val.length := by
      by_contra hn
      rw [kk_of_le (l := d.val) (i := i.val) (by omega)] at hle
      have hj : j.val < e.val.length := by omega
      rw [kk_of_lt hj] at hle
      exact absurd hle (by simp)
    simp only [hf, ite_true]
    have hi' : i < Slice.len d := by scalar_tac
    step as ⟨p, w, hpe⟩
    have e1 : d.val[i.val] = (p, w) := hpe.symm
    refine ⟨?_, by simp [hi], by simp⟩
    rw [min_eq_left hle, kk_of_entry hi e1]
  · have hf' : fd = false := by simpa using hf
    have hlt : kk e.val j.val < kk d.val i.val := by
      by_contra hn
      exact hf (hfd.mpr (not_lt.mp hn))
    have hj : j.val < e.val.length := by
      by_contra hn
      rw [kk_of_le (l := e.val) (i := j.val) (by omega)] at hlt
      exact absurd hlt (by simp)
    simp only [hf', Bool.false_eq_true, ite_false]
    have hj' : j < Slice.len e := by scalar_tac
    step as ⟨p, w, hpe⟩
    have e1 : e.val[j.val] = (p, w) := hpe.symm
    refine ⟨?_, by simp, by simp [hj]⟩
    rw [min_eq_right hlt.le, kk_of_entry hj e1]

end Lemma.Link.Meas
