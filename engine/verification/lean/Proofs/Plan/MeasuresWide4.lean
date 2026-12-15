module
public import Proofs.Plan.MeasuresWide3

/-! Package PM-B: the arithmetic of one step of `wide_dim_axpy` (`engine/src/core/plan/measures.rs`): the
sum of the entries of one measure. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

/-- The exponent at a position, zero past the end. -/
def wd (l : List (Usize × plan.measures.Wide)) (i : Nat) : Int :=
  match l[i]? with
  | some p => wint p.2
  | none => 0

theorem wd_of_lt {l : List (Usize × plan.measures.Wide)} {i : Nat} (h : i < l.length) :
    wd l i = wint l[i].2 := by
  simp [wd, h]

theorem small_le {B x : Nat} (h : Small B) (hx : x ≤ B) : Small x := lt_of_le_of_lt hx h

/-- The first half of the sum of one measure: the exponent of `d` when it has the measure. -/
def axpy_stage1 (d : Slice (Usize × plan.measures.Wide)) (i : Usize) (from_d : Bool)
    (n : math.naturals.Natural) : Result (Usize × plan.measures.Wide) :=
  if from_d then
    do
    let (_, w) ← Slice.index_usize d i
    let sum1 ← plan.measures.wide_add { negative := false, magnitude := n } w
    let i5 ← i + 1#usize
    ok (i5, sum1)
  else ok (i, ({ negative := false, magnitude := n } : plan.measures.Wide))

/-- The second half: `k` times the exponent of `e` when it has the measure, added. -/
def axpy_stage2 (e : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide) (j : Usize)
    (from_e : Bool) (sum : plan.measures.Wide) : Result (Usize × plan.measures.Wide) :=
  if from_e then
    do
    let (_, w) ← Slice.index_usize e j
    let w1 ← plan.measures.wide_mul k w
    let sum2 ← plan.measures.wide_add sum w1
    let j2 ← j + 1#usize
    ok (j2, sum2)
  else ok (j, sum)

theorem axpy_stage1_spec (hp : Lemma.Ir.Platform64) (d : Slice (Usize × plan.measures.Wide))
    (i : Usize) (fd : Bool) (n : math.naturals.Natural) (hn : Natural.Wf n)
    (hnv : Natural.value n = 0) (Bd : Nat) (hsd : Small Bd)
    (hfd : fd = true → i.val < d.val.length)
    (hd : ∀ p ∈ d.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Bd) :
    axpy_stage1 d i fd n ⦃ r => r.1.val = i.val + (if fd then 1 else 0) ∧
      Natural.Wf r.2.magnitude ∧ wint r.2 = (if fd then wd d.val i.val else 0) ∧
      (wint r.2).natAbs ≤ Bd ⦄ := by
  unfold axpy_stage1
  have hz : wint { negative := false, magnitude := n } = 0 := by simp [wint, hnv]
  by_cases hf : fd = true
  · simp only [hf, ite_true]
    have hi := hfd hf
    step as ⟨q, w, hqe⟩
    have e1 : d.val[i.val] = (q, w) := hqe.symm
    have hmem : (q, w) ∈ d.val := by rw [← e1]; exact List.getElem_mem _
    obtain ⟨hw, hwb⟩ := hd _ hmem
    have hsw : Small (Natural.value w.magnitude) := by
      rw [← wint_natAbs]; exact small_le hsd hwb
    step with wide_add_spec hp { negative := false, magnitude := n } w hn hw
      (by simp only; rw [hnv]; exact small_le hsd (Nat.zero_le _)) hsw as ⟨s, hs1, hs2, hs3⟩
    step as ⟨i5, hi5⟩
    have hwd : wd d.val i.val = wint w := by
      rw [wd_of_lt hi]
      have := congrArg (fun x => wint x.2) e1
      simpa using this
    refine ⟨by simpa using hi5, hs1, ?_, ?_⟩
    · simp only [hs2, hz, hwd]; omega
    · have hs3' : (wint s).natAbs ≤ (wint w).natAbs := by
        have := hs3
        rw [hz] at this
        simpa using this
      have hwb2 : (wint w).natAbs ≤ Bd := hwb
      omega
  · have hf' : fd = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, ite_false, spec_ok]
    refine ⟨by simp, hn, by simp [hz], by simp [hz]⟩

theorem axpy_stage2_spec (hp : Lemma.Ir.Platform64) (e : Slice (Usize × plan.measures.Wide))
    (k : plan.measures.Wide) (j : Usize) (fe : Bool) (sum : plan.measures.Wide)
    (hk : Natural.Wf k.magnitude) (K Be Bd : Nat) (hK : (wint k).natAbs ≤ K) (hsk : Small K)
    (hse : Small Be) (hs : Small (Bd + K * Be))
    (hsum : Natural.Wf sum.magnitude) (hsb : (wint sum).natAbs ≤ Bd)
    (hfe : fe = true → j.val < e.val.length)
    (he : ∀ p ∈ e.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Be) :
    axpy_stage2 e k j fe sum ⦃ r => r.1.val = j.val + (if fe then 1 else 0) ∧
      Natural.Wf r.2.magnitude ∧
      wint r.2 = wint sum + (if fe then wint k * wd e.val j.val else 0) ∧
      (wint r.2).natAbs ≤ Bd + K * Be ⦄ := by
  unfold axpy_stage2
  by_cases hf : fe = true
  · simp only [hf, ite_true]
    have hj := hfe hf
    step as ⟨q, w, hqe⟩
    have e1 : e.val[j.val] = (q, w) := hqe.symm
    have hmem : (q, w) ∈ e.val := by rw [← e1]; exact List.getElem_mem _
    obtain ⟨hw, hwb⟩ := he _ hmem
    have hsw : Small (Natural.value w.magnitude) := by
      rw [← wint_natAbs]; exact small_le hse hwb
    have hsk' : Small (Natural.value k.magnitude) := by
      rw [← wint_natAbs]; exact small_le hsk hK
    step with wide_mul_spec hp k w hk hw hsk' hsw as ⟨w1, hw1, hw2, hw3⟩
    have hb1 : (wint w1).natAbs ≤ K * Be := by
      rw [hw3]; exact Nat.mul_le_mul hK hwb
    have hs1 : Small (Natural.value sum.magnitude) := by
      rw [← wint_natAbs]; exact small_le hs (by omega)
    have hs2 : Small (Natural.value w1.magnitude) := by
      rw [← wint_natAbs]; exact small_le hs (by omega)
    step with wide_add_spec hp sum w1 hsum hw1 hs1 hs2 as ⟨s, hs3, hs4, hs5⟩
    step as ⟨j2, hj2⟩
    have hwd : wd e.val j.val = wint w := by
      rw [wd_of_lt hj]
      have := congrArg (fun x => wint x.2) e1
      simpa using this
    refine ⟨by simpa using hj2, hs3, ?_, by omega⟩
    simp only [hs4, hw2, hwd]
  · have hf' : fe = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, ite_false, spec_ok]
    refine ⟨by simp, hsum, by simp, by omega⟩

end Lemma.Link.Meas
