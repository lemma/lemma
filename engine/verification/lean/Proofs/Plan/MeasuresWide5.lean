module
public import Proofs.Plan.MeasuresWide4

/-! One step of the merge loop of `wide_dim_axpy` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open SC.DiscoveryWriter Lemma.Ir

abbrev MergeState := Terms × Usize × Usize

/-- The arithmetic may cancel this measure. Only a surviving term
requires a write and, when there is no spare slot, a reservation. -/
def emitTerm (out : Terms) (mk : Usize) (i j : Usize) (sum : plan.measures.Wide) :
    ReadCall MergeState := fun inst s => do
  let zero ← plan.measures.wide_is_zero sum
  if zero then ok (.Ok (out,i,j),s)
  else
    let (row,next) ← inst.MeasureBufferInst.term s out (mk,sum)
    match row with
    | .Ok v => ok (.Ok (v,i,j),next)
    | .Err reason => ok (.Err reason,next)

def finishTerm (out : Terms) (mk : Usize) (e : Slice Term) (k : plan.measures.Wide)
    (i j : Usize) (fe : Bool) (value : plan.measures.Wide) : ReadCall MergeState :=
  fun inst s => do
    let (result,next) ← axpy_stage2 e k j fe value inst s
    match result with
    | .Ok (pos,sum) => emitTerm out mk i pos sum inst next
    | .Err reason => ok (.Err reason,next)

def axpy_tail (d : Slice Term) (k : plan.measures.Wide) (e : Slice Term)
    (out : Terms) (i j : Usize) (fd fe : Bool) (mk : Usize) : ReadCall MergeState :=
  fun inst s => do
    let n ← math.naturals.zero
    let (result,next) ← axpy_stage1 d i fd n inst s
    match result with
    | .Ok (pos,value) => finishTerm out mk e k pos j fe value inst next
    | .Err reason => ok (.Err reason,next)

theorem axpy_tail_spec (d e : Slice Term) (k : plan.measures.Wide) (out : Terms) (i j : Usize)
    (fd fe : Bool) (mk : Usize) (Bd Be K : Nat) (hk : Natural.Wf k.magnitude)
    (hK : (wint k).natAbs ≤ K) (hsd : Small Bd) (hsk : Small K) (hse : Small Be)
    (hs : Small (Bd + K * Be)) (hfd : fd = true → i.val < d.val.length)
    (hfe : fe = true → j.val < e.val.length)
    (hd : ∀ p ∈ d.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Bd)
    (he : ∀ p ∈ e.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Be)
    (n : Nat) (hout : out.val.length < Usize.max) (small : out.val.length < n) :
    ∃ (out' : Terms) (s : plan.measures.Wide) (i' j' : Usize),
      MergeCall n (axpy_tail d k e out i j fd fe mk) (out',i',j') ∧
      i'.val = i.val + (if fd then 1 else 0) ∧ j'.val = j.val + (if fe then 1 else 0) ∧
      Natural.Wf s.magnitude ∧
      wint s = (if fd then wd d.val i.val else 0) + wint k * (if fe then wd e.val j.val else 0) ∧
      (wint s).natAbs ≤ Bd + K * Be ∧
      ((wint s = 0 ∧ out'.val = out.val) ∨ (wint s ≠ 0 ∧ out'.val = out.val ++ [(mk, s)])) := by
  obtain ⟨z,zero,hn,hnv⟩ := spec_imp_exists zero_spec
  obtain ⟨i4,sum,first,h1,h2,h3,h4⟩ := axpy_stage1_spec d i fd z hn hnv Bd hsd hfd hd
  obtain ⟨j1,sum1,second,g1,g2,g3,g4⟩ :=
    axpy_stage2_spec e k j fe sum hk K Be Bd hK hsk hse hs h2 h4 hfe he
  obtain ⟨b,test,hb⟩ := spec_imp_exists (wide_is_zero_proof sum1 g2)
  have hw : wint sum1 = (if fd then wd d.val i.val else 0) + wint k * (if fe then wd e.val j.val else 0) := by
    rw [g3, h3]
    by_cases hfe' : fe = true <;> simp [hfe']
  obtain ⟨row,emit,result⟩ : ∃ row : Terms, MergeCall n (emitTerm out mk i4 j1 sum1) (row,i4,j1) ∧
      ((wint sum1 = 0 ∧ row.val = out.val) ∨ (wint sum1 ≠ 0 ∧ row.val = out.val ++ [(mk,sum1)])) := by
    cases b with
    | true =>
      refine ⟨out,merge_checked (Checks.constant _ ?_),.inl ⟨hb.mp rfl,rfl⟩⟩
      intros
      simp [emitTerm,test]
    | false =>
      obtain ⟨row,term,contents⟩ := term_checked out (mk,sum1) hout small
      refine ⟨row,term.thenCall (merge_checked (Checks.pure _)) ?_ ?_,
        .inr ⟨fun h => Bool.false_ne_true (hb.mpr h),contents⟩⟩
      · intro M inst state next call
        simp [emitTerm,test,call,uncurry]
      · intro M inst state reason next call
        simp [emitTerm,test,call,uncurry]
  have finish : MergeCall n (finishTerm out mk e k i4 j fe sum) (row,i4,j1) := by
    apply (merge_checked second).thenCall emit
    · intro M inst state next call
      simp [finishTerm,call,uncurry]
    · intro M inst state reason next call
      simp [finishTerm,call,uncurry]
  refine ⟨row,sum1,i4,j1,(merge_checked first).thenCall finish ?_ ?_,h1,g1,g2,hw,g4,result⟩
  · intro M inst state next call
    simp [axpy_tail,zero,call,uncurry]
  · intro M inst state reason next call
    simp [axpy_tail,zero,call,uncurry]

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
