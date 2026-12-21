module
public import Proofs.Plan.MeasuresWide3
public import Proofs.Plan.DimensionCall

/-! The arithmetic of one step of `wide_dim_axpy` (`engine/src/core/plan/measures.rs`): the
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

open SC.DiscoveryWriter

abbrev Term := Usize × plan.measures.Wide

def axpy_stage1 (d : Slice Term) (i : Usize) (from_d : Bool) (n : math.naturals.Natural) :
    ReadCall Term := fun inst s => do
  let base : plan.measures.Wide := ⟨false,n⟩
  if from_d then
    let (_, w) ← Slice.index_usize d i
    let (result,next) ← plan.measures.wide_add inst.MeasureBufferInst s base w
    match result with
    | .Ok sum =>
      let k ← i + 1#usize
      ok (.Ok (k,sum),next)
    | .Err reason => ok (.Err reason,next)
  else ok (.Ok (i,base),s)

def axpy_plus (sum product : plan.measures.Wide) (j : Usize) : ReadCall Term :=
  fun inst s => do
    let (result,next) ← plan.measures.wide_add inst.MeasureBufferInst s sum product
    match result with
    | .Ok value =>
      let k ← j + 1#usize
      ok (.Ok (k,value),next)
    | .Err reason => ok (.Err reason,next)

def axpy_stage2 (e : Slice Term) (k : plan.measures.Wide) (j : Usize)
    (from_e : Bool) (sum : plan.measures.Wide) : ReadCall Term := fun inst s => do
  if from_e then
    let (_, w) ← Slice.index_usize e j
    let (result,next) ← plan.measures.wide_mul inst.MeasureBufferInst s k w
    match result with
    | .Ok product => axpy_plus sum product j inst next
    | .Err reason => ok (.Err reason,next)
  else ok (.Ok (j,sum),s)

theorem axpy_stage1_spec (d : Slice (Usize × plan.measures.Wide))
    (i : Usize) (fd : Bool) (n : math.naturals.Natural) (hn : Natural.Wf n)
    (hnv : Natural.value n = 0) (Bd : Nat) (hsd : Small Bd)
    (hfd : fd = true → i.val < d.val.length)
    (hd : ∀ p ∈ d.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Bd) :
    ∃ pos value, LocalRead (axpy_stage1 d i fd n) (pos,value) ∧ pos.val = i.val + (if fd then 1 else 0) ∧
      Natural.Wf value.magnitude ∧ wint value = (if fd then wd d.val i.val else 0) ∧
      (wint value).natAbs ≤ Bd := by
  have hz : wint { negative := false, magnitude := n } = 0 := by simp [wint, hnv]
  by_cases hf : fd = true
  · have hi := hfd hf
    obtain ⟨⟨q,w⟩,read,hqe⟩ := spec_imp_exists (Slice.index_usize_spec d i hi)
    have e1 : d.val[i.val] = (q, w) := hqe.symm
    have hmem : (q, w) ∈ d.val := by rw [← e1]; exact List.getElem_mem _
    obtain ⟨hw, hwb⟩ := hd _ hmem
    have hsw : Small (Natural.value w.magnitude) := by
      rw [← wint_natAbs]; exact small_le hsd hwb
    obtain ⟨s,add,hs1,hs2,hs3⟩ := wide_add_spec { negative := false, magnitude := n } w hn hw
      (by simp only; rw [hnv]; exact small_le hsd (Nat.zero_le _)) hsw
    obtain ⟨i5,inc,hi5⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by clear * - hi; scalar_tac))
    have hwd : wd d.val i.val = wint w := by
      rw [wd_of_lt hi]
      have := congrArg (fun x => wint x.2) e1
      simpa using this
    refine ⟨i5,s,?_,by simpa [hf] using hi5,hs1,?_,?_⟩
    · apply add.thenCall (Checks.pure _)
      · intro M inst state next call
        simp [axpy_stage1,hf,read,call,inc,uncurry]
      · intro M inst state reason next call
        simp [axpy_stage1,hf,read,call,uncurry]
    · simp [hs2, hz, hwd,hf]
    · have hs3' : (wint s).natAbs ≤ (wint w).natAbs := by
        have := hs3
        rw [hz] at this
        simpa using this
      have hwb2 : (wint w).natAbs ≤ Bd := hwb
      omega
  · have hf' : fd = false := by simpa using hf
    refine ⟨i,⟨false,n⟩,Checks.constant _ ?_,by simp [hf'],hn,by simp [hz,hf'],by simp [hz]⟩
    intros
    simp [axpy_stage1,hf']

theorem axpy_stage2_spec (e : Slice (Usize × plan.measures.Wide))
    (k : plan.measures.Wide) (j : Usize) (fe : Bool) (sum : plan.measures.Wide)
    (hk : Natural.Wf k.magnitude) (K Be Bd : Nat) (hK : (wint k).natAbs ≤ K) (hsk : Small K)
    (hse : Small Be) (hs : Small (Bd + K * Be))
    (hsum : Natural.Wf sum.magnitude) (hsb : (wint sum).natAbs ≤ Bd)
    (hfe : fe = true → j.val < e.val.length)
    (he : ∀ p ∈ e.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Be) :
    ∃ pos value, LocalRead (axpy_stage2 e k j fe sum) (pos,value) ∧ pos.val = j.val + (if fe then 1 else 0) ∧
      Natural.Wf value.magnitude ∧
      wint value = wint sum + (if fe then wint k * wd e.val j.val else 0) ∧
      (wint value).natAbs ≤ Bd + K * Be := by
  by_cases hf : fe = true
  · have hj := hfe hf
    obtain ⟨⟨q,w⟩,read,hqe⟩ := spec_imp_exists (Slice.index_usize_spec e j hj)
    have e1 : e.val[j.val] = (q, w) := hqe.symm
    have hmem : (q, w) ∈ e.val := by rw [← e1]; exact List.getElem_mem _
    obtain ⟨hw, hwb⟩ := he _ hmem
    have hsw : Small (Natural.value w.magnitude) := by
      rw [← wint_natAbs]; exact small_le hse hwb
    have hsk' : Small (Natural.value k.magnitude) := by
      rw [← wint_natAbs]; exact small_le hsk hK
    obtain ⟨w1,mul,hw1,hw2,hw3⟩ := wide_mul_spec k w hk hw hsk' hsw
    have hb1 : (wint w1).natAbs ≤ K * Be := by
      rw [hw3]; exact Nat.mul_le_mul hK hwb
    have hs1 : Small (Natural.value sum.magnitude) := by
      rw [← wint_natAbs]; exact small_le hs (by omega)
    have hs2 : Small (Natural.value w1.magnitude) := by
      rw [← wint_natAbs]; exact small_le hs (by omega)
    obtain ⟨s,add,hs3,hs4,hs5⟩ := wide_add_spec sum w1 hsum hw1 hs1 hs2
    obtain ⟨j2,inc,hj2⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by clear * - hj; scalar_tac))
    have hwd : wd e.val j.val = wint w := by
      rw [wd_of_lt hj]
      have := congrArg (fun x => wint x.2) e1
      simpa using this
    refine ⟨j2,s,?_,by simpa [hf] using hj2,hs3,by simp [hs4,hw2,hwd,hf],by omega⟩
    have plus : LocalRead (axpy_plus sum w1 j) (j2,s) := by
      apply add.thenCall (Checks.pure _)
      · intro M inst state next call
        simp [axpy_plus,call,inc,uncurry]
      · intro M inst state reason next call
        simp [axpy_plus,call,uncurry]
    apply mul.thenCall plus
    · intro M inst state next call
      simp [axpy_stage2,hf,read,call,uncurry]
    · intro M inst state reason next call
      simp [axpy_stage2,hf,read,call,uncurry]
  · have hf' : fe = false := by simpa using hf
    refine ⟨j,sum,Checks.constant _ ?_,by simp [hf'],hsum,by simp [hf'],by omega⟩
    intros
    simp [axpy_stage2,hf']

end Lemma.Link.Meas
