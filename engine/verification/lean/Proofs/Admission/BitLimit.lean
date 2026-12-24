module
public import Proofs.Admission.Numbers
public import Proofs.ExecutionSuffix

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution

theorem top_limb_bound {xs : List U32} {i : Nat} (last : xs.length = i + 1)
    (small : limbAt xs i < 2 ^ 31) : Nat.size (nat xs) ≤ 32*i + 31 := by
  apply Nat.size_le.mpr
  have val := nat_take_succ xs i
  rw [← last,List.take_length] at val
  have rem := nat_lt (xs.take i)
  rw [List.length_take,min_eq_left (by omega)] at rem
  rw [val,pow_add,pow_mul,show 2^32 = base from rfl]
  calc
    _ < base ^ i * limbAt xs i + base ^ i := by omega
    _ = base ^ i * (limbAt xs i + 1) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_left _ small

theorem checked_limb_size {xs : Slice U32} (fits : plan.admission.fits xs = ok true) :
    Nat.size (nat xs.val) < numBitLimit := by
  have word := xs.len.hBounds
  have len : xs.len.val = xs.val.length := by simp
  have bound : xs.val.length ≤ Usize.max := by scalar_tac
  have bits : Nat.size (nat xs.val) ≤ 32 * xs.val.length := by
    apply Nat.size_le.mpr
    rw [pow_mul]
    exact nat_lt _
  unfold numBitLimit
  rw [wordLimit_usize]
  refine lt_min ?_ (by omega)
  simp only [plan.admission.fits,input_named,bind_ok,len,lift] at fits
  split at fits
  · rename_i named
    have := of_decide_eq_true named
    omega
  · split at fits
    next eq =>
      have cast : (UScalar.cast .U64 xs.len).val = xs.len.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        rcases Usize.bounds_eq with h | h <;> rw [h] at bound <;>
          simp [U32.max_eq,U64.max_eq] at bound <;> simpa using show xs.val.length < 2^64 by omega
      rw [eq,len] at cast
      have count : xs.val.length = 4294967296 := by simpa using cast.symm
      obtain ⟨i,sub,hi⟩ := usize_sub_ok (x := xs.len) (y := 1#usize) (by scalar_tac)
      have last : xs.val.length = i.val + 1 := by scalar_tac
      have lt : i.val < xs.val.length := by omega
      have get : Slice.index_usize xs i = ok xs.val[i.val] :=
        slice_index_ok (List.getElem?_eq_getElem lt)
      simp [sub,get,ok.injEq] at fits
      have top : limbAt xs.val i.val < 2^31 := by rw [limbAt_of_lt lt]; exact fits
      have := top_limb_bound last top
      unfold nameLimit
      omega
    next => cases ok_injective fits

theorem numeric_size {r : math.rationals.Rational} (wf : Rational.Wf r)
    (check : plan.admission.number r = ok true) : NumSized (Rational.toQ r) := by
  have limits : Nat.size (Rational.numeratorOf r) < numBitLimit ∧
      Nat.size (Rational.denominatorOf r) < numBitLimit := by
    cases r with
    | Small x =>
      obtain ⟨num,den⟩ := wf.small_iff.mp ⟨x,rfl⟩
      have room : 127 < numBitLimit := by
        have h : 4294967295 ≤ Usize.max := by scalar_tac
        unfold numBitLimit nameLimit
        rw [wordLimit_usize]
        omega
      exact ⟨lt_of_le_of_lt (Nat.size_le.mpr num) room,lt_of_le_of_lt (Nat.size_le.mpr den) room⟩
    | Large x =>
      obtain ⟨_,_,_,_,_,num,den⟩ := valid_large check
      have nn := checked_limb_size num
      have dd := checked_limb_size den
      rw [deref_val] at nn dd
      exact ⟨nn,dd⟩
  unfold NumSized Rational.toQ
  rw [wf.num,wf.den]
  split <;> simpa using limits

end Lemma.Link.Admission
