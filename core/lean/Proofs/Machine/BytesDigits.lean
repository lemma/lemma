module
public import Proofs.Machine.BytesNatural
public import Proofs.Math.RationalsArith

/-! Fixed-width inputs still push every word before removing high zeroes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

def WordPush (v w : LimbBytes.Digits) (k : Nat) :=
  (∃ x, math.vectors.pushed v x = ok w) ∧ w.val.length = k ∧ LimbBytes.Space w

theorem wordPush {v w : LimbBytes.Digits} {x k} (size : v.val.length = k)
    (cap : k < 65536) (call : math.vectors.pushed v x = ok w) : WordPush v w (k+1) := by
  have := usize_large
  obtain ⟨r,push,val⟩ := spec_imp_exists (with_spec v x (by omega))
  cases Result.ok_injective (push.symm.trans call)
  have length : w.val.length = k+1 := by simp [val,size]
  exact ⟨⟨x,call⟩,length,graphRoomOf (length.le.trans (le_trans (by omega : k+1 ≤ 65536) (by decide))) (by decide)⟩

theorem twoWordPush {x a} (fromX : from_u64 x = ok a) :
    ∃ w raw, WordPush (alloc.vec.Vec.new _) w 1 ∧ WordPush w raw 2 ∧ normal raw = ok a := by
  have build := fromX
  unfold from_u64 at build
  obtain ⟨lo,-,build⟩ := (bind_eq_ok ..).mp build
  obtain ⟨w,push,build⟩ := (bind_eq_ok ..).mp build
  obtain ⟨top,-,build⟩ := (bind_eq_ok ..).mp build
  obtain ⟨hi,-,build⟩ := (bind_eq_ok ..).mp build
  obtain ⟨raw,second,norm⟩ := (bind_eq_ok ..).mp build
  have first := wordPush (k := 0) rfl (by decide) push
  have two := wordPush first.2.1 (by decide) second
  exact ⟨w,raw,first,two,norm⟩

def FourWords (x : U128) (a : Natural) :=
  from_u128 x = ok a ∧ ∃ v w t raw,
    WordPush (alloc.vec.Vec.new _) v 1 ∧ WordPush v w 2 ∧ WordPush w t 3 ∧
    WordPush t raw 4 ∧ LimbBytes.NormalSpace raw a

theorem fourWords {x a} (call : from_u128 x = ok a) : FourWords x a ∧ LimbsWithin 4 a := by
  refine ⟨⟨call,?_⟩,?_⟩
  · unfold from_u128 at call
    obtain ⟨i,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨v,p,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨hi,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨j,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨w,q,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨mid,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨l,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨t,r,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨top,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨m,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨raw,s,call⟩ := (bind_eq_ok ..).mp call
    have one := wordPush (k := 0) rfl (by decide) p
    have two := wordPush one.2.1 (by decide) q
    have three := wordPush two.2.1 (by decide) r
    have four := wordPush three.2.1 (by decide) s
    exact ⟨v,w,t,raw,one,two,three,four,LimbBytes.normalSpace (four.2.1.le.trans (by decide)) call⟩
  obtain ⟨b,eq,wf,val⟩ := spec_imp_exists (from_u128_spec x)
  cases Result.ok_injective (eq.symm.trans call)
  exact LimbsWithin.of_lt wf (by rw [val,show base ^ 4 = 2 ^ 128 by rw [base_eq]; norm_num]; exact u128_lt x)

def PartsBuffers (x : math.rationals.Rational) (p : math.rationals.Parts) :=
  match x with
  | .Small _ => ∃ a b, FourWords a p.numerator ∧ FourWords b p.denominator
  | .Large q => math.rationals.Parts.Insts.CoreCloneClone.clone q = ok p ∧ p = q ∧
      Natural.Insts.CoreCloneClone.clone q.numerator = ok p.numerator ∧
      Natural.Insts.CoreCloneClone.clone q.denominator = ok p.denominator

theorem partsBuffers {x p} (call : math.rationals.parts x = ok p) : PartsBuffers x p := by
  cases x with
  | Large q =>
    have eq := parts_clone_eq q
    cases Result.ok_injective (eq.symm.trans call)
    exact ⟨eq,rfl,natural_clone_eq _,natural_clone_eq _⟩
  | Small q =>
    obtain ⟨a,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨a,b,(fourWords num).1,(fourWords den).1⟩

end Lemma.Machine.GlobalBytes
