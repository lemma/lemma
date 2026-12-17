module
public import Proofs.Machine.BytesNaturalDivision
public import Proofs.Machine.BytesRawGather
public import Proofs.Machine.BytesCompare
public import Proofs.Steps.GrowWalk

/-! Temporary limbs before rational reduction. Euclid rotates the divisor and
remainder. Both fit the initial bound, even when the answer is one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

def LimbCopy (a : Natural) :=
  Natural.Insts.CoreCloneClone.clone a = ok a ∧ LimbBytes.Space a.limbs

theorem limbCopy {k a} (ha : LimbsWithin k a) (cap : k ≤ 65000) : LimbCopy a :=
  ⟨natural_clone_eq _,graphRoomOf (ha.length.trans (cap.trans (by decide))) (by decide)⟩

theorem sizedProduct {a b c k l} (ha : LimbsWithin k a) (hb : LimbsWithin l b)
    (cap : k+l ≤ 65536) (call : multiply a b = ok c) :
    LimbBytes.ProductSpace a b c ∧ LimbsWithin (k+l) c ∧
      Natural.value c = Natural.value a * Natural.value b := by
  have bound := (Nat.add_le_add ha.length hb.length).trans cap
  have sized := spec_at (multiply_sized ha hb (cap.trans (by decide))) call
  exact ⟨LimbBytes.productSpace (bound.trans (by decide)) (bound.trans (by scalar_tac)) call,
    sized⟩

theorem sizedAdd {a b c k} (ha : LimbsWithin k a) (hb : LimbsWithin k b)
    (cap : k+1 ≤ 65536) (call : add a b = ok c) :
    LimbBytes.AddSpace a b c ∧ LimbsWithin (k+1) c := by
  have la := ha.length
  have lb := hb.length
  have := usize_large
  have : 65536 ≤ graphLimit := by decide
  exact ⟨LimbBytes.addSpace (by omega) (by omega) (by omega) (by omega) call,
    (spec_at (add_sized ha hb (cap.trans (by decide))) call).1⟩

theorem sizedDivision {a b d k} (ha : LimbsWithin k a) (hb : Natural.Wf b)
    (pos : 0 < Natural.value b) (cap : k ≤ 65000) (call : divide a b = ok d) :
    LimbBytes.DivisionSpace a b d ∧ LimbsWithin k d.quotient ∧ LimbsWithin k d.remainder ∧
      Natural.value d.remainder < Natural.value b := by
  have := usize_large
  have bound := ha.length
  have : 65002 ≤ graphLimit := by decide
  obtain ⟨q,r,-,eq⟩ := spec_at (divide_sized ha hb pos (cap.trans (by decide))) call
  exact ⟨LimbBytes.divisionSpace ha.wf hb pos (by omega) (by omega) call,q,r,
    by rw [eq]; exact Nat.mod_lt _ pos⟩

abbrev gcdBody (z : Natural × Natural) := gcd_loop.body z.1 z.2

def GcdVisit (k : Nat) (z : Natural × Natural) (r : ControlFlow (Natural × Natural) Natural) :=
  LimbsWithin k z.1 ∧ LimbsWithin k z.2 ∧
  match r with
  | .done g => is_zero z.2 = ok true ∧ g = z.1
  | .cont t => is_zero z.2 = ok false ∧ ∃ d, LimbBytes.DivisionSpace z.1 z.2 d ∧
      t = (z.2,d.remainder) ∧ Natural.value d.remainder < Natural.value z.2

def GcdPath (k : Nat) (a b g : Natural) :=
  gcd a b = ok g ∧ LimbCopy a ∧ LimbCopy b ∧ History gcdBody (GcdVisit k) (a,b) g

theorem gcdPath {k a b g} (ha : LimbsWithin k a) (hb : LimbsWithin k b)
    (cap : k ≤ 65000) (call : gcd a b = ok g) : GcdPath k a b g := by
  refine ⟨call,limbCopy ha cap,limbCopy hb cap,?_⟩
  unfold math.naturals.gcd at call
  simp only [natural_clone_eq,bind_ok] at call
  refine (historyOfCall (fun z : Natural × Natural => LimbsWithin k z.1 ∧ LimbsWithin k z.2)
    (LimbsWithin k) (work := GcdVisit k) call ⟨ha,hb⟩ ?_).1
  rintro ⟨x,y⟩ ⟨hx,hy⟩ r body
  dsimp only [gcdBody,gcd_loop.body] at body
  obtain ⟨test,check,body⟩ := (bind_eq_ok ..).mp body
  cases test with
  | true =>
    cases Result.ok_injective body
    exact ⟨⟨hx,hy,check,rfl⟩,hx⟩
  | false =>
    obtain ⟨d,div,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have pos := Nat.pos_of_ne_zero (mt (spec_at (is_zero_spec hy.wf) check).mpr Bool.false_ne_true)
    obtain ⟨path,-,rest,lt⟩ := sizedDivision hx hy.wf pos cap div
    exact ⟨⟨hx,hy,check,d,path,rfl,lt⟩,hy,rest⟩

def Reduction (k : Nat) (s : Bool) (a b : Natural) (q : math.rationals.Rational) :=
  math.rationals.ratio s a b = ok q ∧ ∃ g test, GcdPath k a b g ∧ is_one g = ok test ∧
    if test then math.rationals.lowest s a b = ok q else
      ∃ x y, LimbBytes.DivisionSpace a g x ∧ LimbBytes.DivisionSpace b g y ∧
        math.rationals.lowest s x.quotient y.quotient = ok q

theorem reduction {k s a b q} (ha : LimbsWithin k a) (hb : LimbsWithin k b)
    (pos : 0 < Natural.value b) (cap : k ≤ 65000)
    (call : math.rationals.ratio s a b = ok q) : Reduction k s a b q := by
  refine ⟨call,?_⟩
  unfold math.rationals.ratio at call
  obtain ⟨g,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨test,check,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨g,test,gcdPath ha hb cap run,check,?_⟩
  split_ifs at call ⊢
  · exact call
  have := usize_large
  have la := ha.length
  have lb := hb.length
  obtain ⟨good,eq⟩ := spec_at (gcd_spec ha.wf hb.wf (by omega) (by omega)) run
  have gp : 0 < Natural.value g := by rw [eq]; exact Nat.gcd_pos_of_pos_right _ pos
  obtain ⟨x,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,right,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨x,y,(sizedDivision ha good gp cap left).1,(sizedDivision hb good gp cap right).1,call⟩

end Lemma.Machine.GlobalBytes
