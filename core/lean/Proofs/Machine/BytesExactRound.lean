module
public import Proofs.Machine.BytesExactProducts
public import Proofs.Math.RationalsRound

/-! Nearest doubles the remainder. Rounding away from zero may append a
carry, and multiplying back by the step precedes the final reduction. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (Rational Parts Exact Small within cross denominators)

open Lemma.math.rationals (Rounding rounded round_parts round_to round_small)

def ShortWord (x : U32) (a : Natural) :=
  small x = ok a ∧ ∃ v, math.vectors.pushed (alloc.vec.Vec.new _) x = ok v ∧
    v.val.length = 1 ∧ LimbBytes.NormalSpace v a

theorem shortWord {x a} (call : small x = ok a) : ShortWord x a ∧ LimbsWithin 1 a := by
  obtain ⟨b,v,eq,push,len,norm⟩ := LimbBytes.smallSpace x
  cases Result.ok_injective (eq.symm.trans call)
  exact ⟨⟨call,v,push,len,norm⟩,(spec_at (small_spec x) call).1,(LimbBytes.normalBound norm).trans len.le⟩

def RoundedPath (m : Rounding) (s : Bool) (a b q : Natural) :=
  rounded m s a b = ok q ∧ ∃ z more, LimbBytes.DivisionSpace a b z ∧
    math.rationals.goes_away m s z.remainder b = ok more ∧
    (m = .Nearest → ∃ t, LimbBytes.ScaleSpace z.remainder.limbs.deref 2#u32 0#u32 t ∧
      ∃ o, math.naturals.compare t b = ok o) ∧
    if more then ∃ u, ShortWord 1#u32 u ∧ LimbBytes.AddSpace z.quotient u q
    else q = z.quotient

theorem roundedPath {m s a b q} (ha : LimbsWithin 2048 a) (hb : Natural.Wf b)
    (pos : 0 < Natural.value b) (call : rounded m s a b = ok q) :
    RoundedPath m s a b q ∧ LimbsWithin 2049 q := by
  refine ⟨⟨call,?_⟩,(spec_at (rounded_spec m s ha hb pos (by decide)) call).1⟩
  unfold rounded at call
  obtain ⟨z,div,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨more,test,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨path,hq,hr,-⟩ := sizedDivision ha hb pos (by decide) div
  refine ⟨z,more,path,test,?_,?_⟩
  · rintro rfl
    obtain ⟨t,dbl,test⟩ := (bind_eq_ok ..).mp test
    obtain ⟨o,cmp,-⟩ := (bind_eq_ok ..).mp test
    have le : z.remainder.limbs.deref.val.length ≤ 2048 := by simpa using hr.length
    exact ⟨t,LimbBytes.scaleSpace ((Nat.add_le_add_right le 1).trans (by decide))
      (lt_of_le_of_lt le (by scalar_tac)) dbl,o,cmp⟩
  unfold math.rationals.away at call
  split_ifs at call ⊢
  · obtain ⟨u,init,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨word,hu⟩ := shortWord (x := 1#u32) init
    exact ⟨u,word,(sizedAdd hq (hu.mono (by decide)) (by decide) call).1⟩
  exact (Result.ok_injective call).symm

def RoundPartsPath (m : Rounding) (x y : Parts) (e : Exact) :=
  round_parts m x y = ok e ∧ ∃ n d q a r, LimbBytes.ProductSpace x.numerator y.denominator n ∧
    LimbBytes.ProductSpace x.denominator y.numerator d ∧ RoundedPath m x.negative n d q ∧
    LimbBytes.ProductSpace q y.numerator a ∧ LimbCopy y.denominator ∧
    Reduction 3073 x.negative a y.denominator r ∧ within r = ok e

theorem roundPartsPath {m x y e} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (nz : 0 < Natural.value y.numerator) (call : round_parts m x y = ok e) :
    RoundPartsPath m x y e := by
  refine ⟨call,?_⟩
  unfold round_parts at call
  obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,round,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨a,mul,call⟩ := (bind_eq_ok ..).mp call
  rw [natural_clone_eq,bind_ok] at call
  obtain ⟨r,red,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨l,hn,-⟩ := sizedProduct hx.numerator hy.denominator (by decide) num
  obtain ⟨b,hd,vd⟩ := sizedProduct hx.denominator hy.numerator (by decide) den
  obtain ⟨rounded,hq⟩ := roundedPath hn hd.wf (by rw [vd]; exact Nat.mul_pos hx.wf.pos nz) round
  obtain ⟨p,ha,-⟩ := sizedProduct hq hy.numerator (by decide) mul
  exact ⟨n,d,q,a,r,l,b,rounded,p,limbCopy hy.denominator (by decide),
    reduction ha (hy.denominator.mono (by decide)) hy.wf.pos (by decide) red,call⟩

def RoundFallback (m : Rounding) (a b : Rational) (e : Exact) :=
  ∃ x y, PartsRead a x ∧ PartsRead b y ∧ RoundPartsPath m x y e

theorem roundFallback {m a b e} (ha : Operand a) (hb : Operand b) (nz : Rational.value b ≠ 0)
    (call : (do
      let x ← math.rationals.parts a
      let y ← math.rationals.parts b
      round_parts m x y) = ok e) : RoundFallback m a b e := by
  obtain ⟨x,l,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,r,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨left,hx⟩ := partsRead ha l
  obtain ⟨right,hy⟩ := partsRead hb r
  exact ⟨x,y,left,right,roundPartsPath hx hy (nonzeroParts hb nz right) call⟩

def SmallRound (m : Rounding) (x y : Small) (o : Option Rational) :=
  round_small m x y = ok o ∧
  ∀ r, o = some r → ∃ n d q t below g z i a b, cross x y = ok n ∧ cross y x = ok d ∧
    math.rationals.rounded_wide m (x.numerator < 0#i128) n d = ok q ∧
    lift (IScalar.hcast .U128 y.denominator) = ok t ∧ math.wide.from_u128 t = ok below ∧
    math.wide.gcd q below = ok g ∧ math.wide.divide q g = ok z ∧ z.quotient.high = 0#u128 ∧
    lift (IScalar.hcast .U128 y.numerator) = ok i ∧ math.wide.product z.quotient.low i = ok a ∧
    math.wide.divide below g = ok b ∧ WideReduction (x.numerator < 0#i128) a b.quotient r

theorem smallRound {m x y o} (call : round_small m x y = ok o) : SmallRound m x y o := by
  refine ⟨call,?_⟩
  rintro r rfl
  unfold round_small at call
  obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,quot,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨t,cast,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨below,init,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨g,gcd,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨z,div,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · rename_i fits
    obtain ⟨i,get,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨a,mul,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨b,reduce,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨w,red,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨n,d,q,t,below,g,z,i,a,b,num,den,quot,cast,init,gcd,div,fits,get,mul,reduce,wideReduction red⟩
  cases Result.ok_injective call

def RoundPath (m : Rounding) (a b : Rational) (e : Exact) :=
  round_to m a b = ok e ∧
  match a,b with
  | .Small x,.Small y => ∃ o, SmallRound m x y o ∧
      match o with
      | none => RoundFallback m a b e
      | some r => within r = ok e
  | _,_ => RoundFallback m a b e

theorem roundPath {m a b e} (ha : Operand a) (hb : Operand b) (nz : Rational.value b ≠ 0)
    (call : round_to m a b = ok e) : RoundPath m a b e := by
  refine ⟨call,?_⟩
  cases a <;> cases b
  · obtain ⟨o,run,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨o,smallRound run,?_⟩
    cases o with
    | none => exact roundFallback ha hb nz call
    | some => exact call
  all_goals exact roundFallback ha hb nz call

end Lemma.Machine.GlobalBytes
