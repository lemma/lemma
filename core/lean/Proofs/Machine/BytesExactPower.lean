module
public import Proofs.Machine.BytesExactRound

/-! Exponentiation checks the square before the optional product. A failed
limit check still has a product history. Both powers run before power_of. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (Rational Parts Exact Small within cross denominators)

open Lemma.math.rationals (power_small power_parts power_u128)

def PowerBound (x : Option Natural) := ∀ n, x = some n → LimbsWithin 1024 n

theorem powerBound {x o} (wf : Natural.Wf x) (call : limited x = ok o) : PowerBound o := by
  rintro n rfl
  obtain ⟨good,val,lt⟩ := spec_at (limited_spec wf) call
  exact ⟨good,(Natural.lt_limit good).mpr (val.symm ▸ lt)⟩

def SquarePath (a b : Natural) (set : Bool) (out : Option Natural) :=
  power_step a b set = ok out ∧ ∃ x o, LimbBytes.ProductSpace a a x ∧ limited x = ok o ∧
    match o with
    | none => out = none
    | some y => LimbsWithin 1024 y ∧
        if set then ∃ z, LimbBytes.ProductSpace y b z ∧ limited z = ok out
        else out = some y

theorem squarePath {a b set out} (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b)
    (call : power_step a b set = ok out) : SquarePath a b set out ∧ PowerBound out := by
  have run := call
  unfold power_step at run
  obtain ⟨x,sq,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨o,lim,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨path,hx,-⟩ := sizedProduct ha ha (by decide) sq
  have bound := powerBound hx.wf lim
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨⟨call,x,none,path,lim,rfl⟩,bound⟩
  | some y =>
    have hy := bound y rfl
    cases set with
    | false =>
      cases Result.ok_injective run
      exact ⟨⟨call,x,some y,path,lim,hy,rfl⟩,bound⟩
    | true =>
      obtain ⟨z,mul,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨prod,hz,-⟩ := sizedProduct hy hb (by decide) mul
      exact ⟨⟨call,x,some y,path,lim,hy,z,prod,run⟩,powerBound hz.wf run⟩

abbrev PowerCursor := Option Natural × Usize
abbrev powerBody (b e : Natural) (z : PowerCursor) := power_loop.body b e z.1 z.2

def PowerVisit (b e : Natural) (z : PowerCursor) (r : ControlFlow PowerCursor (Option Natural)) :=
  PowerBound z.1 ∧ match r with
  | .done o => o = z.1
  | .cont t => ∃ a set, z.1 = some a ∧ bit e t.2 = ok set ∧ SquarePath a b set t.1

def NaturalPower (b e : Natural) (out : Option Natural) :=
  power b e = ok out ∧ ∃ u i, ShortWord 1#u32 u ∧ bit_length e = ok i ∧
    History (powerBody b e) (PowerVisit b e) (some u,i) out ∧ PowerBound out

theorem naturalPower {b e out} (hb : LimbsWithin 1024 b) (call : power b e = ok out) :
    NaturalPower b e out := by
  refine ⟨call,?_⟩
  unfold power at call
  obtain ⟨u,init,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨i,len,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨word,hu⟩ := shortWord (x := 1#u32) init
  refine ⟨u,i,word,len,historyOfCall (fun z : PowerCursor => PowerBound z.1) PowerBound call ?_ ?_⟩
  · intro n eq
    cases eq
    exact hu.mono (by decide)
  rintro ⟨o,j⟩ bound r body
  dsimp only [powerBody,power_loop.body] at body
  obtain ⟨test,check,body⟩ := (bind_eq_ok ..).mp body
  split at body
  · rename_i yes
    obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
    cases o with
    | none => simp [goes_on,yes] at check
    | some a =>
      obtain ⟨set,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨next,run,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      obtain ⟨path,small⟩ := squarePath (bound a rfl) hb run
      exact ⟨⟨bound,a,set,rfl,get,path⟩,small⟩
  cases Result.ok_injective body
  exact ⟨⟨bound,rfl⟩,bound⟩

def PowerFallback (a b : Rational) (e : Exact) :=
  ∃ x y n d, PartsRead a x ∧ PartsRead b y ∧ power_parts x y = ok e ∧
    NaturalPower x.numerator y.numerator n ∧ NaturalPower x.denominator y.numerator d

theorem powerFallback {a b e} (ha : Operand a) (hb : Operand b)
    (call : (do
      let x ← math.rationals.parts a
      let y ← math.rationals.parts b
      power_parts x y) = ok e) : PowerFallback a b e := by
  obtain ⟨x,l,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,r,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨left,hx⟩ := partsRead ha l
  have run := call
  unfold power_parts at run
  obtain ⟨n,num,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨d,den,-⟩ := (bind_eq_ok ..).mp run
  exact ⟨x,y,n,d,left,(partsRead hb r).1,call,naturalPower hx.numerator num,naturalPower hx.denominator den⟩

def SmallPower (x y : Small) (o : Option Rational) :=
  power_small x y = ok o ∧ ∀ q, o = some q → ∃ k i n j d s a b,
    math.rationals.magnitude_of y.numerator = ok k ∧ math.rationals.magnitude_of x.numerator = ok i ∧
    power_u128 i k = ok (some n) ∧ lift (IScalar.hcast .U128 x.denominator) = ok j ∧
    power_u128 j k = ok (some d) ∧
    math.wide.from_u128 (if y.numerator < 0#i128 then d else n) = ok a ∧
    math.wide.from_u128 (if y.numerator < 0#i128 then n else d) = ok b ∧ WideLowest s a b q

theorem smallPower {x y o} (call : power_small x y = ok o) : SmallPower x y o := by
  refine ⟨call,?_⟩
  rintro q rfl
  unfold power_small at call
  obtain ⟨k,exp,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨i,num,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,above,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | n := o
  · cases Result.ok_injective call
  obtain ⟨j,den,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,below,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | d := o
  · cases Result.ok_injective call
  obtain ⟨s,-,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨k,i,n,j,d,s,?_⟩
  split_ifs at call ⊢ <;>
    obtain ⟨a,left,call⟩ := (bind_eq_ok ..).mp call <;>
    obtain ⟨b,right,call⟩ := (bind_eq_ok ..).mp call <;>
    obtain ⟨r,finish,call⟩ := (bind_eq_ok ..).mp call <;>
    cases Result.ok_injective call <;>
    exact ⟨a,b,exp,num,above,den,below,left,right,wideLowest finish⟩

def IntegerPower (a b : Rational) (e : Exact) :=
  math.rationals.power a b = ok e ∧
  match a,b with
  | .Small x,.Small y => ∃ o, SmallPower x y o ∧
      match o with
      | none => PowerFallback a b e
      | some r => math.rationals.within r = ok e
  | _,_ => PowerFallback a b e

theorem integerPower {a b e} (ha : Operand a) (hb : Operand b)
    (call : math.rationals.power a b = ok e) : IntegerPower a b e := by
  refine ⟨call,?_⟩
  cases a <;> cases b
  · obtain ⟨o,run,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨o,smallPower run,?_⟩
    cases o with
    | none => exact powerFallback ha hb call
    | some => exact call
  all_goals exact powerFallback ha hb call

end Lemma.Machine.GlobalBytes
