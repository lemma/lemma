module
public import Proofs.Machine.BytesReduction

/-! Wide arithmetic only enters the limb allocator on conversion to a large
rational. Build the shift as four zeroes followed by the high one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (natural_of lowest_wide ratio_wide)

def UnitAt (count : Usize) (u : Natural) :=
  unit count = ok u ∧ ∃ z raw, zeros count = ok z ∧ z.val.length = count.val ∧
    LimbBytes.Space z ∧ math.vectors.pushed z 1#u32 = ok raw ∧
    WordPush z raw (count.val+1) ∧ LimbBytes.NormalSpace raw u

theorem unitAt {count : Usize} {u} (bound : count.val < 65536) (call : unit count = ok u) :
    UnitAt count u ∧ LimbsWithin (count.val+1) u := by
  have wf := (spec_at (unit_spec count bound) call).1
  have build := call
  unfold unit at build
  obtain ⟨z,init,build⟩ := (bind_eq_ok ..).mp build
  obtain ⟨raw,push,build⟩ := (bind_eq_ok ..).mp build
  have size : z.val.length = count.val := by simp [spec_at (zeros_spec _) init]
  have next := wordPush size bound push
  have cap : count.val + 1 ≤ graphLimit :=
    Nat.le_trans bound (by decide : 65536 ≤ graphLimit)
  have norm := LimbBytes.normalSpace (next.2.1.le.trans cap) build
  exact ⟨⟨call,z,raw,init,size,graphRoomOf (by omega) (by decide),push,next,norm⟩,
    wf,(LimbBytes.normalBound norm).trans next.2.1.le⟩

abbrev ShiftUnit := UnitAt 4#usize

theorem shiftUnit {u} (call : unit 4#usize = ok u) : ShiftUnit u ∧ LimbsWithin 5 u :=
  unitAt (by simp) call

def WideNatural (w : math.wide.Wide) (a : Natural) :=
  natural_of w = ok a ∧ ∃ lo hi u t, FourWords w.low lo ∧ FourWords w.high hi ∧
    ShiftUnit u ∧ LimbBytes.ProductSpace hi u t ∧ LimbBytes.AddSpace lo t a

theorem wideNatural {w a} (call : natural_of w = ok a) : WideNatural w a := by
  refine ⟨call,?_⟩
  unfold natural_of at call
  obtain ⟨lo,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨hi,right,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,shift,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨t,mul,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨low,hl⟩ := fourWords left
  obtain ⟨high,hh⟩ := fourWords right
  obtain ⟨power,hu⟩ := shiftUnit shift
  obtain ⟨product,ht,-⟩ := sizedProduct hh hu (by decide) mul
  exact ⟨lo,hi,u,t,low,high,power,product,(sizedAdd (hl.mono (by decide : 4 ≤ 4+5)) ht (by decide) call).1⟩

def WideLowest (s : Bool) (a b : math.wide.Wide) (q : math.rationals.Rational) :=
  lowest_wide s a b = ok q ∧
    ((math.wide.below_top a = ok true ∧ math.wide.below_top b = ok true ∧
      math.rationals.small_of s a.low b.low = ok q) ∨
    (∃ n d, WideNatural a n ∧ WideNatural b d ∧ q = .Large ⟨s,n,d⟩))

theorem wideLowest {s a b q} (call : lowest_wide s a b = ok q) : WideLowest s a b q := by
  refine ⟨call,?_⟩
  unfold lowest_wide at call
  obtain ⟨x,first,call⟩ := (bind_eq_ok ..).mp call
  split at call
  case' isTrue yes =>
    obtain ⟨y,second,call⟩ := (bind_eq_ok ..).mp call
    split at call
    case isTrue okBoth => exact .inl ⟨yes ▸ first,okBoth ▸ second,call⟩
  all_goals
    obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
    exact .inr ⟨n,d,wideNatural num,wideNatural den,(Result.ok_injective call).symm⟩

def WideReduction (s : Bool) (a b : math.wide.Wide) (q : math.rationals.Rational) :=
  ratio_wide s a b = ok q ∧ ∃ g test, math.wide.gcd a b = ok g ∧ math.wide.is_one g = ok test ∧
    if test then WideLowest s a b q else ∃ n d, math.wide.divide a g = ok n ∧
      math.wide.divide b g = ok d ∧ WideLowest s n.quotient d.quotient q

theorem wideReduction {s a b q} (call : ratio_wide s a b = ok q) : WideReduction s a b q := by
  refine ⟨call,?_⟩
  unfold ratio_wide at call
  obtain ⟨one,checkDen,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · rename_i h
    have den := (spec_at (wide_is_one_spec b) checkDen).mp h
    obtain ⟨g,run,hg⟩ := spec_imp_exists (wide_gcd_spec a b)
    obtain ⟨test,check,ht⟩ := spec_imp_exists (wide_is_one_spec g)
    have ht' : test = true := ht.mpr (by simp [hg, den])
    refine ⟨g,test,run,check,?_⟩
    rw [ite_eq_left ht']
    exact wideLowest call
  obtain ⟨g,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨test,check,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨g,test,run,check,?_⟩
  split_ifs at call ⊢
  · exact wideLowest call
  obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨n,d,num,den,wideLowest call⟩

end Lemma.Machine.GlobalBytes
