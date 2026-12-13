module
public import Proofs.Machine.BytesWithout
public import Proofs.Math.ApproximatePower

/-! Storage contracts at the arithmetic calls in the approximation proofs.
A monitor can observe the arguments and actual result of each such call.
An unsuccessful domain or precision decision is still a successful Result. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals
open Lemma.Proofs.Approximate (Monitor)

namespace Lemma.Machine.GlobalBytes

def DifferencePath (a b r : Natural) :=
  ∃ o, math.naturals.compare a b = ok o ∧ match o with
    | .Greater => LimbBytes.SubSpace a b r
    | .Less | .Equal => zero = ok r ∧ LimbBytes.Space r.limbs

theorem differencePath {a b r} (size : (a : Natural).limbs.val.length ≤ 65536)
    (call : difference a b = ok r) : DifferencePath a b r := by
  unfold difference at call
  obtain ⟨o,cmp,run⟩ := (bind_eq_ok ..).mp call
  refine ⟨o,cmp,?_⟩
  cases o with
  | Greater => exact LimbBytes.subSpace (size.trans (by decide)) run
  | Less | Equal => exact ⟨run,LimbBytes.zeroSpace run⟩

def ArithmeticWork {α : Type} : Approximate.Request α → α → Prop
  | .multiply a b, r => LimbBytes.ProductSpace a b r
  | .add a b, r => LimbBytes.AddSpace a b r
  | .divide a b, r => LimbBytes.DivisionSpace a b r
  | .double a, r => LimbBytes.ScaleSpace a.limbs.deref 2#u32 0#u32 r
  | .difference a b, r => DifferencePath a b r
  | .without a n, r => WithoutPath a n r
  | .unit n, r => UnitAt n r
  | .clone a, r => LimbCopy a ∧ r = a
  | .power b e, r => NaturalPower b e r
  | .zero, r => LimbBytes.Space r.limbs
  | .one, r => ShortWord 1#u32 r
  | .small x, r => ShortWord x r
  | .from_u64 x, r => ∃ w raw, WordPush (alloc.vec.Vec.new _) w 1 ∧ WordPush w raw 2 ∧
      from_u64 x = ok r ∧ LimbBytes.NormalSpace raw r
  | .ratio s n d, r => Reduction 65000 s n d r
  | .parts a, r => PartsRead a r
  | .ratPower a e, r => IntegerPower a e r
  | .whole s n, r => ∃ d, ShortWord 1#u32 d ∧ math.rationals.lowest s n d = ok r

theorem arithmeticWork {α} (e : Approximate.Request α) (size : e.Sized)
    {r} (call : e.run = ok r) : ArithmeticWork e r := by
  have large := usize_large
  have room : 65536 ≤ graphLimit := by decide
  cases e <;> dsimp only [Approximate.Request.Sized,Approximate.Request.run,ArithmeticWork] at *
  case multiply =>
    obtain ⟨k,l,ha,hb,cap⟩ := size
    exact (sizedProduct ha hb cap call).1
  case add => exact LimbBytes.addSpace (by omega) (by omega) (by omega) (by omega) call
  case divide => exact (sizedDivision size.1 size.2.1 size.2.2 le_rfl call).1
  case double =>
    exact LimbBytes.scaleSpace (by rw [deref_val]; omega) (by rw [deref_val]; omega) call
  case difference => exact differencePath size call
  case without => exact withoutPath size call
  case unit => exact (unitAt size call).1
  case clone =>
    rw [natural_clone_eq] at call
    exact ⟨limbCopy size le_rfl,(Result.ok_injective call).symm⟩
  case power => exact naturalPower size call
  case zero => exact LimbBytes.zeroSpace call
  case one => exact (shortWord (x := 1#u32) call).1
  case small => exact (shortWord call).1
  case from_u64 =>
    obtain ⟨w,raw,first,next,norm⟩ := twoWordPush call
    exact ⟨w,raw,first,next,call,LimbBytes.normalSpace (next.2.1.le.trans (by decide)) norm⟩
  case ratio => exact reduction size.1 size.2.1 size.2.2 le_rfl call
  case parts => exact (partsRead size call).1
  case ratPower => exact integerPower size.1 size.2 call
  case whole =>
    unfold math.rationals.whole at call
    obtain ⟨d,start,finish⟩ := (bind_eq_ok ..).mp call
    exact ⟨d,(shortWord (x := 1#u32) start).1,finish⟩

/-- A proof-only observation. Success requires a storage witness for the
actual operands and returned value. The Rust execution has no extra test. -/
noncomputable def checked {α} (e : Approximate.Request α) : Result α := by
  classical
  exact if ∀ r, e.run = ok r → ArithmeticWork e r then e.run else .div

noncomputable def physicalMonitor : Monitor where
  visit := checked
  pass e size := by
    unfold checked
    exact ite_eq_left (fun r => arithmeticWork e size (r := r))

theorem checkedWork {α} {e : Approximate.Request α} {r} (call : checked e = ok r) :
    e.run = ok r ∧ ArithmeticWork e r := by
  unfold checked at call
  split at call
  · rename_i fits
    exact ⟨call,fits r call⟩
  exact (div_not_ok call).elim

end Lemma.Machine.GlobalBytes
