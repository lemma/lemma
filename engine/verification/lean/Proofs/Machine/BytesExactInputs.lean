module
public import Proofs.Machine.BytesExactPower

/-! Single words used for whole numbers and ratio units, and the two
independent clones in the large absolute value branch. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

def AbsolutePath (a q : math.rationals.Rational) :=
  math.rationals.absolute a = ok q ∧
  match a with
  | .Small _ => True
  | .Large p => LimbCopy p.numerator ∧ LimbCopy p.denominator ∧ q = .Large { p with negative := false }

theorem absolutePath {a q} (ha : Operand a) (call : math.rationals.absolute a = ok q) :
    AbsolutePath a q := by
  refine ⟨call,?_⟩
  cases a with
  | Small => trivial
  | Large p =>
    have hp : Parts.Operand p := ⟨ha.wf.1,ha.fits⟩
    simp only [math.rationals.absolute,natural_clone_eq,bind_ok] at call
    exact ⟨limbCopy hp.numerator (by decide),limbCopy hp.denominator (by decide),
      (Result.ok_injective call).symm⟩

def TextLengthPath (v : alloc.vec.Vec U32) (out : primitives.Applied) :=
  ∃ x a w raw q u, lift (UScalar.cast .U64 v.len) = ok x ∧ from_u64 x = ok a ∧
    WordPush (alloc.vec.Vec.new _) w 1 ∧ WordPush w raw 2 ∧ LimbBytes.NormalSpace raw a ∧
    math.rationals.whole false a = ok q ∧ ShortWord 1#u32 u ∧
    math.rationals.lowest false a u = ok q ∧ primitives.plain q = ok out

theorem textLengthPath {v d out}
    (call : primitives.unary .TextLength ⟨.Text v,d⟩ = ok out) : TextLengthPath v out := by
  obtain ⟨x,cast,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨a,fromX,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,whole,plain⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,init,last⟩ := (bind_eq_ok ..).mp whole
  obtain ⟨w,raw,first,two,norm⟩ := twoWordPush fromX
  exact ⟨x,a,w,raw,q,u,cast,fromX,first,two,LimbBytes.normalSpace (two.2.1.le.trans (by decide)) norm,
    whole,(shortWord (x := 1#u32) init).1,last,plain⟩

def UnitRatioPath (u : eval.request.RatioUnit) (q : math.rationals.Rational) :=
  eval.request.ratio_unit_size u = ok q ∧ ∃ n d, ShortWord 1#u32 n ∧
    ShortWord (match u with | .Percent => 100#u32 | .Permille => 1000#u32) d ∧
    Reduction 1 false n d q

theorem unitRatioPath {u q} (call : eval.request.ratio_unit_size u = ok q) : UnitRatioPath u q := by
  refine ⟨call,?_⟩
  cases u <;> unfold eval.request.ratio_unit_size at call
  all_goals
    obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨first,hn⟩ := shortWord (x := 1#u32) num
    obtain ⟨second,hd⟩ := shortWord den
    have val := (spec_at (small_spec _) den).2
    exact ⟨n,d,first,second,reduction hn hd (by rw [val]; simp) (by decide) call⟩

end Lemma.Machine.GlobalBytes
