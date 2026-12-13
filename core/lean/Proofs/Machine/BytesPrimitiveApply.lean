module
public import Proofs.Machine.BytesPrimitiveScalars

/-! Follow the concrete arity and scalar dispatch, including the dimension
computed before division by zero or a failed exact arithmetic operation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

def PowerWork (a : math.rationals.Rational) (d : Factors) (b : math.rationals.Rational)
    (out : primitives.Applied) :=
  primitives.powered a d b = ok out ∧
  (core.slice.Slice.is_empty d = ok false → math.rationals.is_integer b = ok true →
    ¬ (math.rationals.is_zero a = ok true ∧ math.rationals.is_negative b = ok true) →
    ∃ opt scaled x, primitives.small_integer b = ok opt ∧
      (match opt with | none => scaled = none | some m => ScaledPath d m scaled) ∧
      math.rationals.power a b = ok x ∧ primitives.exact .Num scaled x = ok out)

theorem powerWork {a d b out} (size : (d : Factors).val.length ≤ 2^32)
    (call : primitives.powered a d b = ok out) : PowerWork a d b out := by
  refine ⟨call,?_⟩
  intro full whole domain
  simp only [primitives.powered,full,whole,bind_ok,Bool.false_eq_true,↓reduceIte] at call
  obtain ⟨zero,test,call⟩ := (bind_eq_ok ..).mp call
  split at call
  case' isTrue yes =>
    obtain ⟨neg,sign,call⟩ := (bind_eq_ok ..).mp call
    rw [ite_eq_right (show ¬ neg = true from fun h => domain ⟨yes ▸ test,h ▸ sign⟩)] at call
  all_goals
    obtain ⟨opt,small,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨scaled,build,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨x,pow,finish⟩ := (bind_eq_ok ..).mp call
    refine ⟨opt,scaled,x,small,?_,pow,finish⟩
    cases opt with
    | none => exact (Result.ok_injective build).symm
    | some m => exact scaledPath size build

def NumbersWork (op : ir.syntax.Op) (a : math.rationals.Rational) (d : Factors)
    (b : math.rationals.Rational) (e : Factors) (out : primitives.Applied) :=
  primitives.numbers op a d b e = ok out ∧
  (ir.syntax.same_dimension d e = ok true → RoundingWork op .Num d a b out) ∧
  match op with
  | .Add | .Sub => ir.syntax.same_dimension d e = ok true → CopiedPath d
  | .Mul => ∃ v x, CombinedPath d e false v ∧ math.rationals.multiply a b = ok x ∧
      primitives.exact .Num v x = ok out
  | .Div => ∃ v, CombinedPath d e true v ∧ primitives.quotient .Num v a b = ok out
  | .Pow => core.slice.Slice.is_empty e = ok true → PowerWork a d b out
  | _ => True

theorem numbersWork {op a d b e out} (ld : (d : Factors).val.length ≤ 2^32)
    (le : (e : Factors).val.length ≤ 2^32) (room : RationalRoom b)
    (call : primitives.numbers op a d b e = ok out) : NumbersWork op a d b e out := by
  refine ⟨call,?_,?_⟩
  · intro same
    cases op <;> try exact True.intro
    all_goals
      simp only [primitives.numbers,primitives.stepped_numbers,same,bind_ok,↓reduceIte] at call
      exact steppedPath ld room call
  cases op <;> try exact True.intro
  case Add | Sub => exact fun _ => copiedPath ld
  case Mul =>
    obtain ⟨v,merge,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨x,mul,finish⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,x,combinedPath ld le merge,mul,finish⟩
  case Div =>
    obtain ⟨v,merge,finish⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,combinedPath ld le merge,finish⟩
  case Pow =>
    intro empty
    simp only [primitives.numbers,empty,bind_ok,↓reduceIte] at call
    exact powerWork ld call

def OperandRoom (x : primitives.Operand) :=
  x.dimension.val.length ≤ 2^32 ∧
  match x.sc with
  | .Num q | .Ratio q => RationalRoom q
  | _ => True

def BinaryWork (op : ir.syntax.Op) (x y : primitives.Operand) (out : primitives.Applied) :=
  primitives.binary op x y = ok out ∧
  match x.sc,y.sc with
  | .Num a,.Num b => NumbersWork op a x.dimension.deref b y.dimension.deref out
  | .Num a,.Ratio b => primitives.number_and_ratio op a x.dimension.deref b = ok out ∧
      (op = .Mul ∨ op = .Div → CopiedPath x.dimension.deref)
  | .Ratio a,.Num b => primitives.ratio_and_number op a b y.dimension.deref = ok out ∧
      (op = .Mul → CopiedPath y.dimension.deref)
  | .Ratio a,.Ratio b => primitives.ratios op a b = ok out ∧
      RoundingWork op .Ratio ratioDimension a b out
  | _,_ => True

theorem binaryWork {op x y out} (left : OperandRoom x) (right : OperandRoom y)
    (call : primitives.binary op x y = ok out) : BinaryWork op x y out := by
  have ld : x.dimension.deref.val.length ≤ 2^32 := by simpa using left.1
  have le : y.dimension.deref.val.length ≤ 2^32 := by simpa using right.1
  obtain ⟨sc,d⟩ := x
  obtain ⟨tc,e⟩ := y
  refine ⟨call,?_⟩
  cases sc <;> cases tc <;> try exact True.intro
  · exact numbersWork ld le right.2 call
  · exact ⟨call,fun _ => copiedPath ld⟩
  · exact ⟨call,fun _ => copiedPath le⟩
  refine ⟨call,?_⟩
  have size : ratioDimension.val.length ≤ 2^32 := by decide
  simp only [primitives.binary,primitives.ratios,lift,bind_ok] at call
  cases op <;> first | exact True.intro | exact steppedPath size right.2 call

def UnaryWork (op : ir.syntax.Op) (x : primitives.Operand) (out : primitives.Applied) :=
  primitives.unary op x = ok out ∧
  match x.sc with
  | .Num a => NumberWork op a x.dimension.deref out
  | .Ratio a => RatioWork op a out
  | _ => True

theorem unaryWork {op x out} (input : OperandRoom x)
    (call : primitives.unary op x = ok out) : UnaryWork op x out := by
  have ld : x.dimension.deref.val.length ≤ 2^32 := by simpa using input.1
  obtain ⟨sc,d⟩ := x
  refine ⟨call,?_⟩
  cases sc <;> try exact True.intro
  · exact numberWork input.2 ld call
  exact ratioWork input.2 call

def ApplyWork (op : ir.syntax.Op) (xs : Slice primitives.Operand) (out : primitives.Applied) :=
  primitives.apply op xs = ok out ∧ (∀ x ∈ xs.val, OperandRoom x) ∧
  if xs.len = 1#usize then ∃ x, xs.index_usize 0#usize = ok x ∧ UnaryWork op x out
  else if xs.len = 2#usize then ∃ x y, xs.index_usize 0#usize = ok x ∧
    xs.index_usize 1#usize = ok y ∧ BinaryWork op x y out
  else out = .Undefined

theorem applyWork {op xs out} (inputs : ∀ x ∈ (xs : Slice primitives.Operand).val, OperandRoom x)
    (call : primitives.apply op xs = ok out) : ApplyWork op xs out := by
  refine ⟨call,inputs,?_⟩
  have get {i x} (slot : xs.index_usize i = ok x) :=
    inputs x (List.mem_of_getElem? (QueryCanon.slice_index_eq_ok slot))
  dsimp only [primitives.apply] at call
  split at call
  · rename_i one
    rw [ite_eq_left one]
    obtain ⟨x,slot,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨x,slot,unaryWork (get slot) call⟩
  rename_i more
  rw [ite_eq_right more]
  split at call
  · rename_i two
    rw [ite_eq_left two]
    obtain ⟨x,first,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨y,second,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨x,y,first,second,binaryWork (get first) (get second) call⟩
  rename_i other
  rw [ite_eq_right other]
  exact (Result.ok_injective call).symm

end Lemma.Machine.GlobalBytes
