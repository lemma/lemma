module
public import Proofs.Machine.BytesPrimitiveScalars
public import Proofs.Machine.BytesExactDispatch
public import Proofs.Machine.BytesApproximateDispatch

/-! Follow the concrete arity and scalar dispatch, including the dimension
computed before division by zero or a failed exact arithmetic operation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

def PowerWork (a : math.rationals.Rational) (d : Factors) (b : math.rationals.Rational)
    (out : primitives.Applied) :=
  primitives.powered a d b = ok out ∧
  (core.slice.Slice.is_empty d = ok true → ApproximatePower .Num a b out) ∧
  (core.slice.Slice.is_empty d = ok false → math.rationals.is_integer b = ok true →
    ¬ (math.rationals.is_zero a = ok true ∧ math.rationals.is_negative b = ok true) →
    ∃ opt scaled x, primitives.small_integer b = ok opt ∧
      (match opt with | none => scaled = none | some m => ScaledPath d m scaled) ∧
      math.rationals.power a b = ok x ∧ IntegerPower a b x ∧ primitives.exact .Num scaled x = ok out)

theorem powerWork {a d b out} (ha : Operand a) (hb : Operand b) (size : (d : Factors).val.length ≤ 2^32)
    (call : primitives.powered a d b = ok out) : PowerWork a d b out := by
  refine ⟨call,?_,?_⟩
  · intro empty
    simp only [primitives.powered,empty,bind_ok,↓reduceIte] at call
    exact approximatePower ha hb call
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
    refine ⟨opt,scaled,x,small,?_,pow,integerPower ha hb pow,finish⟩
    cases opt with
    | none => exact (Result.ok_injective build).symm
    | some m => exact scaledPath size build

def NumbersWork (op : ir.syntax.Op) (a : math.rationals.Rational) (d : Factors)
    (b : math.rationals.Rational) (e : Factors) (out : primitives.Applied) :=
  primitives.numbers op a d b e = ok out ∧
  (ir.syntax.same_dimension d e = ok true → RoundingWork op .Num d a b out) ∧
  match op with
  | .Add | .Sub => ir.syntax.same_dimension d e = ok true → CopiedPath d ∧
      ∃ v x, primitives.copied d = ok v ∧ SumPath a b (match op with | .Sub => true | _ => false) x ∧
        primitives.exact .Num (some v) x = ok out
  | .Mul => ∃ v x, CombinedPath d e false v ∧ math.rationals.multiply a b = ok x ∧
      MultiplyPath a b x ∧ primitives.exact .Num v x = ok out
  | .Div => ∃ v, CombinedPath d e true v ∧ QuotientPath .Num v a b out
  | .Mod => RemainderPath a b out
  | .Lt | .Le | .Gt | .Ge | .Is => ir.syntax.same_dimension d e = ok true → ComparedPath op a b out
  | .Pow => core.slice.Slice.is_empty e = ok true → PowerWork a d b out
  | _ => True

theorem numbersWork {op a d b e out} (ha : Operand a) (hb : Operand b)
    (ld : (d : Factors).val.length ≤ 2^32)
    (le : (e : Factors).val.length ≤ 2^32) (room : RationalRoom b)
    (call : primitives.numbers op a d b e = ok out) : NumbersWork op a d b e out := by
  refine ⟨call,?_,?_⟩
  · intro same
    cases op <;> try exact True.intro
    all_goals
      simp only [primitives.numbers,primitives.stepped_numbers,same,bind_ok,↓reduceIte] at call
      exact steppedPath ld ha hb room call
  cases op <;> try exact True.intro
  case Add | Sub =>
    intro same
    simp only [primitives.numbers,same,bind_ok,↓reduceIte] at call
    obtain ⟨v,copy,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨x,run,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨copiedPath ld,v,x,copy,sumPath ha hb run,call⟩
  case Mod => exact remainderPath ha hb call
  case Lt | Le | Gt | Ge | Is =>
    intro same
    simp only [primitives.numbers,same,bind_ok,↓reduceIte] at call
    exact comparedPath ha hb call
  case Mul =>
    obtain ⟨v,merge,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨x,mul,finish⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,x,combinedPath ld le merge,mul,multiplyPath ha hb mul,finish⟩
  case Div =>
    obtain ⟨v,merge,finish⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,combinedPath ld le merge,quotientPath ha hb finish⟩
  case Pow =>
    intro empty
    simp only [primitives.numbers,empty,bind_ok,↓reduceIte] at call
    exact powerWork ha hb ld call

def OperandRoom (x : primitives.Operand) :=
  x.dimension.val.length ≤ 2^32 ∧
  match x.sc with
  | .Num q | .Ratio q => RationalRoom q ∧ Operand q
  | _ => True

def BinaryWork (op : ir.syntax.Op) (x y : primitives.Operand) (out : primitives.Applied) :=
  primitives.binary op x y = ok out ∧
  match x.sc,y.sc with
  | .Num a,.Num b => NumbersWork op a x.dimension.deref b y.dimension.deref out
  | .Num a,.Ratio b => primitives.number_and_ratio op a x.dimension.deref b = ok out ∧
      (op = .Pow → ApproximatePower .Num a b out) ∧
      (op = .Mul ∨ op = .Div → CopiedPath x.dimension.deref) ∧
      (op = .Mul → MixedProduct x.dimension.deref a b out) ∧
      (op = .Div → ∃ v, primitives.copied x.dimension.deref = ok v ∧ QuotientPath .Num (some v) a b out)
  | .Ratio a,.Num b => primitives.ratio_and_number op a b y.dimension.deref = ok out ∧
      (op = .Pow → ApproximatePower .Ratio a b out) ∧
      (op = .Mul → CopiedPath y.dimension.deref) ∧
      (op = .Mul → MixedProduct y.dimension.deref a b out) ∧
      (op = .Div → core.slice.Slice.is_empty y.dimension.deref = ok true →
        QuotientPath .Ratio (some (alloc.vec.Vec.new _)) a b out)
  | .Ratio a,.Ratio b => primitives.ratios op a b = ok out ∧
      (op = .Pow → ApproximatePower .Ratio a b out) ∧
      RoundingWork op .Ratio ratioDimension a b out ∧ RatioArithmetic op a b out
  | _,_ => True

theorem binaryWork {op x y out} (left : OperandRoom x) (right : OperandRoom y)
    (call : primitives.binary op x y = ok out) : BinaryWork op x y out := by
  have ld : x.dimension.deref.val.length ≤ 2^32 := by simpa using left.1
  have le : y.dimension.deref.val.length ≤ 2^32 := by simpa using right.1
  obtain ⟨sc,d⟩ := x
  obtain ⟨tc,e⟩ := y
  refine ⟨call,?_⟩
  cases sc <;> cases tc <;> try exact True.intro
  · exact numbersWork left.2.2 right.2.2 ld le right.2.1 call
  · refine ⟨call,?_,fun _ => copiedPath ld,?_,?_⟩
    · rintro rfl
      exact approximatePower left.2.2 right.2.2 call
    · rintro rfl
      exact mixedProduct left.2.2 right.2.2 call
    rintro rfl
    obtain ⟨v,copy,run⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,copy,quotientPath left.2.2 right.2.2 run⟩
  · refine ⟨call,?_,fun _ => copiedPath le,?_,?_⟩
    · rintro rfl
      exact approximatePower left.2.2 right.2.2 call
    · rintro rfl
      exact mixedProduct left.2.2 right.2.2 call
    rintro rfl empty
    simp only [primitives.binary,primitives.ratio_and_number,empty,bind_ok,↓reduceIte] at call
    exact quotientPath left.2.2 right.2.2 call
  refine ⟨call,?_,?_,ratioArithmetic left.2.2 right.2.2 call⟩
  · rintro rfl
    exact approximatePower left.2.2 right.2.2 call
  have size : ratioDimension.val.length ≤ 2^32 := by decide
  simp only [primitives.binary,primitives.ratios,lift,bind_ok] at call
  cases op <;> first | exact True.intro | exact steppedPath size left.2.2 right.2.2 right.2.1 call

def UnaryWork (op : ir.syntax.Op) (x : primitives.Operand) (out : primitives.Applied) :=
  primitives.unary op x = ok out ∧
  match x.sc with
  | .Num a => NumberWork op a x.dimension.deref out ∧ FunctionPath op a out
  | .Ratio a => RatioWork op a out
  | .Text v => op = .TextLength → TextLengthPath v out
  | _ => True

theorem unaryWork {op x out} (input : OperandRoom x)
    (call : primitives.unary op x = ok out) : UnaryWork op x out := by
  have ld : x.dimension.deref.val.length ≤ 2^32 := by simpa using input.1
  obtain ⟨sc,d⟩ := x
  refine ⟨call,?_⟩
  cases sc <;> try exact True.intro
  · exact ⟨numberWork input.2.2 input.2.1 ld call,functionPath input.2.2 call⟩
  · exact ratioWork input.2.2 input.2.1 call
  rintro rfl
  exact textLengthPath call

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
