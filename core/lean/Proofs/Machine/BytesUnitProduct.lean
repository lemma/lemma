module
public import Proofs.Machine.BytesUnitSizes
public import Proofs.Machine.BytesExactPower

/-! The exact operands and returned rational buffers of each unit product.
Include the scratch allocated before either limit check fails. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.units

namespace Lemma.Machine.GlobalBytes

abbrev ProductCursor := math.rationals.Rational × Option ir.syntax.Op × Usize
abbrev unitBody (sizes : Slice math.rationals.Rational) (exps : Slice I64) (z : ProductCursor) :=
  unit_product_loop.body sizes exps z.1 z.2.1 z.2.2

def ExactRoom : math.rationals.Exact → Prop
  | .TooLarge => True
  | .Value q => Rational.Valid q ∧ RationalRoom q

theorem exactRoom {q x} (rep : Exact.Is q x) : ExactRoom x := by
  cases x with
  | TooLarge => trivial
  | Value r => exact ⟨rep.1,rationalRoom rep.1⟩

theorem multiplyRoom {a b x} (left : Rational.Valid a) (right : Rational.Valid b)
    (call : math.rationals.multiply a b = ok x) : ExactRoom x := by
  obtain ⟨y,run,rep⟩ := rationals_multiply_ok left right
  cases Result.ok_injective (run.symm.trans call)
  exact exactRoom rep

def UnitFactor (sizes : Slice math.rationals.Rational) (exps : Slice I64) (z : ProductCursor)
    (r : ControlFlow ProductCursor (math.rationals.Rational × Option ir.syntax.Op)) :=
  RationalRoom z.1 ∧ match r with
  | .done _ => True
  | .cont _ => ∃ a k n x, sizes.index_usize z.2.2 = ok a ∧ exps.index_usize z.2.2 = ok k ∧
      math.rationals.from_i64 k = ok n ∧ RationalRoom a ∧ RationalRoom n ∧
      math.rationals.power a n = ok x ∧ IntegerPower a n x ∧ ExactRoom x ∧
      ∀ p, x = .Value p → ∃ y, math.rationals.multiply z.1 p = ok y ∧ MultiplyPath z.1 p y ∧ ExactRoom y

def UnitProductPath (sizes : Slice math.rationals.Rational) (exps : Slice I64) (out : Product) :=
  ∃ one last failed, math.rationals.one = ok one ∧ unit_product one sizes exps = ok out ∧
    History (unitBody sizes exps) (UnitFactor sizes exps) (one,none,0#usize) (last,failed) ∧
    Rational.Valid last ∧ RationalRoom last ∧
    out = (match failed with | none => .Done last | some op => .Fails op)

theorem unitProductPath {sizes exps one out} (good : SizeInputs (sizes : Slice math.rationals.Rational).val)
    (start : math.rationals.one = ok one) (call : unit_product one sizes exps = ok out) :
    UnitProductPath sizes exps out := by
  obtain ⟨initial,eq,valid,-⟩ := rationals_one_ok
  cases Result.ok_injective (eq.symm.trans start)
  have run := call
  unfold unit_product at run
  obtain ⟨⟨last,failed⟩,loopRun,finish⟩ := (bind_eq_ok ..).mp run
  refine ⟨one,last,failed,start,call,?_⟩
  suffices path : History (unitBody sizes exps) (UnitFactor sizes exps) (one,none,0#usize)
      (last,failed) ∧ Rational.Valid last by
    refine ⟨path.1,path.2,rationalRoom path.2,?_⟩
    cases failed <;> exact (Result.ok_injective finish).symm
  refine historyOfCall (fun z : ProductCursor => Rational.Valid z.1)
    (fun z => Rational.Valid z.1) loopRun valid ?_
  rintro ⟨acc,f,i⟩ okAcc r body
  dsimp only at okAcc
  refine ⟨⟨rationalRoom okAcc,?_⟩,?_⟩ <;>
    dsimp only [unitBody,unit_product_loop.body] at body <;> split_ifs at body
  all_goals try cases Result.ok_injective body; first | exact True.intro | exact okAcc
  all_goals
    obtain ⟨a,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨n,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨x,pow,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨next,bad⟩,mul,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    obtain ⟨va,nz⟩ := good a (List.mem_of_getElem? (QueryCanon.slice_index_eq_ok get))
    obtain ⟨b,fromK,vn,value⟩ := rationals_from_i64_ok k
    cases Result.ok_injective (fromK.symm.trans make)
    obtain ⟨e,exp,rep⟩ := rationals_power_ok va vn value (.inl nz)
    cases Result.ok_injective (exp.symm.trans pow)
  · refine ⟨a,k,n,x,get,read,fromK,rationalRoom va,rationalRoom vn,exp,integerPower va vn exp,exactRoom rep,?_⟩
    rintro p rfl
    obtain ⟨y,prod,-⟩ := (bind_eq_ok ..).mp mul
    exact ⟨y,prod,multiplyPath okAcc rep.1 prod,multiplyRoom okAcc rep.1 prod⟩
  cases x with
  | TooLarge => cases Result.ok_injective mul; exact okAcc
  | Value p =>
    obtain ⟨y,prod,mul⟩ := (bind_eq_ok ..).mp mul
    have paid := multiplyRoom okAcc rep.1 prod
    cases y with
    | TooLarge => cases Result.ok_injective mul; exact okAcc
    | Value t => cases Result.ok_injective mul; exact paid.1

def SuppliedProductPath (n : math.rationals.Rational) (sizes : Slice math.rationals.Rational)
    (exps : Slice I64) (out : Product) :=
  supplied_product n sizes exps = ok out ∧ RationalRoom n ∧ ∃ product,
    UnitProductPath sizes exps product ∧
    match product with
    | .Fails op => out = .Fails op
    | .Done q => ∃ x, math.rationals.multiply n q = ok x ∧ MultiplyPath n q x ∧ ExactRoom x ∧
        out = (match x with | .TooLarge => .Fails .Mul | .Value r => .Done r)

theorem suppliedProductPath {n sizes exps out} (valid : Rational.Valid n)
    (good : SizeInputs (sizes : Slice math.rationals.Rational).val)
    (call : supplied_product n sizes exps = ok out) : SuppliedProductPath n sizes exps out := by
  refine ⟨call,rationalRoom valid,?_⟩
  unfold supplied_product at call
  obtain ⟨one,start,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨product,run,call⟩ := (bind_eq_ok ..).mp call
  have path := unitProductPath good start run
  refine ⟨product,path,?_⟩
  cases product with
  | Fails op => exact (Result.ok_injective call).symm
  | Done q =>
    obtain ⟨x,mul,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨-,last,failed,-,-,-,okLast,-,eq⟩ := path
    cases failed <;> cases eq
    refine ⟨x,mul,multiplyPath valid okLast mul,multiplyRoom valid okLast mul,?_⟩
    cases x <;> exact (Result.ok_injective call).symm

end Lemma.Machine.GlobalBytes
