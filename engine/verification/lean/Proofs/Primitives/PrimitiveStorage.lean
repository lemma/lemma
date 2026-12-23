module
public import Proofs.Primitives.Families
public import Proofs.Common

/-! Composition of the dimension and magnitude requests of a primitive. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Ir.Execution

namespace Lemma.Proofs

abbrev directPrimitive (run : PrimitiveRun) :=
  run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32)
    (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64)) ()

/-- Every operator supplies an allocation history. The exact operators
retain their narrower bounds independently of approximation. -/
def PrimitiveSpec (covered : Prop) (width : Nat) (run : PrimitiveRun)
    (meaning : Option Ir.Res) : Prop :=
  ∃ r : primitives.Applied, r.Rep meaning ∧ directPrimitive run = ok (.Ok r, ()) ∧
    ∃ events, (∀ stride, OperationWrites covered stride width (events stride)) ∧
      PrimitiveResult run r events

namespace PrimitiveSpec

variable {covered : Prop} {width : Nat} {run : PrimitiveRun} {meaning : Option Ir.Res}
  {out : primitives.Applied} {cost : Nat → List Event}

theorem operation (okOut : out.Rep meaning)
    (writes : ∀ stride, OperationWrites covered stride width (cost stride))
    (execution : PrimitiveResult run out cost) :
    PrimitiveSpec covered width run meaning :=
  ⟨out,okOut,execution.direct,cost,writes,execution⟩

theorem checked (okOut : out.Rep meaning)
    (writes : ∀ stride, PrimitiveWrites stride width (cost stride))
    (execution : PrimitiveResult run out cost) :
    PrimitiveSpec covered width run meaning :=
  operation okOut (fun stride => .exact (writes stride)) execution

theorem immediate (okOut : out.Rep meaning)
    (same : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state : M),
      run limbs dims state = ok (.Ok out,state)) :
    PrimitiveSpec covered width run meaning := by
  apply checked (cost := fun _ => []) okOut (fun _ => .immediate)
  intro M trace limbs dims state prior stride numbers dimensions live
  simp only [same,List.append_nil]
  exact CopyTrace.done _ live

theorem undefined : PrimitiveSpec covered width (fun _ _ state => ok (.Ok .Undefined,state)) none :=
  immediate (out := .Undefined) trivial fun _ _ _ => rfl

theorem approximation {compute : ArithmeticRun math.approximate.Approximation}
    {view : Result math.approximate.Approximation} {P : math.approximate.Approximation → Prop}
    {r : math.approximate.Approximation} (special : ¬ covered)
    (stored : Approximate.Stored view compute P) (same : view = ok r)
    (okOut : out.Rep meaning)
    (finish : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t : M),
      compute limbs state = ok (.Ok r,t) → run limbs dims state = ok (.Ok out,t))
    (stop : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t : M) reason,
      compute limbs state = ok (.Err reason,t) → run limbs dims state = ok (.Err reason,t)) :
    PrimitiveSpec covered width run meaning := by
  obtain ⟨x,events,granted,_,writes,call⟩ := stored
  cases ok_injective (granted.symm.trans same)
  apply operation (cost := fun _ => events) okOut (fun _ => .approximate special writes)
  intro M trace limbs dims state prior stride numbers dimensions live
  exact (call numbers live).map (finish limbs dims state) (stop limbs dims state)

theorem arithmetic {T : Type} {compute : ArithmeticRun T} {val : T} {events : List Event}
    (call : LimbResult compute val events) (budget : ∀ stride, PrimitiveWrites stride width events)
    (okOut : out.Rep meaning)
    (finish : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t : M),
      compute limbs state = ok (.Ok val,t) → run limbs dims state = ok (.Ok out,t))
    (stop : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t : M) reason,
      compute limbs state = ok (.Err reason,t) → run limbs dims state = ok (.Err reason,t)) :
    PrimitiveSpec covered width run meaning := by
  apply checked (cost := fun _ => events) okOut budget
  intro M trace limbs dims state prior stride numbers dimensions live
  exact (call numbers live).map (finish limbs dims state) (stop limbs dims state)

theorem dimension {T D : Type} {compute : ArithmeticRun T} {val : T} {events : List Event}
    {make : DimensionRun D} {d : D} {n : Nat}
    (copy : DimensionResult make d (freshEvents n))
    (call : LimbResult compute val events)
    (budget : ∀ stride, PrimitiveWrites stride width (freshEvents n stride ++ events))
    (okOut : out.Rep meaning)
    (finish : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t u : M),
      make dims state = ok (.Ok d,t) → compute limbs t = ok (.Ok val,u) →
      run limbs dims state = ok (.Ok out,u))
    (stop : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t u : M) reason,
      make dims state = ok (.Ok d,t) → compute limbs t = ok (.Err reason,u) →
      run limbs dims state = ok (.Err reason,u))
    (early : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state t : M) reason,
      make dims state = ok (.Err reason,t) → run limbs dims state = ok (.Err reason,t)) :
    PrimitiveSpec covered width run meaning := by
  apply checked (cost := fun stride => freshEvents n stride ++ events) okOut budget
  intro M trace limbs dims state prior stride numbers dimensions live
  rw [← List.append_assoc]
  apply (copy dimensions live).thenCall
  · intro t h here
    apply (call numbers here).map
    · exact fun u h' => finish limbs dims state t u h h'
    · exact fun u reason h' => stop limbs dims state t u reason h h'
  · exact early limbs dims state

theorem stepped (k : primitives.Kind) (d : Slice (Usize × I64))
    (rounding : math.rationals.Rounding) {a step : math.rationals.Rational}
    (ha : Rational.Valid a) (hs : Rational.Valid step) (hd : DimShape d.val) (hbd : DimBound d.val)
    (hk : k = .Ratio → d.val = []) (size : d.val.length ≤ width) :
    PrimitiveSpec covered width
      (fun limbs dims state => primitives.try_stepped limbs dims state k d rounding a step)
      (some (Ir.stepped k.toSc (dimOf d.val) rounding.toFn (Rational.toQ a) (Rational.toQ step))) := by
  obtain ⟨r,events,rep,writes,history⟩ := stepped_checked k d rounding ha hs hd hbd hk
  obtain ⟨copy,len⟩ := rational_writes hs
  exact checked rep (fun stride => .round size copy len (writes stride)) history

theorem sameDimension {d e : Slice (Usize × I64)} (hd : DimShape d.val)
    (he : DimShape e.val) (inner : dimOf d.val = dimOf e.val → PrimitiveSpec covered width run meaning) :
    PrimitiveSpec covered width (fun limbs dims state => do
      let same ← ir.syntax.same_dimension d e
      if same then run limbs dims state else ok (.Ok .Undefined,state))
      (if dimOf d.val = dimOf e.val then meaning else none) := by
  obtain ⟨same,call,eq⟩ := spec_imp_exists (same_dimension_spec hd he)
  cases same
  · have ne := mt eq.mpr Bool.false_ne_true
    simp only [call,bind_ok,Bool.false_eq_true,↓reduceIte,ite_eq_right ne]
    exact undefined
  · have h := eq.mp rfl
    simp only [call,bind_ok,ite_true,ite_eq_left h]
    exact inner h

end PrimitiveSpec

end Lemma.Proofs
