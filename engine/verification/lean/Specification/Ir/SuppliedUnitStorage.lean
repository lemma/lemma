module
public import Specification.Ir.MeasuredStorage

/-! Storage of a supplied amount, interval, or list containing named
units. The same key may occur in multiple factors and endpoints. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- Processing a factor can stop while adding a place, interning a
frame or an instance, reporting a shape violation, or saving an outcome.
A stopped read keeps the history of the entire prefix. -/
inductive FactorWrites (operand cell fault : List Event → Prop) : List Event → Prop where
  | empty : FactorWrites operand cell fault []
  | read {xs} : operand xs → FactorWrites operand cell fault xs
  | intern {xs} : cell xs → FactorWrites operand cell fault xs
  | wrong {xs} : fault xs → FactorWrites operand cell fault xs
  | append {xs ys} : FactorWrites operand cell fault xs → FactorWrites operand cell fault ys →
      FactorWrites operand cell fault (xs ++ ys)

/-- The path walk precedes the columns for names, exponents, and
dimensions. The size gather and conversion share the unit rule. -/
inductive AmountWrites (count : Nat) (path unit : List Event → Prop) : List Event → Prop where
  | paths {xs} : path xs → AmountWrites count path unit xs
  | columns {xs ys} : path xs → UnitColumnWrites count 3 ys → AmountWrites count path unit (xs ++ ys)
  | finish {xs ys zs} : path xs → UnitColumnWrites count 3 ys → unit zs →
      AmountWrites count path unit (xs ++ ys ++ zs)

/-- An endpoint or an item can suspend before the final merge.
The suffix visited on resumption also contributes its writes. -/
inductive MeasuredInputWrites (amount reads merge result : List Event → Prop) :
    List Event → Prop where
  | empty : MeasuredInputWrites amount reads merge result []
  | convert {xs} : amount xs → MeasuredInputWrites amount reads merge result xs
  | record {xs} : reads xs → MeasuredInputWrites amount reads merge result xs
  | strict {xs} : merge xs → MeasuredInputWrites amount reads merge result xs
  | store {xs} : result xs → MeasuredInputWrites amount reads merge result xs
  | append {xs ys} : MeasuredInputWrites amount reads merge result xs →
      MeasuredInputWrites amount reads merge result ys → MeasuredInputWrites amount reads merge result (xs ++ ys)

end Lemma.Ir.Execution
