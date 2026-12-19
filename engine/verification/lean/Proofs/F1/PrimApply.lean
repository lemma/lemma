module
public import Proofs.Math.NumericView
public import Proofs.Primitives.Apply
public import Proofs.Steps.PureHas
public import Proofs.F1.Operands

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

/-- The two operands of a binary primitive can be merged in one vector. -/
def DimensionRoom (x : Value) : Prop :=
  ∀ o, OperandOf x o → 2 * o.dimension.val.length < Usize.max

/-- The measures of an operand are below `measureLimit`, so two operands merge in one vector. -/
theorem dimensionRoom (x : Value) : DimensionRoom x := by
  rintro o ⟨p, -, -, -, hl, -⟩
  have := measureLimit_twice
  omega

end Lemma.Link.F1
