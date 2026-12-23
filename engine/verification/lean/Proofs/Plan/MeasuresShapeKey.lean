module
public import Proofs.Plan.MeasuresLookupSize
public import Proofs.Plan.MeasuresShapeScan
public import Proofs.CommonRust

/-! Range positions do not affect admission. A composite key can be
constructed exactly when every field has a scalar or range type. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

def KeyShape (parts : Option (List KeyPart)) (valid out : Bool) : Prop :=
  out = true ↔ valid = true ∧ parts.isSome = true

end Lemma.Link.Meas
