module
public import Proofs.Plan.MeasuresLookupSize
public import Proofs.Plan.MeasuresShapeScan
public import Proofs.CommonRust

/-! The key of a definition (`key_shape`, `key_part_of`, `key_parts`, `key_ok` of
`engine/src/core/plan/measures.rs` and `engine/src/core/plan/types.rs`) as `Program.KeyOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem is_range_spec {p : ir.syntax.KeyPart} {P : KeyPart} (h : KeyPartRep p P) :
    plan.types.is_range p ⦃ b => b = true ↔ P.IsRange ⦄ := by
  cases p <;> cases P <;> simp_all [KeyPartRep, plan.types.is_range, KeyPart.IsRange]

end Lemma.Link.Meas
