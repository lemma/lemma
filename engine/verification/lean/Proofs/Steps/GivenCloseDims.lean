module
public import Proofs.F1.Dims
public import Proofs.Steps.GivenSpecs

/-! Package R6: `GvFactorsDim` from `Helper.factorsDim_proof` (F1). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir

theorem gvFactorsDim_proof : GvFactorsDim := by
  intro ctx heap c L memo es fs fl hE hlen hfl
  have hl := hfl.length_eq
  obtain ⟨r, hr, hw⟩ := Helper.factorsDim_proof ctx heap c L memo es fs fl hE (by omega) hfl
  rw [hr]
  exact (WP.spec_ok _).2 hw

end Lemma.Link
