module
public import Specification.Link.Plan
public import Proofs.Plan.MeasuresOk8
public import Proofs.Plan.MeasuresDimSpec
public import Proofs.Plan.MeasuresLookupSpec

/-! Package PM: the decisions of `engine/src/core/plan/measures.rs` (`Decide.dim`, `Decide.measureOk`,
`Decide.shapeOk`, `Decide.programRootOk`, `Decide.combDim`) as `Decide.<name>_proof`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Decide.dim_proof : Decide.dim := by
  intro rp ra P A m ml hin hm
  obtain ⟨hrep, -, -, -, hP, -⟩ := hin
  have h := Meas.dim_spec' hrep hP m
  obtain ⟨o, ho, hq⟩ := spec_imp_exists h
  rw [hm.1] at hq
  exact ⟨o, ho, hq⟩

theorem Decide.measureOk_proof : Decide.measureOk := by
  intro rp ra P A i il hin hi
  obtain ⟨hrep, -, -, -, hP, -⟩ := hin
  have h := Meas.measure_ok_spec hrep hP i (by rw [hi.1]; exact hi.2)
  obtain ⟨b, hb, hq⟩ := spec_imp_exists h
  rw [hi.1] at hq
  exact ⟨b, hb, hq⟩

theorem Decide.shapeOk_proof : Decide.shapeOk := by
  intro rp ra P A d dl hin hd
  obtain ⟨hrep, -, -, -, -, -⟩ := hin
  exact Meas.shape_ok_proof rp P hrep d dl hd

theorem Decide.programRootOk_proof : Decide.programRootOk := by
  intro rp ra P A hin
  obtain ⟨hrep, -, -, -, -, -⟩ := hin
  exact Meas.program_root_ok_proof rp P hrep

theorem Decide.combDim_proof : Decide.combDim := by
  intro rp ra P A fs fl hin hr
  obtain ⟨hrep, -, -, -, hP, -⟩ := hin
  exact spec_imp_exists (Meas.comb_dim_spec' hrep hP fs fl hr) |>.imp fun o ho => ho

end Lemma.Link
