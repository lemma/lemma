module
public import Proofs.Encode.Annotations

/-! `EncodePlan`: there are Rust data for every program and annotations that `plan` takes, whose
table of expressions has fewer than `2^32` nodes. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- Rust data stand for the program and the annotations. -/
theorem exists_planData (P : Program) (A : Annotations) (hP : P.Representable)
    (hA : Annotations.Representable P A) :
    ∃ d : PlanData, PlanRep d P A ∧ d.program.exprs.nodes.val.length < nameLimit ∧
      d.program.exprs.slots.val.length ≤ max 16 (4 * d.program.exprs.nodes.val.length) := by
  have hw := measureLimit_of_platform64 hP.1
  obtain ⟨rp, hrep, hwf, hlen, hsl⟩ := exists_program P hP.2.1 hP.2.2.1 hw
  obtain ⟨ra, har, hwa, hsp⟩ := exists_annotations P A hP.2.1 hP.2.2.1 hA
  exact ⟨⟨rp, ra⟩, ⟨hrep, hwf, har, hwa, hsp⟩, hlen, hsl⟩

theorem encodePlan : EncodePlan := fun P A hP hA =>
  let ⟨d, hd, hlen, _⟩ := exists_planData P A hP hA
  ⟨d, hd, hlen⟩

end Lemma.Link.Encode
