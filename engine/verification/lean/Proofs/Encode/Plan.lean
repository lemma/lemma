module
public import Proofs.Encode.Annotations

/-! `EncodePlan`: there are Rust data for every program and annotations that the machine has
room for, which hold nothing but what stands for them (`PlanSized`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- Rust data stand for the program and the annotations. -/
theorem exists_planData (P : Program) (A : Annotations) (hP : P.Fits)
    (hA : Annotations.Fits P A) :
    ∃ d : PlanData, PlanRep d P A ∧ PlanSized d.program d.annotations P A ∧
      d.program.exprs.nodes.val.length < nameLimit ∧
      d.program.exprs.slots.val.length ≤ max 16 (4 * d.program.exprs.nodes.val.length) := by
  obtain ⟨rp, hrep, -, hwf, hlen, hsl, hall⟩ := exists_program P hP.2.1 hP.2.2.1 (.of_fits hP) (by
    have := hP.items
    omega)
  obtain ⟨ra, har, hwa, hsp, hsz⟩ := exists_annotations P A hP.2.1 hP.2.2.1 hA
  exact ⟨⟨rp, ra⟩, ⟨hrep, hwf, har, ⟨hwa.1, hwa.2.1, hwa.2.2.1⟩, hsp⟩, ⟨hall, hsz⟩, hlen, hsl⟩

theorem encodePlan : EncodePlan := fun P A hP hA =>
  let ⟨d, hd, hsz, hlen, _⟩ := exists_planData P A hP hA
  ⟨d, hd, hsz, hlen⟩

end Lemma.Link.Encode
