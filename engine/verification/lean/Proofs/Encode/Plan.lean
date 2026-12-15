module
public import Proofs.Encode.Annotations

/-! `EncodeStatic`: there are Rust data for every program, annotations and limits that `plan`
takes, whose table of expressions has fewer than `2^32` nodes. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The Rust limits that stand for limits that are representable. -/
theorem encodeLimits : EncodeLimits := by
  intro L hL
  exact ⟨⟨uz L.steps, uz L.rows⟩, uz_natRep hL.1, uz_natRep hL.2⟩

/-- Rust data stand for the program, the annotations and the limits. -/
theorem exists_planData (P : Program) (A : Annotations) (L : Limits) (hP : P.Representable)
    (hA : Annotations.Representable P A) (hL : L.Representable) :
    ∃ d : PlanData, PlanRep d P A L ∧ d.program.exprs.nodes.val.length < nameLimit ∧
      d.program.exprs.slots.val.length ≤ max 16 (4 * d.program.exprs.nodes.val.length) := by
  obtain ⟨rp, hrep, hwf, hlen, hsl⟩ := exists_program hP.1 P hP.2.1 hP.2.2.1
  obtain ⟨ra, har, hwa, hsp⟩ := exists_annotations hP.1 P A hP.2.1 hP.2.2.1 hA
  obtain ⟨rl, hrl⟩ := encodeLimits L hL
  exact ⟨⟨rp, ra, rl⟩, ⟨hrep, hwf, har, hwa, hsp, hrl⟩, hlen, hsl⟩

theorem encodePlan : EncodePlan := fun P A L hP hA hL =>
  let ⟨d, hd, hlen, _⟩ := exists_planData P A L hP hA hL
  ⟨d, hd, hlen⟩

theorem encodeStatic : EncodeStatic := ⟨encodePlan, encodeLimits⟩

end Lemma.Link.Encode
