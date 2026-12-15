module
public import Specification.Link.Plan

/-! What the size and the steps read of `Shared` (`Specification/Link/ReasonsSize.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What the size and the steps read of `Shared`: the occurrences of every definition, and its
frames. -/
structure SharedOccsFrames (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (sh : plan.Shared) : Prop where
  occs : List.Forall₂
    (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0))
    sh.occs.val P.definitions.zipIdx
  frames : List.Forall₂
    (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A L.rows d) planCap)
    sh.frames.val (List.range P.definitions.length)

end Lemma.Link
