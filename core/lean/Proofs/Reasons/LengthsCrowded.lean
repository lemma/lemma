module
public import Specification.Link.ReasonsLengths
public import Proofs.Plan.BoundSize
public import Proofs.Plan.BoundFramesAll

/-! `is_crowded` of the counts of the occurrences decides `Program.TooManyOccurrences`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem lr_occs_at (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P)
    (occs : alloc.vec.Vec (alloc.vec.Vec plan.occurrences.Occurrence))
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx) :
    ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (occsAt P A q) := by
  intro q hq
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hq' : q < P.definitions.length := by omega
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
  have hz : P.definitions.zipIdx[q]? = some (D, q) := by simp [hD]
  obtain ⟨v2, hv2, hr⟩ := forall₂_getElem?' hocc hz
  refine ⟨v2, hv2, ?_⟩
  unfold occsAt
  rw [hD]
  exact hr

/-- `counts` then `is_crowded` is `Program.TooManyOccurrences`. -/
theorem crowded_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) :
    ∃ (c : Bool) (e sc : U128), plan.bound.counts rp (alloc.vec.Vec.deref sh.occs) = ok (e, sc) ∧
      plan.lengths_reasons.is_crowded e sc = ok c ∧ (c = true ↔ P.TooManyOccurrences A) := by
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have h := counts_spec rp ra (alloc.vec.Vec.deref sh.occs) (occsAt P A) (by
    simpa using lr_occs_at rp ra P A hprog sh.occs hocc)
  obtain ⟨⟨expressions, scopes⟩, hcnt, hex, hsc⟩ := Lemma.Proofs.spec_imp_exists h
  simp only at hex hsc
  unfold plan.lengths_reasons.is_crowded
  simp only [lift, bind_ok]
  have hcast : ∀ x : Usize, (UScalar.cast .U128 x).val = x.val := cast_usize_u128
  have hL := LARGEST_val
  have hlc : largest < planCap := by unfold largest planCap; omega
  have hex' : expressions.val = min (((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum) planCap := by
    rw [hex, hpl]
    have := sum_zipIdx_occs P A (fun l => l.length)
    unfold tlCount
    rw [this]
  have hsc' : scopes.val = min (((P.definitions.zipIdx).map fun p =>
      ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum) planCap := by
    rw [hsc, hpl]
    have := sum_zipIdx_occs P A (fun l => (l.filter fun x => x.1.bodyOp?.isSome).length)
    unfold tlBodies
    rw [this]
  have hpo : (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔
      P.TooLargeFails A .tooManyOccurrences := by
    have : (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔
        expressions.val > (UScalar.cast .U128 plan.bound.LARGEST).val := Iff.rfl
    rw [this, hex', hcast, hL]
    simp only [Program.TooLargeFails]
    omega
  have hpb : (scopes > UScalar.cast .U128 plan.bound.LARGEST) ↔
      P.TooLargeFails A .tooManyBodyOccurrences := by
    have : (scopes > UScalar.cast .U128 plan.bound.LARGEST) ↔
        scopes.val > (UScalar.cast .U128 plan.bound.LARGEST).val := Iff.rfl
    rw [this, hsc', hcast, hL]
    simp only [Program.TooLargeFails]
    omega
  by_cases hp : expressions > UScalar.cast .U128 plan.bound.LARGEST
  · refine ⟨true, expressions, scopes, hcnt, ?_, ?_⟩
    · simp only [hp, ↓reduceIte, bind_ok, ite_self]
    · exact ⟨fun _ => Or.inl (hpo.mp hp), fun _ => rfl⟩
  · by_cases hq : scopes > UScalar.cast .U128 plan.bound.LARGEST
    · refine ⟨true, expressions, scopes, hcnt, ?_, ?_⟩
      · simp only [hp, hq, ↓reduceIte, bind_ok]
      · exact ⟨fun _ => Or.inr (hpb.mp hq), fun _ => rfl⟩
    · refine ⟨false, expressions, scopes, hcnt, ?_, ?_⟩
      · simp only [hp, hq, ↓reduceIte, bind_ok]
      · unfold Program.TooManyOccurrences
        constructor
        · intro h; exact absurd h (by simp)
        · rintro (h | h)
          · exact absurd (hpo.mpr h) hp
          · exact absurd (hpb.mpr h) hq

end Lemma.Link
