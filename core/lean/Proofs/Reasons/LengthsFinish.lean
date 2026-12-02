module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsAssemble

/-! The end of `lengths_reasons::lengths_reports`: the reports of the paths found, then the total. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The reports that were appended stand for exactly the reports of `Reports` of the kind `lengths`
at the spot. -/
def LenConcl (P : Program) (A : Annotations) (L : Limits) (x : Spot)
    (new : List plan.reports.Report) : Prop :=
  (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .lengths ∧ y.spot = x ∧ ReportRep r y) ∧
    (∀ y ∈ Reports P A L, y.kind = .lengths → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
    new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y)

theorem lengths_finish (P : Program) (A : Annotations) (L : Limits) (spot : plan.reports.Spot)
    (x : Spot) (hS : SpotRep spot x) (Fcond Scond : List Nat → Prop) (tcond : Prop)
    (hQ : ∀ y : Report, (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = x) ↔
      (y.kind = .lengths ∧ y.spot = x ∧
        ((∃ ns, y.reason = .length ns ∧ Fcond ns ∧ (y.secondary = true ↔ Scond ns)) ∨
          (y.reason = .total ∧ tcond ∧ y.secondary = false))))
    (found : alloc.vec.Vec plan.lengths_reasons.Found) (Fs : List (List Nat × Bool))
    (hFs : List.Forall₂ LengthsFoundRep found.val Fs) (hnd : (Fs.map (·.1)).Nodup)
    (hF : ∀ ns, (∃ b, (ns, b) ∈ Fs) ↔ Fcond ns)
    (hT : ∀ ns, (ns, true) ∈ Fs ↔ Fcond ns ∧ Scond ns)
    (tot : Bool) (htot : tot = true ↔ tcond) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : out.val.length + Fs.length + 1 < Usize.max) :
    (do
      let out1 ← plan.lengths_reasons.lengths_reports_loop spot out found 0#usize
      if tot then
        alloc.vec.Vec.push out1
          ({ spot, rejection := plan.reports.Rejection.Lengths,
             reason := plan.reports.Reason.Total, secondary := false } : plan.reports.Report)
      else ok out1 : Result (alloc.vec.Vec plan.reports.Report)) ⦃ r =>
      ∃ new : List plan.reports.Report, r.val = out.val ++ new ∧ LenConcl P A L x new ⦄ := by
  step with lengths_loop_spec spot found Fs hFs out (by omega) as ⟨out1, new1, hout1, hrel⟩
  have hlen : new1.length = Fs.length := hrel.length_eq
  have hA := lengths_assemble P A L spot x hS Fcond Scond tcond hQ Fs hnd hF hT new1 hrel tot htot
  by_cases ht : tot = true
  · simp only [ht, ↓reduceIte]
    step with alloc.vec.Vec.push_spec out1 ({ spot, rejection := plan.reports.Rejection.Lengths, reason := plan.reports.Reason.Total, secondary := false } : plan.reports.Report) (by rw [hout1]; simp; omega)
      as ⟨out2, hout2⟩
    refine ⟨new1 ++ [totalReport spot], by rw [hout2, hout1]; simp [totalReport], ?_⟩
    have := hA
    simp only [ht, ↓reduceIte] at this
    exact this
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨new1, hout1, ?_⟩
    have := hA
    have ht' : tot = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ↓reduceIte, List.append_nil] at this
    exact this

end Lemma.Link
