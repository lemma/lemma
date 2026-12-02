module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsTables

/-! `lengths_reasons::size_failures`: the paths where `Long.FailsAt` holds in the size of a unit. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem size_failures_spec (hFlag : FlagLengths) (s : Slice plan.occurrences.Application)
    (rows : Usize) (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hinp : PlanInputs rp ra P A) (hw : WfAnnotations ra) (hP : ProgramRep rp P)
    (hAnn : AnnRep ra P A) (hAll : AnnRepAll ra A) (hWf : WfProgram rp) (hRep : P.Representable)
    (hl : LengthsRep ⟨rp, ra, s, rows⟩ rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (frames : U128)
    (hF : frames.val = min (P.framesOf A N dl) planCap)
    (m : Usize) (ml : Nat) (hm : NatRep m ml) (u : Usize) (ul : Nat) (hu : NatRep u ul)
    (D : Definition) (hD : P.definitions[dl]? = some D) :
    plan.lengths_reasons.size_failures ⟨rp, ra, s, rows⟩ frames (d, m, u)
      (alloc.vec.Vec.new plan.lengths_reasons.Found) ⦃ r =>
      ∃ Fs : List (List Nat × Bool), List.Forall₂ LengthsFoundRep r.val Fs ∧ (Fs.map (·.1)).Nodup ∧
        Fs.length ≤ 4294967295 ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs) ↔
          ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            Long.FailsAt P A N dl r.size (A.size dl ml ul) ns) ∧
        (∀ ns, (ns, true) ∈ Fs ↔
          ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            Long.SecondaryAt P A N dl r.size (A.size dl ml ul) ns) ⦄ := by
  have hl0 := hl
  unfold plan.lengths_reasons.size_failures
  simp only []
  have ha1 : plan.size_ann ra d m u ⦃ a1 => ∀ t ∈ D.tables, t.measure = ml →
      (∃ r ∈ t.rows, r.name = ul) → AnnRefRep ra a1 (A.size dl ml ul) ⦄ := by
    by_cases hex : ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul
    · obtain ⟨t0, ht0, hm0, r0, hr0, hn0⟩ := hex
      have hmm : NatRep m t0.measure := by rw [hm0]; exact hm
      have huu : NatRep u r0.name := by rw [hn0]; exact hu
      refine spec_mono (PremSizeAnn_rep hAnn d m u dl D t0 r0 hd hD ht0 hr0 hmm huu) ?_
      intro a1 h t ht hmt _
      rw [hm0, hn0] at h
      exact h
    · refine spec_mono (PremSizeAnn_spec ra d m u) ?_
      intro a1 _ t ht hmt hr
      exact absurd ⟨t, ht, hmt, hr⟩ hex
  step with ha1 as ⟨a1, ha1'⟩
  step with size_tables_spec hFlag s rows rp ra P A N hinp hw hP hAll hWf hRep hl0 d dl hd frames hF m ml hm
    u ul hu a1 (A.size dl ml ul) D hD (fun t ht hmt ⟨r, hr, hn⟩ => ha1' t ht hmt r hr hn) (alloc.vec.Vec.new plan.lengths_reasons.Found) []
    (by simp [alloc.vec.Vec.new]) (by simp) (by simp) as ⟨found1, Fs, hFs, hnd, hAP, hF1, hT1⟩
  have hF2 : ∀ ns, (∃ b, (ns, b) ∈ Fs) ↔
      ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        Long.FailsAt P A N dl r.size (A.size dl ml ul) ns := by
    intro ns; rw [hF1 ns]; simp
  have hT2 : ∀ ns, (ns, true) ∈ Fs ↔
      ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        Long.SecondaryAt P A N dl r.size (A.size dl ml ul) ns := by
    intro ns; rw [hT1 ns]; simp
  refine ⟨Fs, hFs, hnd, ?_, hF2, hT2⟩
  · by_cases hex : ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul
    · obtain ⟨t0, ht0, hm0, r0, hr0, hn0⟩ := hex
      have hmm : NatRep m t0.measure := by rw [hm0]; exact hm
      have huu : NatRep u r0.name := by rw [hn0]; exact hu
      have hxa : AnnRefRep ra a1 (A.size dl ml ul) := ha1' t0 ht0 hm0 r0 hr0 hn0
      have hS := annSize_ref_le hw hxa
      have hc := annPath_card (annSize (A.size dl ml ul)) (A.size dl ml ul) (Nat.le_refl _)
        (Fs.map (·.1)) hnd hAP
      rw [List.length_map] at hc
      omega
    · have : Fs = [] := by
        cases Fs with
        | nil => rfl
        | cons p Fs' =>
          exfalso
          obtain ⟨t, ht, hmt, r, hr, hn, -⟩ := (hF2 p.1).mp ⟨p.2, List.mem_cons_self⟩
          exact hex ⟨t, ht, hmt, r, hr, hn⟩
      rw [this]; simp

end Lemma.Link
