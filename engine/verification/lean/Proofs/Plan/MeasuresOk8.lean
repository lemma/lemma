module
public import Proofs.Plan.MeasuresOk9

/-! Package PM-D: the decision `measure_ok` (`Decide.measureOk`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem measure_ok_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) (i : Usize) (hi : i.val < nameLimit) :
    plan.measures.measure_ok rp i ⦃ b => b = true ↔ P.MeasureOk i.val ⦄ := by
  obtain ⟨hp, hn, hC⟩ := rep_parts hP
  unfold plan.measures.measure_ok
  have hlen : (alloc.vec.Vec.len rp.measures).val = P.measures.length := by
    have := meas_len h; simpa using this
  by_cases hge : i ≥ alloc.vec.Vec.len rp.measures
  · simp only [hge, ↓reduceIte, spec_ok]
    have hnone : P.measures[i.val]? = none := by
      rw [List.getElem?_eq_none_iff]; scalar_tac
    refine iff_of_true trivial ?_
    unfold Program.MeasureOk
    rw [hnone]
    exact ⟨by intro fs hh; simp at hh, by intro hh; simp at hh⟩
  · simp only [hge, ↓reduceIte]
    have hlt : i.val < P.measures.length := by scalar_tac
    step with is_own_spec h i as ⟨bo, hbo⟩
    by_cases hbot : bo = true
    · simp only [hbot, ↓reduceIte]
      have hown := hbo.mp hbot
      refine spec_mono (linked_proof h i) ?_
      intro b hb
      rw [hb]
      unfold Program.MeasureOk
      rw [hown]
      constructor
      · intro hl; exact ⟨by intro fs hh; simp at hh, fun _ => hl⟩
      · rintro ⟨-, h2⟩; exact h2 rfl
    · simp only [hbot, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pm, hpm⟩ : ∃ pm, P.measures[i.val]? = some pm := ⟨_, List.getElem?_eq_getElem hlt⟩
      cases pm with
      | own => exact absurd (hbo.mpr hpm) hbot
      | derived fs =>
        step with factors_ok_proof h i as ⟨bf, hbf⟩
        have hMO : P.MeasureOk i.val ↔ (∀ z ∈ fs, z.1 < P.measures.length ∧ z.2 ≠ 0) ∧
            ¬ Relation.TransGen P.MadeOf i.val i.val ∧
            (P.dim i.val ≠ 0 ∧ ∀ m, ((P.dim i.val) m).natAbs ≤ 1024) := by
          unfold Program.MeasureOk
          rw [hpm]
          constructor
          · rintro ⟨h1, -⟩
            exact h1 fs rfl
          · rintro h1
            exact ⟨by intro fs' hh; have := MeasureDecl.derived.inj (Option.some.inj hh); subst this; exact h1,
              by intro hh; simp at hh⟩
        by_cases hbft : bf = true
        · simp only [hbft, ↓reduceIte]
          have hfo := hbf.mp hbft fs hpm
          step with made_of_itself_proof h hp i hi as ⟨bm, hbm⟩
          by_cases hbmt : bm = true
          · simp only [hbmt, ↓reduceIte, spec_ok]
            rw [hMO]
            constructor
            · intro hh; simp at hh
            · rintro ⟨-, h2, -⟩; exact absurd (hbm.mp hbmt) h2
          · simp only [hbmt, Bool.false_eq_true, ↓reduceIte]
            have hnm : ¬ Relation.TransGen P.MadeOf i.val i.val := fun hh => hbmt (hbm.mpr hh)
            step with dimension_ok_spec h hP i as ⟨bd, hbd⟩
            rw [hMO]
            constructor
            · intro hh
              exact ⟨hfo, hnm, hbd.mp hh⟩
            · rintro ⟨-, -, hd⟩
              exact hbd.mpr hd
        · simp only [hbft, Bool.false_eq_true, ↓reduceIte, spec_ok]
          rw [hMO]
          constructor
          · intro hh; simp at hh
          · rintro ⟨h1, -⟩
            exact absurd (hbf.mpr (fun fs' hh => by have := derived_inj hpm hh; subst this; exact h1)) hbft

end Lemma.Link.Meas
