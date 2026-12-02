module
public import Proofs.Reasons.TypingMeasureBase
public import Proofs.Plan.MeasuresOk9
public import Proofs.Plan.MeasuresOk8
public import Proofs.Plan.MeasuresOk7

/-! The loop of `measure_reasons` over the factors of a derived measure: some factor is of no measure
of the program, some factor has the exponent zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs Lemma.Link.Meas

namespace Lemma.Link

/-- The factor `jj` of the measure `m` is of no measure of the program. -/
def FactorOut (P : Program) (m jj : Nat) : Prop :=
  ∃ fs y, P.measures[m]? = some (.derived fs) ∧ fs[jj]? = some y ∧ ¬ y.1 < P.measures.length

/-- The factor `jj` of the measure `m` has the exponent zero. -/
def FactorZero (P : Program) (m jj : Nat) : Prop :=
  ∃ fs y, P.measures[m]? = some (.derived fs) ∧ fs[jj]? = some y ∧ y.2 = 0

theorem measure_loop_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (i : Usize) (oor0 zr0 : Bool) (j0 : Usize)
    (hj0 : j0.val ≤ fcount P i.val) :
    plan.typing_reasons.measure_reasons_loop rp.exprs rp.definitions rp.measures rp.root i
      oor0 zr0 j0 ⦃ r =>
      (r.1 = true ↔ oor0 = true ∨ ∃ jj, j0.val ≤ jj ∧ jj < fcount P i.val ∧ FactorOut P i.val jj) ∧
      (r.2 = true ↔ zr0 = true ∨ ∃ jj, j0.val ≤ jj ∧ jj < fcount P i.val ∧ FactorZero P i.val jj) ⦄ := by
  have hn : fcount P i.val ≤ Usize.max := by
    unfold fcount
    cases hm : P.measures[i.val]? with
    | none => simp
    | some pm =>
      cases pm with
      | own => simp
      | derived fs =>
        simp only
        have := meas_len h
        obtain ⟨md, hmd, hr⟩ := meas_get h hm
        cases md with
        | Own => exact absurd hr (by simp [MeasureDeclRep])
        | Derived v =>
          have := hr.length_eq
          have hv := v.property
          omega
  unfold plan.typing_reasons.measure_reasons_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Bool × Usize) => fcount P i.val - q.2.2.val)
    (inv := fun q => j0.val ≤ q.2.2.val ∧ q.2.2.val ≤ fcount P i.val ∧
      (q.1 = true ↔ oor0 = true ∨ ∃ jj, j0.val ≤ jj ∧ jj < q.2.2.val ∧ FactorOut P i.val jj) ∧
      (q.2.1 = true ↔ zr0 = true ∨ ∃ jj, j0.val ≤ jj ∧ jj < q.2.2.val ∧ FactorZero P i.val jj))
  · rintro ⟨oor, zr, j⟩ ⟨hj1, hj2, ho, hz⟩
    simp only at hj1 hj2 ho hz ⊢
    unfold plan.typing_reasons.measure_reasons_loop.body
    obtain ⟨c, hc1, hc2⟩ := spec_imp_exists (factor_count_spec h i)
    rw [hc1]
    simp only [bind_ok]
    by_cases hlt : j < c
    · have hjc : j.val < fcount P i.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step with factor_measure_spec h i j hjc as ⟨fm, fs, y, hfs, hfy, hf⟩
      have hlen : fm.val < P.measures.length ↔ fm < alloc.vec.Vec.len rp.measures := by
        have := meas_len h
        constructor <;> intro hh <;> scalar_tac
      have hFO : FactorOut P i.val j.val ↔ ¬ fm < alloc.vec.Vec.len rp.measures := by
        rw [← hlen, hf.1]
        constructor
        · rintro ⟨fs', y', hfs', hfy', hn⟩
          have := derived_inj hfs hfs'
          subst this
          rw [hfy] at hfy'
          have := Option.some.inj hfy'
          subst this
          exact hn
        · intro hn; exact ⟨fs, y, hfs, hfy, hn⟩
      have hFZ : ∀ z : I64, IntRep z y.2 → (FactorZero P i.val j.val ↔ z = 0#i64) := by
        intro z hz2
        constructor
        · rintro ⟨fs', y', hfs', hfy', hn⟩
          have := derived_inj hfs hfs'
          subst this
          rw [hfy] at hfy'
          have := Option.some.inj hfy'
          subst this
          apply IScalar.eq_of_val_eq
          rw [hz2.1, hn]; rfl
        · intro hn
          refine ⟨fs, y, hfs, hfy, ?_⟩
          rw [← hz2.1, hn]; rfl
      have hfin : ∀ (b1 b2 : Bool) (j1 : Usize), j1.val = j.val + 1 →
          (b1 = true ↔ oor = true ∨ FactorOut P i.val j.val) →
          (b2 = true ↔ zr = true ∨ FactorZero P i.val j.val) →
          j0.val ≤ j1.val ∧ j1.val ≤ fcount P i.val ∧
            (b1 = true ↔ oor0 = true ∨ ∃ jj, j0.val ≤ jj ∧ jj < j1.val ∧ FactorOut P i.val jj) ∧
            (b2 = true ↔ zr0 = true ∨ ∃ jj, j0.val ≤ jj ∧ jj < j1.val ∧ FactorZero P i.val jj) ∧
            fcount P i.val - j1.val < fcount P i.val - j.val := by
        intro b1 b2 j1 hj1' hb1 hb2
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hb1, ho, hj1']
          constructor
          · rintro ((h1 | ⟨jj, h1, h2, h3⟩) | h3)
            · exact Or.inl h1
            · exact Or.inr ⟨jj, h1, by omega, h3⟩
            · exact Or.inr ⟨j.val, hj1, by omega, h3⟩
          · rintro (h1 | ⟨jj, h1, h2, h3⟩)
            · exact Or.inl (Or.inl h1)
            · by_cases hh : jj = j.val
              · subst hh; exact Or.inr h3
              · exact Or.inl (Or.inr ⟨jj, h1, by omega, h3⟩)
        · rw [hb2, hz, hj1']
          constructor
          · rintro ((h1 | ⟨jj, h1, h2, h3⟩) | h3)
            · exact Or.inl h1
            · exact Or.inr ⟨jj, h1, by omega, h3⟩
            · exact Or.inr ⟨j.val, hj1, by omega, h3⟩
          · rintro (h1 | ⟨jj, h1, h2, h3⟩)
            · exact Or.inl (Or.inl h1)
            · by_cases hh : jj = j.val
              · subst hh; exact Or.inr h3
              · exact Or.inl (Or.inr ⟨jj, h1, by omega, h3⟩)
      have eoT : ∀ b : Bool, FactorOut P i.val j.val → (true = true ↔ b = true ∨ FactorOut P i.val j.val) :=
        fun _ hh => ⟨fun _ => Or.inr hh, fun _ => rfl⟩
      have eoF : ¬ FactorOut P i.val j.val → (oor = true ↔ oor = true ∨ FactorOut P i.val j.val) :=
        fun hh => ⟨Or.inl, fun h => h.elim id (fun h => absurd h hh)⟩
      by_cases hge : fm ≥ alloc.vec.Vec.len rp.measures
      · simp only [hge, ↓reduceIte, bind_ok]
        step with factor_exponent_spec h i j hjc as ⟨z, fs2, y2, hfs2, hfy2, hz2⟩
        have e1 := derived_inj hfs hfs2
        subst e1
        have hy2 : y = y2 := by rw [hfy] at hfy2; exact Option.some.inj hfy2
        subst hy2
        have hFO' : FactorOut P i.val j.val := hFO.mpr (by scalar_tac)
        by_cases hz0 : z = 0#i64
        · simp only [hz0, ↓reduceIte, bind_ok]
          step as ⟨j1, hj1'⟩
          have := hfin true true j1 hj1' (eoT oor hFO')
            ⟨fun _ => Or.inr ((hFZ z hz2).mpr hz0), fun _ => rfl⟩
          simpa using this
        · simp only [hz0, ↓reduceIte, bind_ok]
          step as ⟨j1, hj1'⟩
          have := hfin true zr j1 hj1' (eoT oor hFO')
            ⟨Or.inl, fun h => h.elim id (fun h => absurd ((hFZ z hz2).mp h) hz0)⟩
          simpa using this
      · simp only [hge, ↓reduceIte, bind_ok]
        step with factor_exponent_spec h i j hjc as ⟨z, fs2, y2, hfs2, hfy2, hz2⟩
        have e1 := derived_inj hfs hfs2
        subst e1
        have hy2 : y = y2 := by rw [hfy] at hfy2; exact Option.some.inj hfy2
        subst hy2
        have hFO' : ¬ FactorOut P i.val j.val := fun hh => (hFO.mp hh) (by scalar_tac)
        by_cases hz0 : z = 0#i64
        · simp only [hz0, ↓reduceIte, bind_ok]
          step as ⟨j1, hj1'⟩
          have := hfin oor true j1 hj1' (eoF hFO')
            ⟨fun _ => Or.inr ((hFZ z hz2).mpr hz0), fun _ => rfl⟩
          simpa using this
        · simp only [hz0, ↓reduceIte, bind_ok]
          step as ⟨j1, hj1'⟩
          have := hfin oor zr j1 hj1' (eoF hFO')
            ⟨Or.inl, fun h => h.elim id (fun h => absurd ((hFZ z hz2).mp h) hz0)⟩
          simpa using this
    · have hjc : ¬ j.val < fcount P i.val := by scalar_tac
      have hjeq : j.val = fcount P i.val := by omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨?_, ?_⟩
      · rw [ho]
        constructor
        · rintro (h1 | ⟨jj, h1, h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨jj, h1, by omega, h3⟩
        · rintro (h1 | ⟨jj, h1, h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨jj, h1, by omega, h3⟩
      · rw [hz]
        constructor
        · rintro (h1 | ⟨jj, h1, h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨jj, h1, by omega, h3⟩
        · rintro (h1 | ⟨jj, h1, h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨jj, h1, by omega, h3⟩
  · refine ⟨le_rfl, hj0, ?_, ?_⟩
    · constructor
      · intro hh; exact Or.inl hh
      · rintro (hh | ⟨jj, h1, h2, -⟩)
        · exact hh
        · simp only at h2; omega
    · constructor
      · intro hh; exact Or.inl hh
      · rintro (hh | ⟨jj, h1, h2, -⟩)
        · exact hh
        · simp only at h2; omega

end Lemma.Link
