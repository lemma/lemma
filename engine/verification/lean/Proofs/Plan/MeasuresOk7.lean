module
public import Proofs.Plan.MeasuresOk6
public import Proofs.Plan.MeasuresDimDecide

/-! Package PM-D: `measure_ok` is `Program.MeasureOk` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem factors_ok_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m : Usize) :
    plan.measures.factors_ok rp m ⦃ b => b = true ↔
      ∀ fs, P.measures[m.val]? = some (.derived fs) → ∀ z ∈ fs, z.1 < P.measures.length ∧ z.2 ≠ 0 ⦄ := by
  unfold plan.measures.factors_ok plan.measures.factors_ok_loop
  have hn : fcount P m.val ≤ Usize.max := by
    unfold fcount
    cases hm : P.measures[m.val]? with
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
  have hscan := scan_all_spec (n := fcount P m.val) hn
    (fun fl i => plan.measures.factors_ok_loop.body rp m fl i)
    (fun j => do
      let i1 ← plan.measures.factor_measure rp m j
      let ok2 ← if i1 < alloc.vec.Vec.len rp.measures then
          (do let i3 ← plan.measures.factor_exponent rp m j; ok (i3 != 0#i64))
        else ok false
      ok ok2)
    (P := fun j => ∃ fs y, P.measures[m.val]? = some (.derived fs) ∧ fs[j]? = some y ∧
      y.1 < P.measures.length ∧ y.2 ≠ 0) ?_ ?_ true 0#usize (by simp)
  · refine spec_mono hscan ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro hall fs hfs z hz
      obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
      have hjc : j < fcount P m.val := by simp [fcount, hfs, hj]
      obtain ⟨fs', y, hfs', hy, h1, h2⟩ := hall j (by simp) hjc
      have := derived_inj hfs hfs'
      subst this
      rw [List.getElem?_eq_getElem hj, hjz] at hy
      have := Option.some.inj hy
      subst this
      exact ⟨h1, h2⟩
    · intro hall j _ hj
      have hjc : ∃ fs, P.measures[m.val]? = some (.derived fs) := by
        unfold fcount at hj
        cases hm : P.measures[m.val]? with
        | none => simp [hm] at hj
        | some pm =>
          cases pm with
          | own => simp [hm] at hj
          | derived fs => exact ⟨fs, rfl⟩
      obtain ⟨fs, hfs⟩ := hjc
      have hjl : j < fs.length := by simpa [fcount, hfs] using hj
      refine ⟨fs, fs[j], hfs, List.getElem?_eq_getElem hjl, ?_⟩
      exact hall fs hfs _ (List.getElem_mem hjl)
  · intro fl i hi
    obtain ⟨c, hc1, hc2⟩ := spec_imp_exists (factor_count_spec h m)
    cases fl with
    | false => unfold plan.measures.factors_ok_loop.body; simp
    | true =>
      unfold plan.measures.factors_ok_loop.body
      simp only [↓reduceIte]
      rw [hc1]
      simp only [bind_ok]
      by_cases hlt : i.val < fcount P m.val
      · have : i < c := by scalar_tac
        simp only [this, hlt, ↓reduceIte, bind_ok, Std.bind_assoc]
      · have : ¬ i < c := by scalar_tac
        simp only [this, hlt, ↓reduceIte]
  · intro j hj
    step with factor_measure_spec h m j hj as ⟨fm, fs, y, hfs, hfy, hf⟩
    have hlen : fm.val < P.measures.length ↔ fm < alloc.vec.Vec.len rp.measures := by
      have := meas_len h
      constructor <;> intro hh <;> scalar_tac
    by_cases hfl : fm < alloc.vec.Vec.len rp.measures
    · simp only [hfl, ↓reduceIte]
      step with factor_exponent_spec h m j hj as ⟨z, fs2, y2, hfs2, hfy2, hz⟩
      have := derived_inj hfs hfs2
      subst this
      have hy2 : y = y2 := by rw [hfy] at hfy2; exact Option.some.inj hfy2
      subst hy2
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro hne
        refine ⟨fs, y, hfs, hfy, ?_, ?_⟩
        · rw [← hf.1]; exact hlen.mpr hfl
        · intro h0; apply hne; apply IScalar.eq_of_val_eq; rw [hz.1, h0]; rfl
      · rintro ⟨fs', y', hfs', hfy', -, h2⟩
        have e1 := derived_inj hfs hfs'
        subst e1
        rw [hfy] at hfy'
        have := Option.some.inj hfy'
        subst this
        intro hz0
        apply h2
        rw [← hz.1, hz0]; rfl
    · simp only [hfl, ↓reduceIte, bind_ok, spec_ok]
      constructor
      · intro hh; simp at hh
      · rintro ⟨fs', y', hfs', hfy', h1, -⟩
        have e1 := derived_inj hfs hfs'
        subst e1
        rw [hfy] at hfy'
        have := Option.some.inj hfy'
        subst this
        exact absurd (hlen.mp (by rw [hf.1]; exact h1)) hfl

end Lemma.Link.Meas
