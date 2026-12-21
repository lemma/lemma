module
public import Proofs.Plan.MeasuresOk9

/-! The decision `measure_ok` (`Decide.measureOk`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir SC.DiscoveryWriter

theorem measure_ok_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Fits) (i : Usize) :
    Classifies (fun inst state => plan.measures.try_measure_ok inst state rp i) (P.MeasureOk i.val) false := by
  obtain ⟨hp, hn, hC⟩ := rep_parts hP
  unfold plan.measures.try_measure_ok
  have hlen : (alloc.vec.Vec.len rp.measures).val = P.measures.length := by
    have := meas_len h; simpa using this
  by_cases hge : i ≥ alloc.vec.Vec.len rp.measures
  · simp only [hge, ↓reduceIte]
    have hnone : P.measures[i.val]? = none := by
      rw [List.getElem?_eq_none_iff]; scalar_tac
    refine ⟨true,Checks.pure _,?_⟩
    refine iff_of_true rfl ?_
    unfold Program.MeasureOk
    rw [hnone]
    exact ⟨by intro fs hh; simp at hh, by intro hh; simp at hh⟩
  · simp only [hge, ↓reduceIte]
    have hlt : i.val < P.measures.length := by scalar_tac
    obtain ⟨bo,own,hbo⟩ := spec_imp_exists (is_own_spec h i)
    simp only [own,bind_ok]
    by_cases hbot : bo = true
    · simp only [hbot, ↓reduceIte]
      have hown := hbo.mp hbot
      obtain ⟨b,checked,hb⟩ := linked_proof h hP i
      refine ⟨b,checked,?_⟩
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
        obtain ⟨bf,factors,hbf⟩ := spec_imp_exists (factors_ok_proof h i)
        simp only [factors,bind_ok]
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
          obtain ⟨ids,bm,walk,post⟩ := reachable_spec h hp hn i hlt false
          have hbm := post.returns
          cases bm with
          | true =>
            refine ⟨false,walk.thenCall (Checks.pure false) ?_ ?_,?_⟩
            · intro M inst state mid call
              simp [call,core.result.Result.Insts.CoreOpsTry.branch]
            · intro M inst state reason mid call
              simp [call,core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
            rw [hMO]
            exact ⟨by simp,fun valid => absurd (hbm.mp rfl) valid.2.1⟩
          | false =>
            have hnm : ¬ Relation.TransGen P.MadeOf i.val i.val :=
              fun hh => Bool.false_ne_true (hbm.mpr hh)
            obtain ⟨w,allocated,hw,meaning⟩ := dimension_from_proof h hp hC i ids post.start
              post.distinct (post.closed (.inr rfl))
            obtain ⟨bd,dim,hbd⟩ := spec_imp_exists (dimension_ok_spec hp i w hw meaning)
            have verdict : LocalRead (fun inst state => do
                let (res,st) ← plan.measures.dimension_from inst.premisesTableBufferSelfVecPairUsizeWideInst inst.MeasureBufferInst state rp i ids
                let cf ← core.result.Result.Insts.CoreOpsTry.branch res
                match cf with
                | .Continue val =>
                  let okDim ← plan.measures.dimension_ok val
                  ok (.Ok okDim,st)
                | .Break reason =>
                  let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Bool (core.convert.FromSame eval.storage.Stop) reason
                  ok (r,st)) bd := by
              refine allocated.thenCall (Checks.pure bd) ?_ ?_
              · intro M inst state mid call
                simp [call,core.result.Result.Insts.CoreOpsTry.branch,dim]
              · intro M inst state reason mid call
                simp [call,core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
            refine ⟨bd,walk.thenCall verdict ?_ ?_,?_⟩
            · intro M inst state mid call
              simp only [call,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,
                Bool.false_eq_true,↓reduceIte]
              rfl
            · intro M inst state reason mid call
              simp [call,core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
            rw [hMO]
            exact ⟨fun hh => ⟨hfo,hnm,hbd.mp hh⟩,fun valid => hbd.mpr valid.2.2⟩
        · simp only [hbft, Bool.false_eq_true, ↓reduceIte]
          refine ⟨false,Checks.pure _,?_⟩
          rw [hMO]
          constructor
          · intro hh; simp at hh
          · rintro ⟨h1, -⟩
            exact absurd (hbf.mpr (fun fs' hh => by have := derived_inj hpm hh; subst this; exact h1)) hbft

end Lemma.Link.Meas
