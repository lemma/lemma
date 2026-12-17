module
public import Proofs.Math.UnitProductType
public import Proofs.Math.FitsOne
public import Proofs.TypeSound.Infra

/-! Local soundness of `unit`: the outcome of one unit is a violation or an amount of
the dimension of the factors. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FUnit

theorem violationOf_cases {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  by_cases hS : S = []
  · simp [hS] at h
  · simp only [hS, dite_false, Option.some.injEq] at h
    exact ⟨S, hS, h.symm⟩

theorem unitProduct_fits : ∀ (l : List (ℚ × Int)) (acc p : ℚ), Fits acc →
    unitProduct acc l = .ok p → Fits p
  | [], acc, p, h, hp => by
    simp only [unitProduct, Except.ok.injEq] at hp
    subst hp
    exact h
  | (s, k) :: rest, acc, p, h, hp => by
    unfold unitProduct at hp
    by_cases h1 : Fits (s ^ k)
    · by_cases h2 : Fits (acc * s ^ k)
      · simp only [h1, h2, ite_true] at hp
        exact unitProduct_fits rest _ p h2 hp
      · simp [h1, h2] at hp
    · simp [h1] at hp

theorem unitOut_cases {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value}
    {o : Outcome} (h : unitOut c Φ names exps dim vs = some o) :
    (∃ S h', o = .violation S h') ∨ ∃ v, o = .val v ∧ v.OfElem (.measure (.dimension dim)) := by
  unfold unitOut at h
  split at h
  · split at h
    · exact symbolicAmount_cases h
    · contradiction
  rename_i qs _
  have hq := h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
    cases hu : unitProduct 1 (qs.zip exps) with
    | error cause =>
      rw [hu] at hq
      simp only [Option.some.injEq] at hq
      subst hq
      exact Or.inl ⟨_, _, rfl⟩
    | ok p =>
      rw [hu] at hq
      simp only [Option.some.injEq] at hq
      subst hq
      exact Or.inr ⟨_, rfl, rfl, unitProduct_fits _ 1 p fits_one hu⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)

theorem violation_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} {n : Nat} {o : Outcome}
    (h : ∃ S h', o = .violation S h') : OutcomeTyFor mode P A Φ T n o := by
  obtain ⟨S, h', rfl⟩ := h
  trivial

end FUnit

open FUnit in
theorem soundFam_unit : SoundFamFor mode Fam.unit := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hl hocc hP hstep
  cases e with
  | unit fs =>
    cases hP with
    | @unit fs ss hne hf hss hi ht hone hd hw =>
      have hdim : c.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)) =
          c.prog.combDim (fs.map fun f => (f.2.1, f.2.2.2)) := by
        simp [Program.factorsDim, Program.combDim, Function.comp_def]
      cases hstep with
      | @unit _ _ os osS _ hg hs ho =>
        unfold strict at ho
        by_cases hv : (os ++ osS).all Outcome.IsVal = true
        · simp only [hv, ite_true] at ho
          obtain ⟨vs, -, hvs⟩ := Option.bind_eq_some_iff.mp ho
          rcases unitOut_cases hvs with h1 | ⟨p, hp', hfit⟩
          · exact violation_ty h1
          · subst hp'
            show ValTyFor mode _ _ _ _ _ _
            rw [hdim] at hfit
            exact ValTy.scalar hfit
        · simp only [hv, ite_false, Bool.false_eq_true] at ho
          exact violation_ty (violationOf_cases ho)
  | _ => exact hF.elim

end Lemma.Ir
