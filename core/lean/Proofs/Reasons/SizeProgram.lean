module
public import Proofs.Reasons.SizeTot

/-! The loop over the definitions of `program_reports`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

/-- The reasons of the first `k` definitions. -/
def QDefs (P : Program) (A : Annotations) (paths : Prop) (k : Nat) : Reason → Prop :=
  fun c => ∃ d, d < k ∧ QDef P A paths d c

theorem program_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A) (paths : Bool)
    (Qt : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QDefs P A (paths = true) P.definitions.length c → Qt c) :
    plan.size_reasons.program_reports_loop rp.exprs rp.definitions rp.measures rp.root ra out
      paths 0#usize ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new
          (QDefs P A (paths = true) P.definitions.length) ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  unfold plan.size_reasons.program_reports_loop plan.size_reasons.program_reports_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧ ∃ new, q.1.val = out.val ++ new ∧
      ReasonsAre plan.reports.Rejection.Size new (QDefs P A (paths = true) q.2.val))
  · rintro ⟨q, d⟩ ⟨hd, new, hq, hnew⟩
    simp only at hd hq hnew ⊢
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < P.definitions.length := by
        have : d.val < (alloc.vec.Vec.len rp.definitions).val := hlt
        rw [alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length, hpl] at this
        omega
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D := ⟨P.definitions[d.val], by simp [hd']⟩
      have hdn : NatRep d d.val := ⟨rfl, by unfold nameLimit at hnd ⊢; omega⟩
      have hsub : ∀ c, QDefs P A (paths = true) d.val c → Qt c := fun c ⟨d', hd'', h⟩ =>
        hQt c ⟨d', by omega, h⟩
      have hsubd : ∀ c, QDef P A (paths = true) d.val c → Qt c := fun c h =>
        hQt c ⟨d.val, hd', h⟩
      have hcap1 := hcap.after hnew hsub
      have hql : q.val.length = out.val.length + new.length := by rw [hq]; simp
      have hdisj : ∀ c, QDef P A (paths = true) d.val c → ¬ QDefs P A (paths = true) d.val c :=
        fun c h ⟨d', hd'', h'⟩ => by
          have := qdef_unique P A _ _ _ _ c h h'
          omega
      step with definition_reports_spec rp ra P A hin' d d.val D hdn hD paths
        (fun c => Qt c ∧ ¬ QDefs P A (paths = true) d.val c) q (by rw [hql]; exact hcap1)
        (fun c h => ⟨hsubd c h, hdisj c h⟩) as ⟨out1, new1, hout1, hnew1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ⟨new ++ new1, by rw [hout1, hq]; simp, ?_⟩, by omega⟩
      rw [hd1]
      have happ := hnew.append hnew1 (fun c h h' => hdisj c h' h)
      refine happ.congr (fun c => ?_)
      constructor
      · rintro (⟨d', hd'', h⟩ | h)
        · exact ⟨d', by omega, h⟩
        · exact ⟨d.val, by omega, h⟩
      · rintro ⟨d', hd'', h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd'' with h' | h'
        · exact Or.inl ⟨d', h', h⟩
        · subst h'; exact Or.inr h
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hdl : d.val = P.definitions.length := by
        have : ¬ d.val < (alloc.vec.Vec.len rp.definitions).val := fun h => hlt h
        rw [alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length, hpl] at this
        omega
      rw [hdl] at hnew
      exact ⟨new, hq, hnew⟩
  · exact ⟨by simp, [], by simp, (ReasonsAre.nil _).congr (fun c => ⟨False.elim, fun ⟨i, hi, _⟩ => by simp at hi⟩)⟩

end Lemma.Link.RS
