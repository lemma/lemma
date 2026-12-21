module
public import Proofs.Plan.TypingBinder
public import Proofs.Plan.PremisesInstance
public import Proofs.Reasons.RankingBody
public import Proofs.Reasons.TypingNoTypeExpand

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open SC.DiscoveryWriter

/-- A factor of a unit whose instance has no least type that is an instance or a row. -/
def NoInst (P : Program) (Γ : Scope) (f : Expr × Nat × Nat × Int) : Prop :=
  ¬ ∃ s, ∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some s

theorem factor_check {P : Program} {Γ : Scope} {f : Expr × Nat × Nat × Int}
    (o : Option ir.syntax.Ty)
    (typed : match o with
      | none => ∀ T, ¬ Typed P Γ f.1 T
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ f.1 T) :
    ∃ instances, plan.ranking.instance_set o = ok instances ∧
      (instances.isNone = true ↔ NoInst P Γ f) := by
  cases o with
  | none =>
    refine ⟨none,rfl,?_⟩
    simp only [Option.isNone_none,true_iff]
    rintro ⟨s,E,h,-⟩
    exact typed _ h.1
  | some t =>
    obtain ⟨T,rep,least⟩ := typed
    have hw := rkP_unit_witness (K := fun _ => True) least
    obtain ⟨instances,read,fits⟩ := spec_imp_exists
      (rk_instance_set (some t) (some T) (Or.inr ⟨t,T,rfl,rfl,rep⟩))
    refine ⟨_,read,?_⟩
    cases instances with
    | none =>
      simp only [Option.isNone_none,true_iff]
      rintro ⟨s,hs⟩
      obtain ⟨s1,hs1,-⟩ := hw.mp ⟨s,hs,trivial⟩
      simp [hs1] at fits
    | some v =>
      obtain ⟨S,hS,-⟩ := fits
      simp only [Option.isNone_some,Bool.false_eq_true,false_iff,NoInst,not_not]
      obtain ⟨s,hs,-⟩ := hw.mpr ⟨S,by simpa using hS,trivial⟩
      exact ⟨s,hs⟩

end Lemma.Link
