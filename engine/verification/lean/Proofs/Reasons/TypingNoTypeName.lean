module
public import Proofs.Reasons.TypingNoTypeStep
public import Proofs.Plan.ScopeNames
public import Proofs.Plan.ScopeLoops

/-! `name_used` of `engine/src/core/plan/typing_reasons.rs` against `Program.NameUsed`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The parts of an expression with evidence that fits it have evidence that fits them. -/
theorem parts_fit {a : Ann} {e : Expr} (hf : Ann.Fits a e) (hs : a.size < nameLimit) :
    ∀ e' ∈ e.parts, scopeA_FitE e' := by
  intro e' he'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
  obtain ⟨a', ha', hfa⟩ := Lemma.Ir.Typing.fits_part hf hi
  exact ⟨a', hfa, by have := part_size_lt ha'; omega⟩

/-- A node that is no application is read by `name_used` as by `name_ok`. -/
theorem name_used_nonapply (rp : ir.program.Program) (d : Usize) (s : Slice ir.syntax.Ty)
    (n : ir.program.Node) (h : ∀ f nn args, n ≠ ir.program.Node.Apply f nn args) :
    plan.typing_reasons.name_used rp d s n = (do
      let v ← plan.typing_reasons.copy_binders s
      plan.scope.name_ok rp { definition := d, binders := v } n) := by
  cases n <;> first | rfl | exact absurd rfl (h _ _ _)

theorem apply_iff {nodes : List ir.program.Node} {i : Nat} {e : Expr} {n : ir.program.Node}
    (hE : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    (∃ f nn args, n = ir.program.Node.Apply f nn args) ↔ ∃ f u a, e = Expr.apply f u a := by
  cases hE <;> simp_all <;> subst_vars <;> simp

theorem nameUsed_nonapply (P : Program) (Γ : Scope) (e : Expr) (h : ∀ f u a, e ≠ Expr.apply f u a) :
    P.NameUsed Γ e = P.NameOk Γ e := by
  cases e <;> first | rfl | exact absurd rfl (h _ _ _)

/-- `name_used` decides `Program.NameUsed`. -/
theorem name_used_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A) {d : Usize} {dl : Nat} (hd : NatRep d dl)
    {s : Slice ir.syntax.Ty} {Γ : Scope} (hwf : Scope.WF P Γ) (hdef : Γ.definition = dl)
    (hs : List.Forall₂ TyRep s.val Γ.binders) (hbl : Γ.binders.length < nameLimit) {i : Nat}
    {e : Expr} (hE : ExprRep rp.exprs.nodes.val i e) {n : ir.program.Node}
    (hn : rp.exprs.nodes.val[i]? = some n) (hfit : ∀ e' ∈ e.parts, scopeA_FitE e') :
    Spec' (plan.typing_reasons.name_used rp d s n) (fun r => r = true ↔ P.NameUsed Γ e) := by
  have hcl := (tyDec_tmNeeds hI.2.2.2.2.1.1).types.cloneTy
  by_cases hA : ∃ f nn args, n = ir.program.Node.Apply f nn args
  · obtain ⟨f, nn, args, rfl⟩ := hA
    have hP := hI.1
    have hlen := hP.1.length_eq
    cases hE with
    | @apply _ f' _ args' fl _ ars h' hd' hn' ha =>
      rw [h'] at hn
      cases hn
      unfold plan.typing_reasons.name_used
      by_cases hlt : f < alloc.vec.Vec.len rp.definitions
      · simp only [hlt, ↓reduceIte]
        have hfl : f.val < rp.definitions.val.length := by simpa [UScalar.lt_equiv] using hlt
        have hag := scopeA_arguments_given hP f hfl (alloc.vec.Vec.deref args) ars
          (by simpa [alloc.vec.Vec.deref] using ha)
        refine Spec'.of_spec (spec_mono hag ?_)
        intro r hr
        rw [hr]
        have hfd : f.val = fl := hd'.1
        have hflP : fl < P.definitions.length := by omega
        simp only [Program.NameUsed]
        rw [hfd]
        constructor
        · intro hall
          refine ⟨hflP, fun a ha' => ?_⟩
          obtain ⟨m, hm, hg⟩ := hall a ha'
          simp [hm, hg]
        · rintro ⟨-, hall⟩ a ha'
          have := hall a ha'
          cases hq : (P.definitions[fl]?).bind (·.member a.1) with
          | none => simp [hq] at this
          | some m => simp [hq] at this; exact ⟨m, rfl, this⟩
      · simp only [hlt, ↓reduceIte]
        refine Spec'.of_ok ?_
        have hfd : f.val = fl := hd'.1
        simp only [Program.NameUsed]
        have : ¬ fl < P.definitions.length := by
          rw [← hfd, ← hlen]; simpa [UScalar.lt_equiv] using hlt
        simp [this]
    | _ => simp_all
  · have h1 : ∀ f nn args, n ≠ ir.program.Node.Apply f nn args := fun f nn args h => hA ⟨f, nn, args, h⟩
    have h2 : ∀ f u a, e ≠ Expr.apply f u a := fun f u a h => hA ((apply_iff hE hn).mpr ⟨f, u, a, h⟩)
    rw [name_used_nonapply rp d s n h1, nameUsed_nonapply P Γ e h2]
    refine Spec'.bind (copy_binders_spec hcl s Γ.binders hs) ?_
    intro v hv
    have env : scopeA_Env rp ra P A { definition := d, binders := v } Γ :=
      ⟨hI, hwf, scopeRep_of hd hdef hv, hbl⟩
    exact Spec'.of_spec (scopeA_name_ok tyDec_leastType env hE hn hfit)

end Lemma.Link
