module
public import Proofs.Plan.ScopeResolves4
public import Proofs.Plan.ScopeFitsB
public import Proofs.Plan.TypingNarrowSub
public import Proofs.Plan.TypesClone

/-! The decisions of the scope premises: `Decide.fits`, `Decide.resolves`, `Decide.scopeOk` and
`Decide.namesDistinct`.

`Decide.namesDistinct` is proven as it is stated. The other three walk the tree of an expression
that the table of the program holds as a graph: they push every node of the tree, and the tree
may have more nodes than a `Vec` of the Rust holds (`Usize.max`), while the Lean `Vec.push` fails
there. They are proven for the expressions whose tree has fewer nodes (`scopeA_Bounded`), which the
statements of `Link/Plan.lean` do not say. `resolves` and `scope_ok` use the least type of an
expression (`Decide.leastType`, `scopeA_TypedWF`) and the clones of types (`TypesCloneTy`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_cnt_of_fits {x : Ann} {e : Expr} (h : Ann.Fits x e) : scopeA_Cnt e x.size := by
  induction h with
  | @node a e hl h ih =>
    rw [Lemma.Ir.Typing.Ann.size_eq]
    have := scopeA_Cnt.mk (e := e) (ns := a.parts.map Ann.size) (by simp [hl])
      (fun i h1 h2 => by
        have hi : i < a.parts.length := by simp at h2; exact h2
        have := ih (a.parts[i], e.parts[i]) (by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp; omega, by simp⟩)
        simpa using this)
    exact this

theorem scopeA_typedWF : scopeA_TypedWF :=
  fun _ _ _ _ hΓ h => Lemma.Ir.Typing.Typed.wf h hΓ

theorem scopeA_scope_ok_decides (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sealed : Slice Bool) (hS : SealedRep sealed.val P A)
    (d expr : Usize) (a : plan.AnnRef)
    (occs : Slice plan.occurrences.Occurrence) (dl : Nat) (e : Expr) (x : Ann)
    (hHE : P.HasExpr e) (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e)
    (hX : AnnRefRep ra a x)
    (hF : List.Forall₂ (OccurrenceRep rp ra) occs.val (Expr.occ x e)) :
    Decides (plan.scope.scope_ok rp ra sealed d expr a occs) (P.ScopeOk A dl e x) := by
  have hmax := nodeLimit_room
  have hsz := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hX
  unfold plan.scope.scope_ok
  obtain ⟨bf, hbf, hfiff⟩ := Decide.fits_proof rp ra P A expr a e x hin hHE hE hX
  rw [hbf]
  simp only [bind_ok]
  cases bf with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd (hfiff.mpr h.1) (by simp)
  | true =>
    simp only [ite_true]
    have hfit : Ann.Fits x e := hfiff.mp rfl
    obtain ⟨br, hbr, hriff⟩ := scopeA_resolves hL scopeA_typedWF TypesCloneTy_proof hin d expr dl e
      hd hE x.size (scopeA_cnt_of_fits hfit) (by omega) (by have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega)
    rw [hbr]
    simp only [bind_ok]
    cases br with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd (hriff.mpr h.2.1) (by simp)
    | true =>
      simp only [ite_true]
      have hres : P.Resolves ⟨dl, []⟩ e := hriff.mp rfl
      have hl := scopeA_scope_ok_loop hin.1 sealed hS occs _ hF
      obtain ⟨b, hb', hbiff⟩ := Lemma.Proofs.spec_imp_exists hl
      refine ⟨b, hb', ?_⟩
      rw [hbiff]
      constructor
      · intro h; exact ⟨hfit, hres, h⟩
      · intro h; exact h.2.2

/-- `Decide.namesDistinct`, as it is stated. -/
theorem Decide.namesDistinct_proof : Decide.namesDistinct := by
  intro rp ra P A occs dl D _ _ hF
  exact scopeA_names_distinct occs dl D hF

/-- `Decide.resolves`, from the least type. -/
theorem Decide.resolves_proof_of (hL : Decide.leastType) : Decide.resolves := by
  intro rp ra P A d expr a dl e x hin hd _ hE hX hfit
  have hmax := nodeLimit_room
  have hsz := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hX
  exact scopeA_resolves hL scopeA_typedWF TypesCloneTy_proof hin d expr dl e hd hE x.size
    (scopeA_cnt_of_fits hfit) (by omega) (by have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega)

/-- `Decide.scopeOk`, from the least type. -/
theorem Decide.scopeOk_proof_of (hL : Decide.leastType) : Decide.scopeOk := by
  intro rp ra P A sealed d expr a occs dl e x hin hS hHE hd _ hE hX hF
  exact scopeA_scope_ok_decides hL hin sealed hS d expr a occs dl e x hHE hd hE hX hF

end Lemma.Link
