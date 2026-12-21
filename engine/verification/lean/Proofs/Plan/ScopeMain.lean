module
public import Proofs.Plan.ScopeShape
public import Proofs.Plan.ScopeResolves4
public import Proofs.Plan.TypingNarrowSub
public import Proofs.Plan.TypesClone

/-! Shape agreement uses the paired occurrences of the expression and its evidence.
Once the evidence fits, its size bounds the name resolution walk. -/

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

open SC.DiscoveryWriter

theorem Classifies.direct {run : ReadCall Bool} {p : Prop} (proof : Classifies run p) :
    DirectDecision (run SC.directReports ()) p := by
  obtain ⟨b,checked,ok⟩ := proof
  exact ⟨b,checked.1,ok⟩

theorem scopeA_scope_ok_decides {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp))) (sealed : Slice Bool) (hS : SealedRep sealed.val P A)
    (d expr : Usize) (a : plan.AnnRef)
    (occs : Slice plan.occurrences.Occurrence) (dl : Nat) (e : Expr) (x : Ann)
    (hHE : P.HasExpr e) (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e)
    (hX : AnnRefRep ra a x)
    (hF : List.Forall₂ (OccurrenceRep rp ra) occs.val (Expr.occ x e)) :
    Classifies (fun inst state => plan.scope.scope_ok inst state members rp ra sealed (d, expr) occs) (P.ScopeOk A dl e x) := by
  have hmax := nodeLimit_room
  have hsz := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hX
  obtain ⟨bf,hbf,hfiff⟩ := occurrences_fit_spec hin hHE occs hF
  cases bf with
  | false =>
    refine ⟨false,Checks.constant _ ?_,?_⟩
    · intro M inst state
      simp [plan.scope.scope_ok,hbf,uncurry]
    · exact ⟨fun h => (nomatch h),fun h => hfiff.mpr h.1⟩
  | true =>
    have hfit : Ann.Fits x e := hfiff.mp rfl
    obtain ⟨br,hbr,hriff⟩ := scopeA_resolves scopeA_typedWF hin hidx d expr dl e
      hd hE x.size (scopeA_cnt_of_fits hfit) (by omega) (by omega)
    cases br with
    | false =>
      refine ⟨false,hbr.thenCall (Checks.pure _) ?_ ?_,?_⟩
      · intro M inst state mid h
        simp [plan.scope.scope_ok,hbf,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid h
        simp [plan.scope.scope_ok,hbf,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · exact ⟨fun h => (nomatch h),fun h => hriff.mpr h.2.1⟩
    | true =>
      have hres : P.Resolves ⟨dl, []⟩ e := hriff.mp rfl
      obtain ⟨b,hb,hbiff⟩ := spec_imp_exists (scopeA_scope_ok_loop hin.1 sealed hS occs _ hF)
      refine ⟨b,hbr.thenCall (Checks.pure _) ?_ ?_,?_⟩
      · intro M inst state mid h
        simp [plan.scope.scope_ok,hbf,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hb]
      · intro M inst state reason mid h
        simp [plan.scope.scope_ok,hbf,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rw [hbiff]
        exact ⟨fun h => ⟨hfit,hres,h⟩,fun h => h.2.2⟩

theorem Decide.resolves_proof : Decide.resolves := by
  intro rp ra P A members d expr a dl e x hin hidx hd _ hE hX hfit
  have hmax := nodeLimit_room
  have hsz := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hX
  exact (scopeA_resolves scopeA_typedWF hin hidx d expr dl e hd hE x.size
    (scopeA_cnt_of_fits hfit) (by omega) (by omega)).direct

theorem Decide.scopeOk_proof : Decide.scopeOk := by
  intro rp ra P A members sealed d expr a occs dl e x hin hidx hS hHE hd _ hE hX hF
  exact (scopeA_scope_ok_decides hin hidx sealed hS d expr a occs dl e x hHE hd hE hX hF).direct

end Lemma.Link
