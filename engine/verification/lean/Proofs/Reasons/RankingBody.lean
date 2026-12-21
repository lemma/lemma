module
public import Proofs.Plan.TypingBinder
public import Proofs.Plan.PremisesInstance
public import Proofs.Reasons.RankingChecks
public import Proofs.Reasons.TypingNoTypeExpand

/-! `unsupported` and `keyed_unsupported` of `engine/src/core/plan/ranking_reasons.rs` against
`Ranked.Unsupported`: the typer decides a typing that a rule of the ranking asks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

/-- The disjunct of `Ranked.Unsupported` for a list operator. -/
def BodyUnsupp (P : Program) (Γ : Scope) (e : Expr) : Prop :=
  ∃ l b, e.bodyOp? = some (l, b) ∧ ¬ ∃ E T₀, Typed P Γ l (.list E) ∧
    Typed P (Γ.push (.elem E)) b T₀

/-- For a form with no rule of its own among the typed ones, `Ranked.Unsupported` is that of its body. -/
theorem unsupported_generic {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    (h1 : ∀ x l s T, e ≠ .project x l s T) (h2 : ∀ fs, e ≠ .unit fs)
    (h3 : ∀ x, e ≠ .unique x ∧ e ≠ .index x) :
    Ranked.Unsupported P A Γ e a ↔ BodyUnsupp P Γ e := by
  unfold Ranked.Unsupported BodyUnsupp
  constructor
  · rintro (⟨x, l, s, T, rfl, -⟩ | ⟨fs, rfl, -⟩ | h | ⟨x, h, -⟩)
    · exact absurd rfl (h1 _ _ _ _)
    · exact absurd rfl (h2 _)
    · exact h
    · rcases h with rfl | rfl
      · exact absurd rfl (h3 _).1
      · exact absurd rfl (h3 _).2
  · intro h
    exact Or.inr (Or.inr (Or.inl h))

open SC.DiscoveryWriter

/-- The least type of an operand with a list element and the body typed in its scope. -/
theorem rr_unsupported_arm {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {item : plan.ranking.Item} {Γ : Scope} {e : Expr} {a : Ann}
    (hS : ScopeRep item.scope Γ) (hΓ : Scope.WF P Γ) (hfit : Ann.Fits a e)
    (hbl : Γ.binders.length + a.size < nodeLimit)
    (o : Option (Usize × Usize)) :
    (match o, e.bodyOp? with
      | none, none => True
      | some (x, y), some (l, b) => ExprRep rp.exprs.nodes.val x.val l ∧ ExprRep rp.exprs.nodes.val y.val b
      | _, _ => False) →
    Classifies (fun inst state =>
      match o with
      | none => ok (.Ok false,state)
      | some p => do
        let (l,b) := p
        let (r,s) ← inst.infer state members rp item.scope none l
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let part ← plan.ranking.list_element val
          match part with
          | none => ok (.Ok true,s)
          | some elem =>
            let (r,t) ← inst.infer s members rp item.scope (some (.Elem elem)) b
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue ty => ok (.Ok (core.option.Option.is_none ty),t)
            | core.ops.control_flow.ControlFlow.Break err =>
              let res ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Bool (core.convert.FromSame eval.storage.Stop) err
              ok (res,t)
        | core.ops.control_flow.ControlFlow.Break err =>
          let res ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame eval.storage.Stop) err
          ok (res,s)) (BodyUnsupp P Γ e) := by
  intro hm
  have hbig := nodeLimit_room.1
  cases o with
  | none =>
    have hb : e.bodyOp? = none := by
      cases h : e.bodyOp? with
      | none => rfl
      | some q => rw [h] at hm; exact hm.elim
    exact ⟨_,Checks.pure false,by simp [BodyUnsupp,hb]⟩
  | some q =>
    obtain ⟨x, y⟩ := q
    obtain ⟨l, b, hb, hxl, hyb⟩ : ∃ l b, e.bodyOp? = some (l, b) ∧
        ExprRep rp.exprs.nodes.val x.val l ∧ ExprRep rp.exprs.nodes.val y.val b := by
      cases h : e.bodyOp? with
      | none => rw [h] at hm; exact hm.elim
      | some q =>
        obtain ⟨l, b⟩ := q
        rw [h] at hm
        exact ⟨l, b, rfl, hm⟩
    have hel : e.parts = [l, b] := Lemma.Ir.Expr.parts_of_bodyOp hb
    obtain ⟨hlen, -⟩ := Lemma.Ir.fits_parts hfit
    obtain ⟨a0, a1, hxa⟩ := List.length_eq_two.mp (hlen.trans (by rw [hel]; rfl))
    have hpa0 : a.parts[0]? = some a0 := by rw [hxa]; rfl
    have hpa1 : a.parts[1]? = some a1 := by rw [hxa]; rfl
    have hpe0 : e.parts[0]? = some l := by rw [hel]; rfl
    have hpe1 : e.parts[1]? = some b := by rw [hel]; rfl
    have hs0 := rk_child_size_le (List.mem_of_getElem? hpa0)
    have hs1 := rk_child_size_le (List.mem_of_getElem? hpa1)
    have hf0 := rk_fits_part hfit hpe0 hpa0
    have hf1 := rk_fits_part hfit hpe1 hpa1
    obtain ⟨operand,call,writes,typed⟩ := tm_least_type_checked tyDec_tmNeeds hin
      (index := some members) (by intro t ht; cases ht; exact hMembers)
      item.scope x hΓ hS hxl ⟨a0,hf0,by omega⟩ (by omega)
    change plan.typing.least_in (some members) rp item.scope none x = ok operand at call
    have first := Checks.infer call writes
    obtain ⟨elem,read,valid⟩ := spec_imp_exists (rk_list_element_least hΓ operand typed)
    cases elem with
    | none =>
      refine ⟨true,first.thenCall (Checks.pure true) ?_ ?_,?_⟩
      · intro M inst state next h
        simp [h,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason next h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · simp only [true_iff]
        refine ⟨l,b,hb,?_⟩
        rintro ⟨E,T,has,-⟩
        obtain ⟨E',least⟩ := (Typed.exists_leastElem_iff hΓ).mp ⟨E,has⟩
        exact valid E' least
    | some elem =>
      obtain ⟨E,rep,least⟩ := valid
      have wf := scopeWF_push hΓ (Typed.wf least.1 hΓ)
      obtain ⟨inner,-,defn,bs⟩ := rkB_push_scope item.scope (ir.syntax.Ty.Elem elem)
        (by rw [hS.2.length_eq]; omega)
      have scope : ScopeRep inner (Γ.push (.elem E)) :=
        ⟨by rw [defn]; exact hS.1,by rw [bs]; exact .cons rep hS.2⟩
      obtain ⟨out,body,more,missing,-⟩ := least_operand hin
        (index := some members) (by intro t ht; cases ht; exact hMembers)
        inner y wf scope hyb ⟨a1,hf1,by omega⟩ (by simp [Scope.push]; omega)
      have second := Checks.infer ((least_in_some defn bs (some members) rp y).trans body)
        (PlanRoom.input_head defn bs more)
      let finish : ReadCall Bool := fun inst s => do
        let (r,t) ← inst.infer s members rp item.scope (some (.Elem elem)) y
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue ty => ok (.Ok (core.option.Option.is_none ty),t)
        | core.ops.control_flow.ControlFlow.Break err =>
          let res ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame eval.storage.Stop) err
          ok (res,t)
      have checked : Checks finish (core.option.Option.is_none out) := by
        apply second.thenCall (Checks.pure _)
        · intro M inst state next h
          simp [finish,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M inst state reason next h
          simp [finish,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      refine ⟨_,first.thenCall checked ?_ ?_,?_⟩
      · intro M inst state next h
        simp [finish,h,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason next h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rw [missing]
        have canonical := Typed.canonical_has_iff (b := b) hΓ least
        simp only [BodyUnsupp,hb,Option.some.injEq,Prod.mk.injEq]
        constructor
        · intro no
          exact ⟨l,b,⟨rfl,rfl⟩,fun h => no (canonical.mp h)⟩
        · rintro ⟨_,_,⟨rfl,rfl⟩,no⟩ has
          exact no (canonical.mpr has)

end Lemma.Link
