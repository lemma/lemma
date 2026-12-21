module
public import Proofs.Plan.TypingBinder
public import Proofs.Plan.PremisesInstance
public import Proofs.Reasons.RankingOperand
public import Proofs.Reasons.TypingNoTypeExpand

/-! `unsupported` and `keyed_unsupported` of `engine/src/core/plan/ranking_reasons.rs` against
`Ranked.Unsupported`: the typer decides a typing that a rule of the ranking asks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open SC.DiscoveryWriter

/-- The loop over the definitions of a projection: some member read has a rank that is not below. -/
theorem rr_unsup_loop0 {ra : ir.annotations.Annotations} {A : Annotations} (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (u : Usize) (ds : alloc.vec.Vec Usize) (rank : Usize) (a : Nat) (ll : Nat) (hu : NatRep u ll)
    (hr : rank.val = a) (nb : Bool) (i : Usize) (hi : i.val ≤ ds.val.length) :
    plan.ranking_reasons.unsupported_loop0 roots ra u ds rank nb i ⦃ r =>
      (r = true ↔ nb = true ∨ ∃ y ∈ ds.val.drop i.val, ¬ (A.member y.val ll).rank < a) ⦄ := by
  unfold plan.ranking_reasons.unsupported_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => ds.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ds.val.length ∧
      ((nb = true ∨ ∃ y ∈ ds.val.drop i.val, ¬ (A.member y.val ll).rank < a) ↔
        (q.1 = true ∨ ∃ y ∈ ds.val.drop q.2.val, ¬ (A.member y.val ll).rank < a)))
  · rintro ⟨nb1, j⟩ ⟨hj, hiff⟩
    simp only at hj hiff ⊢
    unfold plan.ranking_reasons.unsupported_loop0.body
    by_cases hlt : j.val < ds.val.length
    · have hlt' : j < alloc.vec.Vec.len ds := (vec_len_lt ds j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨y, hy⟩ : ∃ y, ds.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hy]
      simp only [bind_ok]
      have hma := rk_root_annotation hAll hRoots y u
      step with hma as ⟨ar, har⟩
      obtain ⟨rk, hrk, hrkv⟩ := har.rank
      rw [hrk]
      simp only [bind_ok]
      have hj1 : j.val + 1 ≤ Usize.max := by have := ds.property; omega
      have hget : ds.val[j.val] = y := by
        have := List.getElem?_eq_getElem hlt
        rw [hy] at this
        exact (Option.some.inj this).symm
      have hdrop : ds.val.drop j.val = y :: ds.val.drop (j.val + 1) := by
        exact (List.drop_eq_getElem_cons hlt).trans (congrArg (· :: ds.val.drop (j.val + 1)) hget)
      have hnb : rk ≥ rank ↔ ¬ ((A.member y.val ll).rank < a) := by
        have : rk.val = (A.member y.val u.val).rank := hrkv
        rw [hu.1] at this
        simp only [ge_iff_le, UScalar.le_equiv, this, hr, not_lt]
      rw [hdrop] at hiff
      by_cases hc : rk ≥ rank
      · simp only [hc, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1']
        have hp := hnb.mp hc
        constructor
        · intro _
          exact Or.inl trivial
        · intro _
          exact hiff.mpr (Or.inr ⟨y, by simp, hp⟩)
      · simp only [hc, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1']
        have hp : ¬ ¬ ((A.member y.val ll).rank < a) := fun h => hc (hnb.mpr h)
        simp only [List.mem_cons, exists_eq_or_imp, hp, false_or] at hiff
        exact hiff
    · have hlt' : ¬ j < alloc.vec.Vec.len ds := fun h => hlt ((vec_len_lt ds j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : ds.val.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hiff
      simpa using hiff.symm
  · exact ⟨hi, Iff.rfl⟩


theorem unsupported_project {P : Program} {A : Annotations} {Γ : Scope} {x : Expr} {l : Nat}
    {s : Finset Nat} {T : Ty} {a : Ann} :
    Ranked.Unsupported P A Γ (.project x l s T) a ↔
      (∃ d ∈ s, ¬ (A.member d l).rank < a.rank) ∧ ¬ Typed.Has P Γ x := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?, Typed.Has]
  tauto

theorem unsupported_unit {P : Program} {A : Annotations} {Γ : Scope}
    {fs : List (Expr × Nat × Nat × Int)} {a : Ann} :
    Ranked.Unsupported P A Γ (.unit fs) a ↔
      ¬ ∃ ss : List (Finset Nat), ss.length = fs.length ∧
        ∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2 := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?]

theorem unsupported_unique {P : Program} {A : Annotations} {Γ : Scope} {x : Expr} {a : Ann} :
    Ranked.Unsupported P A Γ (.unique x) a ↔
      ¬ ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?]

theorem unsupported_index {P : Program} {A : Annotations} {Γ : Scope} {x : Expr} {a : Ann} :
    Ranked.Unsupported P A Γ (.index x) a ↔
      ¬ ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s := by
  unfold Ranked.Unsupported
  simp [Expr.bodyOp?]

/-- The choice of the sets of a unit, factor by factor: only the typing. -/
theorem unit_choice_typed (P : Program) (Γ : Scope) :
    ∀ fs : List (Expr × Nat × Nat × Int),
      (∃ ss : List (Finset Nat), ss.length = fs.length ∧
        ∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2) ↔
      ∀ f ∈ fs, ¬ NoInst P Γ f
  | [] => by simp
  | f :: fs => by
    have ih := unit_choice_typed P Γ fs
    constructor
    · rintro ⟨ss, hl, ht⟩
      cases ss with
      | nil => simp at hl
      | cons s ss =>
        simp only [List.zip_cons_cons, List.forall_mem_cons] at ht
        have hrest := ih.mp ⟨ss, by simpa using hl, ht.2⟩
        exact List.forall_mem_cons.mpr ⟨fun h => h ⟨s, ht.1⟩, hrest⟩
    · intro h
      rw [List.forall_mem_cons] at h
      have h1 : ∃ s, ∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some s := by
        by_contra hc
        exact h.1 hc
      obtain ⟨s, hs⟩ := h1
      obtain ⟨ss, hl, ht⟩ := ih.mpr h.2
      refine ⟨s :: ss, by simp [hl], ?_⟩
      simp only [List.zip_cons_cons, List.forall_mem_cons]
      exact ⟨hs, ht⟩


theorem rr_hm_conv {nodes : List ir.program.Node} {n : ir.program.Node} {e : Expr}
    {o : Option (Usize × Usize)} :
    (match o, e.bodyOp? with
      | none, none => True
      | some (a, b), some (x, y) => nodeParts n = [a.val, b.val] ∧ ExprRep nodes a.val x ∧
          ExprRep nodes b.val y
      | _, _ => False) →
    (match o, e.bodyOp? with
    | none, none => True
    | some (x, y), some (l, b) => ExprRep nodes x.val l ∧ ExprRep nodes y.val b
    | _, _ => False) := by
  generalize e.bodyOp? = bo
  rcases o with _ | ⟨a, b⟩ <;> rcases bo with _ | ⟨x, y⟩
  · exact id
  · exact id
  · exact id
  · exact fun hm => hm.2

/-- A part of an expression has a tree of its shape that the one of the expression bounds. -/
theorem rr_part_fit {t : Ann} {e e' : Expr} (hf : Ann.Fits t e) (hs : t.size < nodeLimit)
    (hm : e' ∈ e.parts) : ∃ t' : Ann, Ann.Fits t' e' ∧ t'.size < nodeLimit := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨t', ht', hft⟩ := fits_idx hf hi
  have := rk_child_size_le (List.mem_of_getElem? ht')
  exact ⟨t', hft, by omega⟩

/-- `unsupported` is `Ranked.Unsupported` at the position. -/
theorem rr_unsupported {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {w : plan.ranking_reasons.Walked}
    {p : RPos} (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit) :
    Classifies (fun inst state => plan.ranking_reasons.unsupported inst state members roots rp ra w)
      (Ranked.Unsupported P A p.Γ p.e p.a) := by
  have hbig := nodeLimit_room.1
  have hbl : p.Γ.binders.length + p.t.size < nodeLimit := by have := hS.1; omega
  have hszp : p.t.size < nodeLimit := by have := hS.1; omega
  have hbn : p.Γ.binders.length < nodeLimit := by omega
  unfold plan.ranking_reasons.unsupported
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hw.1.1
  rw [alloc.vec.Vec.index_slice_index, vec_idx w.item.expr hn]
  simp only [bind_ok]
  obtain ⟨o, ho, hm⟩ := ExprRep.body_op_rep hw.1.1 hn
  have hE := hw.1.1
  have hfit := hw.fits
  have hSc := hw.1.2.1
  have h2 : ∀ n' : ir.program.Node, (rp.exprs.nodes.val)[w.item.expr.val]? = some n' → n' = node :=
    fun n' h => Option.some.inj (h.symm.trans hn)
  clear hn
  generalize p.e = e0 at hE hm hfit ⊢
  cases hE
  case project =>
    rename_i j u ds t e l s ty he hl hs ht h'
    have h3 := h2 _ h'
    subst h3
    obtain ⟨rk, hrk, hrkv⟩ := hw.1.2.2.2.1.rank
    rw [hrk]
    simp only [bind_ok]
    have hloop := rr_unsup_loop0 hAll hRoots u ds rk p.a.rank l hl hrkv false 0#usize (by simp)
    obtain ⟨nb,call,hnb⟩ := spec_imp_exists hloop
    rw [call,unsupported_project]
    simp only [bind_ok]
    have hfl : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit :=
      rr_part_fit hfit hszp (by simp [Expr.parts])
    obtain ⟨o1,ho1,writes,missing,-⟩ := least_operand hin
      (index := some members) (by intro t ht; cases ht; exact hMembers)
      w.item.scope j hw.scopeWF hSc he hfl hbn
    change plan.typing.least_in (some members) rp w.item.scope none j = ok o1 at ho1
    have hnb' : nb = true ↔ ∃ d ∈ s, ¬ (A.member d l).rank < p.a.rank := by
      rw [hnb]
      obtain ⟨-, -, hs3⟩ := hs
      subst hs3
      simp [ids]
    by_cases hb : nb = true
    · simp only [hb, ↓reduceIte]
      refine ⟨_,(Checks.infer ho1 writes).thenCall (Checks.pure (core.option.Option.is_none o1)) ?_ ?_,?_⟩
      · intro M inst state next h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason next h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rw [missing]
        exact ⟨fun h => ⟨hnb'.mp hb,h⟩,And.right⟩
    · simp only [hb]
      exact ⟨_,Checks.pure false,⟨by simp,fun h => (hb (hnb'.mpr h.1)).elim⟩⟩
  case unit fs fl hf h' =>
    have h3 := h2 _ h'
    subst h3
    rw [unsupported_unit, unit_choice_typed]
    have hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nodeLimit := by
      intro f hf'
      exact rr_part_fit hfit hszp (by simp [Expr.parts]; exact ⟨_, _, _, hf'⟩)
    have hloop := rr_unsup_loop1 hMembers hin hSc hw.scopeWF fs fl hf hfe hbn false 0#usize (by simp)
    simpa using hloop
  case unique a x hx h' =>
    have h3 := h2 _ h'
    subst h3
    have hfe : ∃ a : Ann, Ann.Fits a x ∧ a.size < nodeLimit :=
      rr_part_fit hfit hszp (by simp [Expr.parts])
    rw [unsupported_unique]
    exact rr_keyed_unsupported hMembers hin hSc hw.scopeWF a x hx hfe hbn
  case index a x hx h' =>
    have h3 := h2 _ h'
    subst h3
    have hfe : ∃ a : Ann, Ann.Fits a x ∧ a.size < nodeLimit :=
      rr_part_fit hfit hszp (by simp [Expr.parts])
    rw [unsupported_index]
    exact rr_keyed_unsupported hMembers hin hSc hw.scopeWF a x hx hfe hbn
  all_goals
    have h3 := h2 _ ‹(rp.exprs.nodes.val)[w.item.expr.val]? = some _›
    subst h3
    rw [ho]
    simp only [bind_ok]
    rw [unsupported_generic (by intros; simp) (by intros; simp) (by intros; simp)]
    exact rr_unsupported_arm hMembers hin (item := w.item) hSc hw.scopeWF hfit hbl o (rr_hm_conv hm)

end Lemma.Link
