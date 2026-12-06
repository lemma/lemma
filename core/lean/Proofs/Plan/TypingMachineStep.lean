module
public import Proofs.Plan.TypingMachineFrame

/-! One step of the machine (`Typer::step`): the next part to type for a frame, or the type of
its expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs Lemma.Ir.Typing

namespace Lemma.Link

/-- What the proof of the machine needs of the Rust that the other packages prove: the helpers of
`types.rs`, `Typer::combine` and `Typer::list_base`. -/
structure TMNeeds : Prop where
  types : TypesNeeds
  combine : Typer.Combine
  listBase : Typer.ListBase
  check : Typer.Check

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := spec_ex (alloc.vec.Vec.index_usize_spec v i h)
  rw [hx, hxv]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem listBase_wf {P : Program} {D : Nat} {kl : Ty} {E : Elem} (h : Ty.WF P D kl)
    (hE : Typing.listBase P D kl = some E) : Elem.WF P D E := by
  cases kl with
  | elem e => simp [Typing.listBase] at hE
  | list e =>
    simp only [Typing.listBase, Option.some.injEq] at hE
    subst hE
    exact h
  | keyed s ps =>
    simp only [Typing.listBase] at hE
    split at hE
    · rename_i hw
      simp only [Option.some.injEq] at hE
      subst hE
      exact hw
    · simp at hE

theorem tm_scopeWF {rp : ir.program.Program} {P : Program} {D : Nat} {self : plan.typing.Typer}
    {id : Usize} {bs : List Ty} (hT : TyperOk rp P D self)
    (hs : ScopeIdRep self.scopes.val id.val bs) : Scope.WF P ⟨D, bs⟩ :=
  fun T hT' => TMScopeIdRep_wf hT.2.1 hs T hT'

/-- The result of `combine` for the kids of a frame whose parts are all typed. -/
theorem tm_combine (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) {D : Nat}
    (self : plan.typing.Typer) (f : plan.typing.Frame) {e : Expr} {bs ks : List Ty}
    (hT : TyperOk rp P D self) (hf : TMFrame rp P D self.scopes.val f e bs)
    (hk : List.Forall₂ TyRep f.kids.val ks) (hkt : Typing.KidTys P ⟨D, bs⟩ e ks)
    (hlen : ks.length = e.parts.length) :
    ∃ o, plan.typing.forms.Typer.combine self rp f.expr f.scope (alloc.vec.Vec.deref f.kids) =
        ok o ∧ TMRes P ⟨D, bs⟩ e o := by
  obtain ⟨o, ho, hm⟩ := Nd.combine rp ra P A self f.expr f.scope e (alloc.vec.Vec.deref f.kids) ks D
    bs hI hf.rep hT.1 hf.scope (by rw [deref_val]; exact hk) hlen
  refine ⟨o, ho, ?_⟩
  have hwf := tm_scopeWF hT hf.scope
  have hc := Typing.combCorrect_proof P ⟨D, bs⟩ e ks hwf hkt
  cases o with
  | none => exact hc.2 hm
  | some t =>
    obtain ⟨T, hT', hcomb⟩ := hm
    exact ⟨T, hT', hc.1 T hcomb⟩

/-- What a step gives: the typer has grown, and either the result for the expression, or the next
request, which asks for an earlier expression. -/
def TMStepPost (rp : ir.program.Program) (P : Program) (D : Nat) (e0 : Expr) (bs0 : List Ty)
    (self self' : plan.typing.Typer)
    (f : plan.typing.Frame) (e : Expr) (bs : List Ty) (s : plan.typing.Step) : Prop :=
  TMGrow self.scopes.val self'.scopes.val ∧ self'.memo = self.memo ∧ TyperOk rp P D self' ∧
  TMScCnt P D e0 bs0 self'.scopes.val ∧
  match s with
  | .Done res => TMRes P ⟨D, bs⟩ e res
  | .Eval x sc => ∃ e' bs', ExprRep rp.exprs.nodes.val x.val e' ∧
      ScopeIdRep self'.scopes.val sc.val bs' ∧ TMLink P D f e bs e' bs' ∧ x.val < f.expr.val ∧
      ∃ p, walk P D e0 bs0 p = some (e', bs')

theorem walk_step_of {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {e e' : Expr}
    {bs bs' : List Ty} {j : Nat} (hr : ∃ p, walk P D e0 bs0 p = some (e, bs))
    (hs : stepAt P D e bs j = some (e', bs')) : ∃ p, walk P D e0 bs0 p = some (e', bs') := by
  obtain ⟨p, hp⟩ := hr
  exact ⟨p ++ [j], by rw [walk_snoc, hp]; exact hs⟩

theorem tm_step (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) {D : Nat} {e0 : Expr}
    {bs0 : List Ty} (self : plan.typing.Typer) (f : plan.typing.Frame) {e : Expr} {bs : List Ty}
    (hT : TyperOk rp P D self) (hf : TMFrame rp P D self.scopes.val f e bs)
    (hcnt : TMScCnt P D e0 bs0 self.scopes.val) (hreach : ∃ p, walk P D e0 bs0 p = some (e, bs))
    (hroom : self.scopes.val.length < Usize.max) :
    Spec' (plan.typing.Typer.step self rp f)
      (fun r => TMStepPost rp P D e0 bs0 self r.2 f e bs r.1) := by
  have hwf := tm_scopeWF hT hf.scope
  have hwfE : WfExprs rp.exprs.nodes.val := hI.2.1.1
  unfold plan.typing.Typer.step
  by_cases hfail : f.failed = true
  · simp only [hfail, ↓reduceIte]
    exact Spec'.of_ok ⟨TMGrow.refl _, rfl, hT, hcnt, hf.failed hfail⟩
  · have hnf : f.failed = false := by simpa using hfail
    simp only [hfail, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n, hn, hids⟩ := hf.node
    have hl := hf.rep.lt
    rw [vec_index_ok _ _ hl]
    simp only [Std.bind_ok]
    have hn' : rp.exprs.nodes.val[f.expr.val] = n := by
      have := List.getElem?_eq_getElem hl
      rw [hn] at this
      exact (Option.some.inj this).symm
    rw [hn']
    obtain ⟨o, ho, hmatch⟩ := hf.rep.body_op_rep hn
    rw [ho]
    simp only [Std.bind_ok]
    obtain ⟨ks, hk, hpre⟩ := hf.kids hnf
    have hkl : f.kids.val.length = ks.length := hk.length_eq
    have hpl : f.parts.val.length = e.parts.length := by
      have := hf.parts.length_eq
      simpa [ids] using this
    have hstage : (alloc.vec.Vec.len f.kids).val = ks.length := by
      rw [Aeneas.Std.alloc.vec.Vec.len_val]; exact hkl
    have hparts_lt : ∀ j ∈ nodeParts n, j < f.expr.val := hwfE.1 _ n hn
    cases o with
    | none =>
      have hb : e.bodyOp? = none := by
        cases hb : e.bodyOp? <;> simp_all
      dsimp only
      have hpre' : ks.length ≤ e.parts.length ∧
          List.Forall₂ (Typed.Least P ⟨D, bs⟩) (e.parts.take ks.length) ks := by
        unfold TMKidsPre at hpre
        rw [hb] at hpre
        exact hpre
      by_cases hlt : ks.length < e.parts.length
      · have hc : f.kids.len < f.parts.len := by
          have h1 : f.kids.len.val < f.parts.len.val := by
            rw [Aeneas.Std.alloc.vec.Vec.len_val, Aeneas.Std.alloc.vec.Vec.len_val]
            show f.kids.val.length < f.parts.val.length
            omega
          exact h1
        simp only [hc, ↓reduceIte]
        have hidx : f.kids.len.val < f.parts.val.length := by omega
        rw [vec_index_ok _ _ hidx]
        simp only [Std.bind_ok]
        refine Spec'.of_ok ⟨TMGrow.refl _, rfl, hT, hcnt, ?_⟩
        have hil : ks.length < (ids f.parts).length := by simp [ids]; omega
        have hrel := forall₂_getElem hf.parts hil hlt
        refine ⟨e.parts[ks.length], bs, ?_, hf.scope, ⟨hnf, ks, hk, ?_⟩, ?_, ?_⟩
        · have : f.parts.val[f.kids.len.val].val = (ids f.parts)[ks.length] := by
            simp [ids, hstage]
          show ExprRep _ (f.parts.val[f.kids.len.val]).val _
          rw [this]
          exact hrel
        · unfold TMReq
          rw [hb]
          exact ⟨hlt, List.getElem?_eq_getElem hlt, rfl⟩
        · have : f.parts.val[f.kids.len.val].val = (ids f.parts)[ks.length] := by
            simp [ids, hstage]
          show (f.parts.val[f.kids.len.val]).val < f.expr.val
          rw [this]
          apply hparts_lt
          rw [← hids]
          exact List.getElem_mem hil
        · refine walk_step_of hreach (j := ks.length) ?_
          unfold stepAt
          rw [hb]
          simp only [List.getElem?_eq_getElem hlt, Option.bind_some]
      · have hc : ¬ f.kids.len < f.parts.len := by
          intro h1
          have h2 : f.kids.len.val < f.parts.len.val := h1
          rw [Aeneas.Std.alloc.vec.Vec.len_val, Aeneas.Std.alloc.vec.Vec.len_val] at h2
          change f.kids.val.length < f.parts.val.length at h2
          omega
        simp only [hc, ↓reduceIte]
        have hlen : ks.length = e.parts.length := by omega
        have hkt : Typing.KidTys P ⟨D, bs⟩ e ks := by
          refine Typing.KidTys.parts hb ?_
          rw [List.take_of_length_le (by omega)] at hpre'
          exact hpre'.2
        obtain ⟨o1, ho1, hres⟩ := tm_combine Nd hI self f hT hf hk hkt hlen
        rw [ho1]
        simp only [Std.bind_ok]
        exact Spec'.of_ok ⟨TMGrow.refl _, rfl, hT, hcnt, hres⟩
    | some p =>
      obtain ⟨a, b⟩ := p
      obtain ⟨x, y, hb⟩ : ∃ x y, e.bodyOp? = some (x, y) := by
        cases hb : e.bodyOp? with
        | none => rw [hb] at hmatch; exact hmatch.elim
        | some q => exact ⟨q.1, q.2, rfl⟩
      rw [hb] at hmatch
      obtain ⟨hnp, hxa, hyb⟩ := hmatch
      have ha_lt : a.val < f.expr.val := hparts_lt _ (by rw [hnp]; simp)
      have hb_lt : b.val < f.expr.val := hparts_lt _ (by rw [hnp]; simp)
      show Spec' (if f.kids.len = 0#usize then ok (plan.typing.Step.Eval a f.scope, self) else
        if f.kids.len = 1#usize then (do
          let t ← alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice ir.syntax.Ty) f.kids 0#usize
          let o1 ← plan.typing.Typer.list_base self rp t
          match o1 with
          | none => ok (plan.typing.Step.Done none, self)
          | some el0 => do
            let (inner, self1) ← plan.typing.Typer.push self f.scope (ir.syntax.Ty.Elem el0)
            ok (plan.typing.Step.Eval b inner, self1))
        else (do
          let o1 ← plan.typing.forms.Typer.combine self rp f.expr f.scope
            (alloc.vec.Vec.deref f.kids)
          ok (plan.typing.Step.Done o1, self))) _
      have hpre' : ks = [] ∨ (∃ kl, ks = [kl] ∧ Typed.Least P ⟨D, bs⟩ x kl) ∨
          (∃ kl kb E0, ks = [kl, kb] ∧ Typed.Least P ⟨D, bs⟩ x kl ∧
            Typing.listBase P D kl = some E0 ∧ Typed.Least P (Scope.push ⟨D, bs⟩ (.elem E0)) y kb) := by
        unfold TMKidsPre at hpre
        rw [hb] at hpre
        exact hpre
      rcases hpre' with rfl | ⟨kl, rfl, hLx⟩ | ⟨kl, kb, E0, rfl, hLx, hE, hLy⟩
      · have h0 : f.kids.len = 0#usize := by
          apply UScalar.eq_of_val_eq
          simp [hstage]
        simp only [h0, ↓reduceIte]
        refine Spec'.of_ok ⟨TMGrow.refl _, rfl, hT, hcnt, x, bs, hxa, hf.scope, ⟨hnf, [], hk, ?_⟩, ha_lt, ?_⟩
        · unfold TMReq
          rw [hb]
          exact Or.inl ⟨rfl, rfl, rfl⟩
        · refine walk_step_of hreach (j := 0) ?_
          unfold stepAt
          rw [hb]
          simp
      · have h1 : f.kids.len = 1#usize := by
          apply UScalar.eq_of_val_eq
          simp [hstage]
        have h0 : ¬ f.kids.len = 0#usize := by
          rw [h1]; decide
        simp only [h1, ↓reduceIte]
        have hk0 : (0#usize).val < f.kids.val.length := by simp [hkl]
        rw [vec_index_ok _ _ hk0]
        simp only [Std.bind_ok]
        obtain ⟨t0, u', ht0, hu', hkv⟩ := List.forall₂_cons_right_iff.mp hk
        have ht : f.kids.val[(0#usize).val] = t0 := by simp [hkv]
        rw [ht]
        obtain ⟨o1, ho1, hmo⟩ := Nd.listBase rp ra P A self t0 kl D hI hT.1 ht0
        rw [ho1]
        simp only [Std.bind_ok]
        cases o1 with
        | none =>
          refine Spec'.of_ok ⟨TMGrow.refl _, rfl, hT, hcnt, ?_⟩
          exact (Typing.partsFail_proof P ⟨D, bs⟩ e hwf).2 x y hb |>.2.1 kl hLx hmo
        | some el0 =>
          obtain ⟨E, hE0, hE⟩ := hmo
          have hklwf : Ty.WF P D kl := Typing.Typed.wf hLx.1 hwf
          have hEwf : Ty.WF P D (.elem E) := listBase_wf hklwf hE
          have hty : TyRep (ir.syntax.Ty.Elem el0) (.elem E) := hE0
          have hfun : ∀ T', TyRep (ir.syntax.Ty.Elem el0) T' → T' = .elem E := by
            intro T' hT'
            cases T' with
            | elem f' => exact congrArg Ty.elem (TMFun.elemRep_fun hT' hE0)
            | list _ => exact hT'.elim
            | keyed _ _ => exact hT'.elim
          have hbl : bodyList P ⟨D, bs⟩ x = .elem E :: bs := bodyList_eq hLx hE
          have hreach' : ∃ p, walk P D e0 bs0 p = some (y, .elem E :: bs) := by
            refine walk_step_of hreach (j := 1) ?_
            unfold stepAt
            rw [hb]
            simp [hbl]
          obtain ⟨pp, hpp⟩ := hreach'
          refine Spec'.bind (tm_push Nd.types.sameTy self f.scope (ir.syntax.Ty.Elem el0) hT hf.scope
            hty hEwf hfun hroom hcnt (.inr ⟨pp, y, hpp⟩)) ?_
          rintro ⟨inner, self1⟩ ⟨hgrow, hmemo, hdef, hid, hT', hcnt', hlen'⟩
          show Spec' (ok (plan.typing.Step.Eval b inner, self1)) _
          refine Spec'.of_ok ⟨hgrow, hmemo, hT', hcnt', y, .elem E :: bs, hyb, hid,
            ⟨hnf, [kl], hk, ?_⟩, hb_lt, pp, hpp⟩
          unfold TMReq
          rw [hb]
          exact Or.inr ⟨kl, E, rfl, hE, rfl, rfl⟩
      · have h1 : ¬ f.kids.len = 1#usize := by
          intro h
          have := congrArg UScalar.val h
          simp [hstage] at this
        have h0 : ¬ f.kids.len = 0#usize := by
          intro h
          have := congrArg UScalar.val h
          simp [hstage] at this
        simp only [h0, h1, ↓reduceIte]
        have hlen : [kl, kb].length = e.parts.length := by
          rw [bodyOp_parts hb]; rfl
        have hkt : Typing.KidTys P ⟨D, bs⟩ e [kl, kb] :=
          Typing.KidTys.body hb hLx hE hLy
        obtain ⟨o1, ho1, hres⟩ := tm_combine Nd hI self f hT hf hk hkt hlen
        rw [ho1]
        simp only [Std.bind_ok]
        exact Spec'.of_ok ⟨TMGrow.refl _, rfl, hT, hcnt, hres⟩

end Lemma.Link
