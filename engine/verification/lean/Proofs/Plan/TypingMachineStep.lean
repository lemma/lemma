module
public import Proofs.Plan.TypingMachineFrame
public import Proofs.Plan.CombineCopies
public import Proofs.CommonRust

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
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {D : Nat}
    (self : plan.typing.Typer) (f : plan.typing.Frame) {e : Expr} {bs ks : List Ty}
    (hT : TyperOk rp P D self) (hf : TMFrame rp P D self.scopes.val f e bs)
    (hk : List.Forall₂ TyRep f.kids.val ks) (hkt : Typing.KidTys P ⟨D, bs⟩ e ks)
    (hlen : ks.length = e.parts.length) :
    ∃ o, directCombine self index rp f.expr f.scope (alloc.vec.Vec.deref f.kids) () =
        ok (.Ok o,()) ∧ TMRes P ⟨D, bs⟩ e o := by
  obtain ⟨o, ho, hm⟩ := Nd.combine rp ra P A self f.expr f.scope e (alloc.vec.Vec.deref f.kids) ks D
    bs hI index hxidx hf.rep hT.1 hf.scope (by rw [Lemma.Proofs.deref_val]; exact hk) hlen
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

theorem TMRes.cached_room {P : Program} {Γ : Scope} {e : Expr} {v : Option ir.syntax.Ty}
    (result : TMRes P Γ e v) (small : P.Counted) (valid : Γ.WF P) : PlanRoom.CachedRoom v := by
  intro s
  apply s.cached
  rintro t rfl
  obtain ⟨T,rep,least⟩ := result
  exact ⟨P,small,Γ.definition,T,rep,Typing.Typed.wf least.1 valid⟩

theorem frame_operands {r : alloc.vec.Vec ir.syntax.Ty} {ks : List Ty}
    (rel : List.Forall₂ TyRep r.val ks) : PlanRoom.CombineRoom.operands r.deref := by
  intro t mem
  rw [deref_val] at mem
  obtain ⟨_,_,rep⟩ := QuerySearch.forall₂_mem_left rel mem
  exact PlanRoom.CombineRoom.ty_rep rep

open PlanRoom in
theorem tm_step (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {D : Nat} {e0 : Expr}
    {bs0 : List Ty} (self : plan.typing.Typer) (f : plan.typing.Frame) {e : Expr} {bs : List Ty}
    (hT : TyperOk rp P D self) (hf : TMFrame rp P D self.scopes.val f e bs)
    (hcnt : TMScCnt P D e0 bs0 self.scopes.val) (hreach : ∃ p, walk P D e0 bs0 p = some (e, bs))
    (hroom : self.scopes.val.length < Usize.max) (cap : self.scopes.val.length ≤ 2 * nodeLimit)
    (arity : e.parts.length ≤ nodeLimit) :
    StepSpec (decideStep self index rp f)
      (fun step out => TMStepPost rp P D e0 bs0 self out f e bs step) := by
  have hwf := tm_scopeWF hT hf.scope
  have small : P.Counted := hI.2.2.2.2.1.2.2.1
  have table := CombineRoom.program_rep hI.1 small
  have hwfE : WfExprs rp.exprs.nodes.val := hI.2.1.1
  unfold decideStep plan.typing.Typer.try_step
  by_cases hfail : f.failed = true
  · simp only [hfail, ↓reduceIte]
    exact step_ready ⟨TMGrow.refl _, rfl, hT, hcnt, hf.failed hfail⟩
  · have hnf : f.failed = false := by simpa using hfail
    simp only [hfail, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n, hn⟩ := hf.node
    have hl := hf.rep.lt
    rw [Lemma.Link.Meas.vindex_eq _ _ hl]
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
    have hpl : f.parts.val = e.parts.length := hf.parts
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
      · have hc : f.kids.len < f.parts := by
          have h1 : f.kids.len.val < f.parts.val := by
            rw [Aeneas.Std.alloc.vec.Vec.len_val]
            show f.kids.val.length < f.parts.val
            omega
          exact h1
        simp only [hc, ↓reduceIte]
        obtain ⟨w,call,item⟩ := part_at_spec n f.kids.len
        rw [hstage] at item
        have rel := hf.rep.parts_rep hn
        have hil : ks.length < (nodeParts n).length := by rw [rel.length_eq]; exact hlt
        rw [List.getElem?_eq_getElem hil] at item
        obtain ⟨id, rfl, eq⟩ := Option.map_eq_some_iff.mp item
        simp only [plan.occurrences.part, call, Std.bind_ok]
        refine step_ready ⟨TMGrow.refl _, rfl, hT, hcnt, ?_⟩
        refine ⟨e.parts[ks.length], bs, ?_, hf.scope, ⟨hnf, ks, hk, ?_⟩, ?_, ?_⟩
        · rw [eq]
          exact forall₂_getElem rel hil hlt
        · unfold TMReq
          rw [hb]
          exact ⟨hlt, List.getElem?_eq_getElem hlt, rfl⟩
        · rw [eq]
          exact hparts_lt _ (List.getElem_mem hil)
        · refine walk_step_of hreach (j := ks.length) ?_
          unfold stepAt
          rw [hb]
          simp only [List.getElem?_eq_getElem hlt, Option.bind_some]
      · have hc : ¬ f.kids.len < f.parts := by
          intro h1
          have h2 : f.kids.len.val < f.parts.val := h1
          rw [Aeneas.Std.alloc.vec.Vec.len_val] at h2
          change f.kids.val.length < f.parts.val at h2
          omega
        simp only [hc, ↓reduceIte]
        have hlen : ks.length = e.parts.length := by omega
        have hkt : Typing.KidTys P ⟨D, bs⟩ e ks := by
          refine Typing.KidTys.parts hb ?_
          rw [List.take_of_length_le (by omega)] at hpre'
          exact hpre'.2
        obtain ⟨o1, ho1, hres⟩ := tm_combine Nd hI hxidx self f hT hf hk hkt hlen
        exact step_combined hI.1 hI.2.2.2.2.1 table (frame_operands (r := f.kids) hk)
          (fun _ read => node_room hf.rep read arity) (hres.cached_room small hwf) ho1 ⟨TMGrow.refl _, rfl, hT, hcnt, hres⟩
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
      dsimp only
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
        refine step_ready ⟨TMGrow.refl _, rfl, hT, hcnt, x, bs, hxa, hf.scope, ⟨hnf, [], hk, ?_⟩, ha_lt, ?_⟩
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
        rw [Lemma.Link.Meas.vindex_eq _ _ hk0]
        simp only [Std.bind_ok]
        obtain ⟨t0, u', ht0, hu', hkv⟩ := List.forall₂_cons_right_iff.mp hk
        have ht : f.kids.val[(0#usize).val] = t0 := by simp [hkv]
        rw [ht]
        obtain ⟨o1, ho1, hmo⟩ := Nd.listBase rp ra P A self t0 kl D hI hT.1 ht0
        have hklwf : Ty.WF P D kl := Typing.Typed.wf hLx.1 hwf
        have counted : P.Counted := hI.2.2.2.2.1.2.2.1
        cases o1 with
        | none =>
          have base := ho1
          unfold directBase at base
          refine ⟨.Done none,self,?_,?_,?_⟩
          · simp [directStep,base,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          · apply StepWrites.fixed
            intro sizes
            refine ⟨sizes.body t0 self.scopes.val.length none,fun h => h.body counted ht0 hklwf cap _,?_⟩
            intro M host m live state prior physical here passed
            simp only [InferenceLayout.body,List.append_nil]
            obtain ⟨next,⟨read,alive⟩ | ⟨reason,read,deny⟩⟩ := base_checked physical here passed ho1
            · exact ⟨next,.inl ⟨by simp [read,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive⟩⟩
            · exact ⟨next,.inr ⟨reason,self,by simp [read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from],deny⟩⟩
          refine ⟨TMGrow.refl _, rfl, hT, hcnt, ?_⟩
          exact (Typing.partsFail_proof P ⟨D, bs⟩ e hwf).2 x y hb |>.2.1 kl hLx hmo
        | some el0 =>
          obtain ⟨E, hE0, hE⟩ := hmo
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
          obtain ⟨⟨same,found⟩,search,eq,_⟩ := spec_imp_exists
            (push_loop_spec Nd.types.sameTy self f.scope _ hT.2.1 hty hf.scope)
          change same = self at eq
          subst same
          obtain ⟨inner,self1,push,hgrow,hmemo,hdef,hid,hT',hcnt',hlen'⟩ :=
            tm_push Nd.types.sameTy self f.scope _ hT hf.scope hty hEwf hfun hroom hcnt (.inr ⟨pp,y,hpp⟩)
          have base := ho1
          unfold directBase at base
          refine ⟨.Eval b inner,self1,?_,?_,?_⟩
          · unfold directPush at push
            simp [directStep,base,push,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          · constructor
            · intro sizes
              refine ⟨sizes.body t0 self.scopes.val.length (some (decide (found ≠ 0#usize))),
                fun h => h.body counted ht0 hklwf cap _,?_⟩
              intro M host m live state prior physical here passed
              dsimp only [InferenceLayout.body]
              rw [← List.append_assoc]
              obtain ⟨next,⟨read,alive,pass⟩ | ⟨reason,read,deny⟩⟩ := base_checked physical.toReadHost here passed ho1
              · obtain ⟨last,⟨write,valid,granted⟩ | ⟨reason,write,deny⟩⟩ :=
                  checked_push (physical.scopes self alive) alive pass physical.table.index.width
                    hroom search push
                · exact ⟨last,.inl ⟨by simp [read,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
                    valid,granted⟩⟩
                · exact ⟨last,.inr ⟨reason,self,by simp [read,write,uncurry,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from],deny⟩⟩
              · exact ⟨next,.inr ⟨reason,self,by simp [read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from],SC.WriteStop.append deny _⟩⟩
            · intro sizes M host m live state prior physical here passed
              have fitBase := sizes.listBase_room counted ht0 hklwf
              obtain ⟨next,⟨read,alive,pass⟩ | ⟨reason,read,deny⟩⟩ :=
                base_checked physical.toReadHost here passed ho1
              · obtain ⟨available,space⟩ := physical.scopes self alive
                let writes := if found ≠ 0#usize then [] else
                  Ir.Execution.appendEvents available sizes.scope.val self.scopes.val.length
                refine ⟨sizes.listBase t0 ++ writes,?_,?_⟩
                · intro fits
                  apply fitBase.append
                  have limit := InferenceLayout.buffer
                    (show self.scopes.val.length + 1 ≤ 2 * nodeLimit + 2 by omega) fits.scopeSize
                  unfold writes Ir.Execution.appendEvents
                  split
                  · simp [Ir.Execution.Addressable]
                  split <;> simp [Ir.Execution.Addressable]
                  exact limit
                rw [← List.append_assoc]
                obtain ⟨last,⟨write,valid,granted⟩ | ⟨reason,write,deny⟩⟩ :=
                  checked_push_at space alive pass physical.width hroom search push
                · exact ⟨last,.inl ⟨by simp [read,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
                    valid,granted⟩⟩
                · exact ⟨last,.inr ⟨reason,self,by simp [read,write,uncurry,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from],deny⟩⟩
              · exact ⟨sizes.listBase t0,fun _ => fitBase,next,.inr ⟨reason,self,
                  by simp [read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from],deny⟩⟩
          refine ⟨hgrow, hmemo, hT', hcnt', y, .elem E :: bs, hyb, hid,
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
          rw [Lemma.Ir.Expr.parts_of_bodyOp hb]; rfl
        have hkt : Typing.KidTys P ⟨D, bs⟩ e [kl, kb] :=
          Typing.KidTys.body hb hLx hE hLy
        obtain ⟨o1, ho1, hres⟩ := tm_combine Nd hI hxidx self f hT hf hk hkt hlen
        exact step_combined hI.1 hI.2.2.2.2.1 table (frame_operands (r := f.kids) hk)
          (fun _ read => node_room hf.rep read arity) (hres.cached_room small hwf) ho1 ⟨TMGrow.refl _, rfl, hT, hcnt, hres⟩

end Lemma.Link
