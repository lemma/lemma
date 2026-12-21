module
public import Proofs.Plan.InferenceBinder
public import Proofs.CommonRust
public import Proofs.Plan.TypingRustBasic

/-! `Typer::least`, `Typer::new`, `Typer::scope_of`, `least_type` and `typed_as`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs Lemma.Ir.Typing

namespace Lemma.Link

open plan.occurrences.Direct.Insts in
abbrev directInferenceLoop := plan.typing.Typer.try_least_loop Lemma_irPlanTypingInferenceBuffer
  (Lemma_irPlanTypingSlot plan.typing.ScopeNode) (Lemma_irPlanTypingSlot ir.syntax.Ty) (Lemma_irPlanTypingSlot plan.typing.Frame)
  (Lemma_irPlanTypingSlot (Usize × Option ir.syntax.Ty))
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

/-- The loop of `Typer::least`. -/
theorem tm_loop (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {a : Ann} (hctx : TMCtx e0 bs0 a) (self : plan.typing.Typer)
    (stack : alloc.vec.Vec plan.typing.Frame)
    (top : Usize) (answer : Option ir.syntax.Ty)
    (hinv : TMInv rp P D e0 bs0 (self, stack, top, answer)) :
    Spec' (directInferenceLoop self index rp () stack top (.Ok answer))
      (fun r => ∃ out, r.1 = .Ok out ∧ TyperOk rp P D r.2.1 ∧ TMRes P ⟨D,bs0⟩ e0 out ∧
        PlanRoom.LoopWrites self index rp stack top answer r.2.1 out) := by
  generalize eq : TMMeasure (self,stack,top,none) = weight
  induction weight using Nat.strong_induction_on generalizing self stack top answer with
  | _ weight ih =>
    unfold directInferenceLoop
    rw [PlanRoom.next_inference]
    unfold plan.typing.Typer.try_least_loop.body
    by_cases active : top > 0#usize
    · have current : TMInv rp P D e0 bs0 (self,stack,top,none) := by
        obtain ⟨ok,cnt,dist,⟨empty,_⟩ | live⟩ := hinv
        · scalar_tac
        · exact ⟨ok,cnt,dist,.inr live⟩
      obtain ⟨⟨result,t1,frames1,⟨⟩⟩,run,progress⟩ :=
        tm_turn Nd hI hxidx hctx self stack top active current
      cases result with
      | Err => exact False.elim progress
      | Ok pair =>
        obtain ⟨n1,value⟩ := pair
        obtain ⟨writes,valid,less⟩ := progress
        rw [eq] at less
        obtain ⟨r,finish,out,same,typed,res,tail⟩ := ih _ less t1 frames1 n1 value valid rfl
        unfold directTurn at run
        simp only [active,ite_true,run,Std.bind_ok,uncurry]
        exact ⟨r,finish,out,same,typed,res,PlanRoom.loop_advance active writes tail⟩
    · simp only [active,ite_false,Std.bind_ok]
      obtain ⟨ok,_,_,⟨_,result⟩ | ⟨rs,e,bs,junk,st,_,_,len⟩⟩ := hinv
      · exact Spec'.of_ok ⟨answer,rfl,ok,result,PlanRoom.loop_done active⟩
      · obtain ⟨f,rest,rfl⟩ := st.cons_of
        simp at len
        scalar_tac

/-- `Typer::least`: the least type of an expression in a scope, or none. -/
theorem tm_least (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {D : Nat} {a : Ann}
    (self : plan.typing.Typer) (scope expr : Usize) {e : Expr} {bs : List Ty}
    (hctx : TMCtx e bs a) (hT : TyperOk rp P D self) (hcnt : TMScCnt P D e bs self.scopes.val)
    (hd : TMMemoDist self) (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hs : ScopeIdRep self.scopes.val scope.val bs) :
    Spec' (plan.typing.Typer.least self index rp scope expr)
      (fun r => TyperOk rp P D r.2 ∧ TMRes P ⟨D, bs⟩ e r.1 ∧
        PlanRoom.LeastWrites self index rp scope expr r.2 r.1) := by
  unfold plan.typing.Typer.least plan.typing.Typer.try_least
  obtain ⟨o, ho, hmo, hmiss⟩ := tm_recall self expr scope hT
  unfold directRecall at ho
  rw [ho]
  simp only [Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none =>
    obtain ⟨f,frame,hfe,hfs,hfk,hff,hf⟩ := tm_frame (P := P) (D := D)
      (scopes := self.scopes.val) self expr scope he hs
      (room_parts (P := P) (D := D) (e' := e) (bs' := bs) hctx ⟨[], by simp [walk]⟩).1
    have hnew : (alloc.vec.Vec.new plan.typing.Frame).val = [] := by simp
    obtain ⟨stack,push,hstack⟩ := Spec'.push (alloc.vec.Vec.new plan.typing.Frame) f
      (by rw [hnew]; simp; scalar_tac)
    rw [hnew,List.nil_append] at hstack
    suffices inv : TMInv rp P D e bs (self,stack,1#usize,none) by
      obtain ⟨⟨result,t,⟨⟩⟩,loopRun,out,eq,valid,res,writes⟩ :=
        tm_loop Nd hI hxidx hctx self stack 1#usize none inv
      change result = _ at eq
      subst result
      unfold directInferenceLoop at loopRun
      have enter : plan.typing.try_enter
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot plan.typing.Frame)
          (alloc.vec.Vec.new plan.typing.Frame) 0#usize f () = ok (.Ok (),stack,()) := by
        simp [plan.typing.try_enter,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          push,uncurry]
      simp only [frame,Std.bind_ok,enter,uncurry,
        loopRun,plan.types.copied]
      refine Spec'.of_ok ?_
      obtain ⟨hit,lookup,_⟩ := tm_recorded self expr scope hT
      have absent : hit = none := by
        cases hit with
        | none => rfl
        | some ty =>
          simp [plan.typing.Typer.try_recall,lookup,CopyTrace.cached_direct,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch] at ho
      subst hit
      exact ⟨valid,res,PlanRoom.least_miss lookup frame hstack writes⟩
    refine ⟨hT, hcnt, hd, Or.inr ⟨[f], e, bs, [], .one hf, ⟨List.pairwise_singleton _ _, ?_⟩,
      by simp [hstack], by simp⟩⟩
    intro g hg row hrow en hen
    simp only [List.mem_singleton] at hg
    subst hg
    rw [hfe] at hrow
    rw [hfs]
    exact hmiss rfl row hrow en hen
  | some r =>
    simp only [Std.bind_ok,uncurry,plan.types.copied]
    refine Spec'.of_ok ⟨hT, hmo r rfl e bs he hs,PlanRoom.least_hit
      ((hmo r rfl e bs he hs).cached_room hI.2.2.2.2.1.2.2.1 (tm_scopeWF hT hs)) ho⟩

/-- `Typer::new`: an empty typer. -/
theorem tm_new (rp : ir.program.Program) (definition : Usize) :
    ∃ typer : plan.typing.Typer, plan.typing.Typer.new definition = ok typer ∧
      typer.definition = definition ∧ typer.scopes.val = [] ∧
      TypeRows typer.memo.index rp.exprs.nodes.val.length typer.memo.rows.val.length ∧
      ∀ x, memoAt typer.memo x = none := by
  obtain ⟨index,hnew,empty,wf⟩ := spec_imp_exists TableSpec.new_spec
  simp only [plan.typing.Typer.new,plan.typing.Typer.try_new,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingInferenceBuffer.start,hnew,Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry,plan.types.copied]
  refine ⟨_,rfl,rfl,rfl,⟨wf,?_,?_,?_,?_⟩,?_⟩ <;> simp [memoAt,keyGet,empty]

open PlanRoom HeapSpec in
theorem tm_scope_loop (N : TypesNeeds) {rp : ir.program.Program} {P : Program} {D : Nat}
    {e0 : Expr} (self : plan.typing.Typer) (binders : Slice ir.syntax.Ty) {bsL : List Ty}
    (id i : Usize) (hT : TyperOk rp P D self) (hcnt : TMScCnt P D e0 bsL self.scopes.val)
    (hr : List.Forall₂ TyRep binders.val bsL) (hwf : ∀ T ∈ bsL, Ty.WF P D T)
    (hid : ScopeIdRep self.scopes.val id.val (bsL.drop i.val))
    (hi : i.val ≤ binders.val.length)
    (hroom : self.scopes.val.length + i.val + 2 < Usize.max)
    (counted : P.Counted) (cap : self.scopes.val.length + i.val ≤ nodeLimit) :
    ∃ root ready, directScope self binders () id i = ok (.Ok root,ready,()) ∧
      TyperOk rp P D ready ∧ TMScCnt P D e0 bsL ready.scopes.val ∧ ready.memo = self.memo ∧
      ScopeIdRep ready.scopes.val root.val bsL ∧ ScopeLoopWrites self binders id i ready root := by
  have hlen := hr.length_eq
  by_cases more : i > 0#usize
  · have pos : 0 < i.val := by scalar_tac
    obtain ⟨j,dec,hj⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have lt : j.val < binders.val.length := by scalar_tac
    have read := List.getElem?_eq_getElem lt
    have hrep := forall₂_getElem hr lt (by omega)
    have drop : bsL.drop j.val = bsL[j.val] :: bsL.drop i.val := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 2
      scalar_tac
    obtain ⟨⟨same,found⟩,search,eq,_⟩ := spec_imp_exists
      (push_loop_spec N.sameTy self id _ hT.2.1 hrep hid)
    change same = self at eq
    subst same
    obtain ⟨k,mid,push,_,memo,_,rep,okMid,cnt,length⟩ :=
      tm_push N.sameTy self id _ hT hid hrep (hwf _ (List.getElem_mem (by omega)))
        (fun _ rel => TMFun.tyRep_fun rel hrep) (by omega) hcnt
        (.inl ⟨j.val, by omega, drop.symm⟩)
    have room : mid.scopes.val.length + j.val + 2 < Usize.max := by
      change mid.scopes.val.length ≤ self.scopes.val.length + 1 at length
      scalar_tac
    obtain ⟨root,ready,call,valid,count,mem,scope,rest⟩ :=
      tm_scope_loop N mid binders k j okMid cnt hr hwf (by rw [drop]; exact rep) lt.le room
        counted (by scalar_tac)
    have step := bind_direct push
    unfold directBind at step
    refine ⟨root,ready,?_,valid,count,mem.trans memo,scope,
      scope_advance more dec read (bind_writes counted hrep
        (hwf _ (List.getElem_mem (by omega))) (by omega) search (by omega) push) rest⟩
    unfold directScope at call ⊢
    rw [nextBinder]
    simp only [plan.typing.Typer.try_scope_of_loop.body,more,ite_true,dec,bind_ok,
      slice_at j read,step,uncurry,core.result.Result.Insts.CoreOpsTry.branch,call]
  · have zero : i.val = 0 := by scalar_tac
    rw [zero,List.drop_zero] at hid
    refine ⟨id,self,?_,hT,hcnt,rfl,hid,scope_done more⟩
    unfold directScope
    rw [nextBinder]
    simp [plan.typing.Typer.try_scope_of_loop.body,more]
termination_by i.val
decreasing_by scalar_tac

/-- The typer of a scope: a new typer and the id of the binders. -/
theorem tm_start (N : TypesNeeds) {rp : ir.program.Program} {P : Program} {e0 : Expr}
    (s : plan.typing.Scope) {Γ : Scope} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (hblen : Γ.binders.length < nodeLimit) (counted : P.Counted) :
    ∃ typer, plan.typing.Typer.new s.definition = ok typer ∧
      ∃ root ready, PlanRoom.directScope typer s.binders.deref () 0#usize s.binders.deref.len =
        ok (.Ok root,ready,()) ∧ TyperOk rp P Γ.definition ready ∧
        TMScCnt P Γ.definition e0 Γ.binders ready.scopes.val ∧ TMMemoDist ready ∧
        ScopeIdRep ready.scopes.val root.val Γ.binders ∧
        PlanRoom.ScopeLoopWrites typer s.binders.deref 0#usize s.binders.deref.len ready root := by
  obtain ⟨typer, hnew, hdef, hsc, hml, hrows⟩ := tm_new rp s.definition
  refine ⟨typer, hnew, ?_⟩
  have hT : TyperOk rp P Γ.definition typer := by
    refine ⟨by rw [hdef]; exact hs.1, ?_, ⟨hml, ?_⟩⟩
    · intro i n hn
      rw [hsc] at hn
      simp at hn
    · intro x row hrow s' r hr
      simp [hrows] at hrow
  have hcnt : TMScCnt P Γ.definition e0 Γ.binders typer.scopes.val :=
    ⟨fun i j n m hn => by rw [hsc] at hn; simp at hn,
     fun i n hn => by rw [hsc] at hn; simp at hn⟩
  have hroom : typer.scopes.val.length + Γ.binders.length + 2 < Usize.max := by
    rw [hsc]
    have hnr := nodeLimit_room
    have hnl := nodeLimit_large
    simp
    omega
  have hr : List.Forall₂ TyRep s.binders.deref.val Γ.binders := by rw [deref_val]; exact hs.2
  have len : s.binders.deref.len.val = Γ.binders.length := by simpa [Slice.len] using hr.length_eq
  obtain ⟨root,ready,scope,hT1,hc1,hm1,hid,writes⟩ :=
    tm_scope_loop N typer s.binders.deref 0#usize s.binders.deref.len hT hcnt hr hΓ
      (by rw [len,List.drop_length]; exact ScopeIdRep.nil) (by simp [Slice.len])
      (by rw [len]; exact hroom) counted (by rw [len,hsc]; simp; omega)
  refine ⟨root,ready,scope,hT1,hc1,?_,hid,writes⟩
  intro x row hrow
  have hrow' : memoAt typer.memo x = some row := by rw [← hm1]; exact hrow
  simp [hrows] at hrow'

/-- `least_type`. -/
theorem tm_least_type_checked (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (s : plan.typing.Scope)
    (expr : Usize) {Γ : Scope} {e : Expr} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (he : ExprRep rp.exprs.nodes.val expr.val e) (hsize : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit)
    (hblen : Γ.binders.length < nodeLimit) :
    Spec' (plan.typing.least_with index rp s expr) (fun o => PlanRoom.InputWrites index rp s none expr o ∧
      match o with
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ e T
      | none => ∀ T, ¬ Typed P Γ e T) := by
  obtain ⟨a, hfit, hasz⟩ := hsize
  have hctx : TMCtx e Γ.binders a := ⟨hfit, hasz, hblen⟩
  obtain ⟨typer,hnew,root,ready,scope,hT,hc,hd,hid,setup⟩ :=
    tm_start Nd.types (rp := rp) (e0 := e) s hΓ hs hblen hI.2.2.2.2.1.2.2.1
  obtain ⟨⟨o,out⟩,call,_,res,run⟩ := tm_least Nd hI hxidx ready root expr hctx hT hc hd he hid
  refine ⟨o,PlanRoom.input_direct hnew scope call,PlanRoom.input_writes hnew setup run,?_⟩
  cases o <;> exact res

theorem tm_least_type (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (s : plan.typing.Scope)
    (expr : Usize) {Γ : Scope} {e : Expr} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (he : ExprRep rp.exprs.nodes.val expr.val e) (hsize : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit)
    (hblen : Γ.binders.length < nodeLimit) :
    Spec' (plan.typing.least_with index rp s expr) (fun o =>
      match o with
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ e T
      | none => ∀ T, ¬ Typed P Γ e T) := by
  exact Spec'.mono (tm_least_type_checked Nd hI hxidx s expr hΓ hs he hsize hblen)
    (fun _ result => result.2)

/-- `typed_as`. -/
theorem tm_typed_as (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (source : MemberSource rp index) (s : plan.typing.Scope)
    (expr : Usize) (ty : ir.syntax.Ty) {Γ : Scope} {e : Expr} {T : Ty} (hΓ : Scope.WF P Γ)
    (hs : ScopeRep s Γ) (he : ExprRep rp.exprs.nodes.val expr.val e) (hty : TyRep ty T)
    (hsize : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit) (hblen : Γ.binders.length < nodeLimit) :
    Spec' (plan.typing.typed_with index rp s expr ty) (fun b => b = true ↔ Typed P Γ e T) := by
  unfold plan.typing.typed_with
  refine Spec'.bind (tm_least_type Nd hI source s expr hΓ hs he hsize hblen) ?_
  intro value result
  cases value with
  | none =>
    refine Spec'.of_ok ?_
    constructor
    · intro h; cases h
    · intro typed; exact (result T typed).elim
  | some least =>
    obtain ⟨L,rep,principal⟩ := result
    obtain ⟨b,call,checked⟩ := check_type_proof Nd.types s.definition least ty hI hs.1 rep hty
    exact ⟨b,call,checked.trans (Typing.typedOfLeast_proof P Γ e L T hΓ principal).symm⟩

/-! ## The statements of `Specification/Link/Plan.lean` -/

theorem leastType_proof (Nd : TMNeeds) : Decide.leastType := by
  intro rp ra P A index source s expr Γ e hI hΓ hs he hsize hblen
  exact tm_least_type Nd hI source s expr hΓ hs he hsize hblen

theorem typedAs_proof (Nd : TMNeeds) : Decide.typedAs := by
  intro rp ra P A index source s expr ty Γ e T hI hΓ hs he hty hsize hblen
  exact tm_typed_as Nd hI source s expr ty hΓ hs he hty hsize hblen

end Lemma.Link
