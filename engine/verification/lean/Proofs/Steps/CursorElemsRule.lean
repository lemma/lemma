module
public import Proofs.Steps.CursorElems

/-! The rule of `filter`, `sort`, `sum` and `product` stepped with the cursor
of its `Need`, in a heap and a memo that extend those of the `Need`, gives what it gives with the
cursor 0. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

/-- What the memo of a `Need` has, the memo after it has. -/
theorem bodies_cursor {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (place : eval.outcome.Place) (body : eval.steps_lists.Body) (absorbing : Option Bool)
    (Φ : Frame) (op le e : Expr) (q : eval.outcome.Place) (k : Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hl : ExprRep ctx.program.exprs.nodes.val body.l.val le)
    (he : ExprRep ctx.program.exprs.nodes.val body.expr.val e)
    (hrun : eval.steps_lists.read_bodies directMap (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _) heap0 memo0 place body absorbing 0#usize () =
      ok (.Ok (.Return (.Need q k)), heap1, ()))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps_lists.read_bodies directMap (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _) heap memo place body absorbing k () =
      eval.steps_lists.read_bodies directMap (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _) heap memo place body absorbing 0#usize () := by
  obtain ⟨hm0, hwf0, hprog⟩ := Lemma.Link.Lists.stepEnv_parts hE0
  obtain ⟨hm, hwf, -⟩ := Lemma.Link.Lists.stepEnv_parts hE
  unfold eval.steps_lists.read_bodies at hrun
  obtain ⟨⟨lr, h0'⟩, hlo, hrest⟩ := Lemma.Link.s1_bind_ok_inv hrun
  obtain ⟨hh0, hel⟩ := cursor_operand0 hE0 place.frame body.l Φ le hΦ hl _ hlo
  simp only at hh0
  subst hh0
  simp only [uncurry] at hrest
  cases lr with
  | Need p =>
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, eval.steps_lists.Bodies.Return.injEq, eval.outcome.Stepped.Need.injEq] at hrest
    rw [← hrest.1.2]
  | Pass p o =>
    obtain ⟨_,hr,_⟩ := direct_one_read p
    simp [hr,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at hrest
  | Elements p v n =>
    obtain ⟨x, ts, hM0, hx0, hts, hn⟩ := hel p v n rfl
    obtain ⟨⟨scan, heap2,u⟩, hfm, hrest⟩ := Lemma.Link.s1_bind_ok_inv hrest
    simp only [uncurry] at hrest
    cases scan with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hrest
    | Ok o =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at hrest
    cases o with
    | Ok stop =>
      obtain ⟨_,_,hrest⟩ := Lemma.Link.s1_bind_ok_inv hrest
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry] at hrest
      obtain ⟨_,_,hrest⟩ := Lemma.Link.s1_bind_ok_inv hrest
      cases absorbing <;>
        simp only [core.option.Option.is_none,Option.isNone_some,Option.isNone_none,
          Bool.false_eq_true,ite_false,ite_true] at hrest
      all_goals
        obtain ⟨⟨⟨_,_,_⟩,_⟩,_,eq⟩ := Lemma.Link.s1_bind_ok_inv hrest
        simp [uncurry] at eq
    | Err qk =>
      obtain ⟨q', k'⟩ := qk
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, eval.steps_lists.Bodies.Return.injEq, eval.outcome.Stepped.Need.injEq] at hrest
      obtain ⟨⟨-, rfl⟩, rfl,-⟩ := hrest
      obtain ⟨hext01, hk⟩ := js_trace hm0 hprog (listRoom_of_env hE0) place v n body absorbing x ts
        Φ op e hx0 hts hn hΦ hop he _ h0' 0#usize rfl (by simp) (by simpa using Grew.refl hwf0) _ hfm
      obtain ⟨-, hkn, hall⟩ := hk q' k' rfl
      have hext0 : HeapExtends h0' heap := heapExtends_trans hext01 hext
      have hMx := cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hM0
      obtain ⟨p', v', n', hlo', hx', hn'⟩ := cursor_operand1 hE place.frame body.l Φ le
        (heapExtends_frame hext0 hΦ) hl x ts hMx hts
      unfold eval.steps_lists.read_bodies
      rw [hlo']
      simp only [bind_ok, uncurry]
      rw [js_replay hm hwf hprog (listRoom_of_env hE) place v' n' body absorbing x ts Φ op e hx' hts
        hn' (heapExtends_frame hext0 hΦ) hop he k' (by omega)
        (fun i hi hik => by
          obtain ⟨O, hO, hOb⟩ := hall i hi (by simp) hik
          exact ⟨O, cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hO, hOb⟩)]

theorem elementwise_cursor {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (place : eval.outcome.Place) (body : eval.steps_lists.Body) (kind : eval.steps_lists.Kind)
    (Φ : Frame) (op le e : Expr) (q : eval.outcome.Place) (k : Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hl : ExprRep ctx.program.exprs.nodes.val body.l.val le)
    (he : ExprRep ctx.program.exprs.nodes.val body.expr.val e)
    (hrun : eval.steps_lists.step_elementwise ctx heap0 memo0 place body kind 0#usize =
      ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps_lists.step_elementwise ctx heap memo place body kind k =
      eval.steps_lists.step_elementwise ctx heap memo place body kind 0#usize := by
  unfold eval.steps_lists.step_elementwise at hrun ⊢
  obtain ⟨⟨b,h,u⟩,run,eq⟩ := Lemma.Link.s1_bind_ok_inv hrun
  cases b with
  | Err => simp [uncurry] at eq
  | Ok b =>
  cases b with
  | Return step =>
    cases ok_injective eq
    rw [bodies_cursor place body none Φ op le e q k hE0 hE hΦ hop hl he run hext hpre]
  | Ready ts reads os =>
    simp only [uncurry] at eq
    cursor_not_need eq

end Lemma.Link.Cursor
