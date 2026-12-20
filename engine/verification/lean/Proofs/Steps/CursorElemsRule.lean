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
theorem cursor_memo_ne {nodes : List ir.program.Node} {heap0 heap : eval.heap.Heap}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (h0 : MemoEntriesRep nodes heap0 memo0 es0) (h : MemoEntriesRep nodes heap memo es)
    (hext : HeapExtends heap0 heap) (hp : memo0.entries.val <+: memo.entries.val) {x : Place}
    (hx : Memo.ofEntries es0 x ≠ none) : Memo.ofEntries es x ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hx
  rw [cursor_memo_ext h0 h hext hp x o ho]
  simp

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
  obtain ⟨hm0, hwf0, hprog⟩ := Lemma.Link.Lists.stepEnv_parts hE0
  obtain ⟨hm, hwf, -⟩ := Lemma.Link.Lists.stepEnv_parts hE
  unfold eval.steps_lists.step_elementwise at hrun
  obtain ⟨⟨lr, h0'⟩, hlo, hrest⟩ := Lemma.Link.s1_bind_ok_inv hrun
  obtain ⟨hh0, hel⟩ := cursor_operand0 hE0 place.frame body.l Φ le hΦ hl _ hlo
  simp only at hh0
  subst hh0
  simp only [uncurry] at hrest
  cases lr with
  | Need p =>
    simp only [ok.injEq, Prod.mk.injEq, eval.outcome.Stepped.Need.injEq] at hrest
    rw [← hrest.1.2]
  | Pass p o => cursor_not_need hrest
  | Elements p v n =>
    obtain ⟨x, ts, hM0, hx0, hts, hn⟩ := hel p v n rfl
    obtain ⟨⟨o, heap2⟩, hfm, hrest⟩ := Lemma.Link.s1_bind_ok_inv hrest
    simp only [uncurry] at hrest
    cases o with
    | none => cursor_not_need hrest
    | some qk =>
      obtain ⟨q', k'⟩ := qk
      simp only [ok.injEq, Prod.mk.injEq, eval.outcome.Stepped.Need.injEq] at hrest
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hrest
      obtain ⟨hext01, hk⟩ := fm_trace hm0 hprog (listRoom_of_env hE0) place v n body.expr x ts Φ op e
        hx0 hts hn hΦ hop he _ h0' 0#usize rfl (by simp) (by simpa using Grew.refl hwf0) _ hfm
      obtain ⟨-, hkn, hall⟩ := hk q' k' rfl
      have hext0 : HeapExtends h0' heap := heapExtends_trans hext01 hext
      have hMx := cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hM0
      obtain ⟨p', v', n', hlo', hx', hn'⟩ := cursor_operand1 hE place.frame body.l Φ le
        (heapExtends_frame hext0 hΦ) hl x ts hMx hts
      unfold eval.steps_lists.step_elementwise
      rw [hlo']
      simp only [bind_ok, uncurry]
      rw [fm_replay hm hwf hprog (listRoom_of_env hE) place v' n' body.expr x ts Φ op e hx' hts hn'
        (heapExtends_frame hext0 hΦ) hop he k' (by omega)
        (fun i hi hik => cursor_memo_ne hm0.1 hm.1 hext0 hpre (hall i hi (by simp) hik))]

end Lemma.Link.Cursor
