module
public import Proofs.Steps.CursorElemsRule

/-! `junction_stop`, the first pass of `any` and `all`. A pass from 0 that
stops at the element `k` for want of an outcome has, for the place of every element before `k`, an
outcome that is not the absorbing boolean (`js_trace`). In a memo that has these outcomes, the pass
from 0 steps over those elements without a new cell (`js_replay`), so the rule stepped with the
cursor `k` gives what it gives with the cursor 0 (`quantifier_cursor`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

/-- The first pass of `any` and `all` from the element `j`: when it stops at the element `k` for want
of an outcome, the memo has an outcome for the place of every element from `j` to `k`, and none of
them is the absorbing boolean. -/
theorem js_trace {nodes : List ir.program.Node} {heap0 : eval.heap.Heap}
    {memo0 : eval.outcome.Memo} {es0 : List Entry} (hm : MemoReads nodes heap0 memo0 es0)
    (hprog : WfExprs nodes) (hroom : ListRoom heap0) (place : eval.outcome.Place)
    (v n : Usize) (body : eval.steps_lists.Body) (absorbing : Bool) (x : Value)
    (ts : List Ir.Thunk) (Φ : Frame) (op e : Expr)
    (hv : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hΦ : FrameRep nodes heap0 place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes body.expr.val e) :
    ∀ (d : Nat) (h : eval.heap.Heap) (j : Usize), n.val - j.val = d → j.val ≤ n.val →
      Grew nodes heap0 h (3 * j.val) →
      ∀ r, eval.steps_lists.junction_stop_loop h memo0 place { v, n } body absorbing j = ok r →
        HeapExtends heap0 r.2 ∧ ∀ q k, r.1 = .Err (q, k) → j.val ≤ k.val ∧ k.val < n.val ∧
          ∀ i (hi : i < ts.length), j.val ≤ i → i < k.val →
            ∃ O, Memo.ofEntries es0 ⟨Φ.extend op ts[i] (i + 1), e⟩ = some O ∧
              O.IsBool absorbing = false := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  intro d
  induction d with
  | zero =>
    intro h j hd hj hg r hr
    unfold eval.steps_lists.junction_stop_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.junction_stop_loop.body at hb
    have hnj : ¬ j < n := by
      intro hlt
      have : j.val < n.val := hlt
      omega
    simp only [hnj, ↓reduceIte] at hb
    rcases hcase with ⟨x', hx', -⟩ | hdone
    · rw [← Result.ok_injective hb] at hx'; cases hx'
    · rw [← Result.ok_injective hb] at hdone
      cases hdone
      exact ⟨hg.1, fun q k h => by cases h⟩
  | succ d ih =>
    intro h j hd hj hg r hr
    unfold eval.steps_lists.junction_stop_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.junction_stop_loop.body at hb
    have hjn : j < n := by
      show j.val < n.val
      omega
    have hjt : j.val < ts.length := by omega
    simp only [hjn, ↓reduceIte] at hb
    have hwf := hg.2.1
    have hr0 := pass_room hroom hg (by omega)
    obtain ⟨⟨t, h1⟩, hel, hg1, ht⟩ := spec_imp_exists
      (element_spec h v j x ts hwf (by omega) (heapExtends_value hg.1 hv) hts hjt)
    rw [hel] at hb
    simp only [bind_ok, uncurry] at hb
    obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
    rw [hi] at hb
    simp only [bind_ok] at hb
    have hg01 : Grew nodes heap0 h1 (3 * j.val + 2) := hg.trans hg1
    have hnat : WordRep i (j.val + 1) := hiv ▸ WordRep.of_val i
    obtain ⟨⟨q', h2⟩, hep, hg2, hq'⟩ := spec_imp_exists
      (element_place_spec h1 place.expr place.frame t i body.expr Φ op ts[j.val] (j.val + 1) e
        hg1.2.1 hprog (by have := hg01.2.2.1; have := hroom.slack; omega) (heapExtends_frame hg01.1 hΦ)
        hop ht hnat he)
    simp only at hg2 hq'
    simp only [hep, bind_ok, uncurry] at hb
    have hg02 : Grew nodes heap0 h2 (3 * (j.val + 1)) := (hg01.trans hg2).mono (by omega)
    obtain ⟨o, hget, hpost⟩ := spec_imp_exists
      (get_spec memo0 es0 (memoReadsMono hg02.1 hm) hg02.2.1 hprog q' _ hq')
    simp only [hget, bind_ok] at hb
    cases o with
    | none =>
      rcases hcase with ⟨x', hx', -⟩ | hdone
      · rw [← Result.ok_injective hb] at hx'; cases hx'
      · rw [← Result.ok_injective hb] at hdone
        cases hdone
        refine ⟨hg02.1, fun q k hqk => ?_⟩
        simp only [core.result.Result.Err.injEq, Prod.mk.injEq] at hqk
        obtain ⟨-, rfl⟩ := hqk
        exact ⟨le_rfl, by show j.val < n.val; omega, fun i _ h1 h2 => by omega⟩
    | some o1 =>
      cases hM : Memo.ofEntries es0 ⟨Φ.extend op ts[j.val] (j.val + 1), e⟩ with
      | none => rw [hM] at hpost; exact hpost.elim
      | some O =>
        rw [hM] at hpost
        simp only at hpost
        simp only [s1_is_bool h2 hpost absorbing, bind_ok] at hb
        cases hO : O.IsBool absorbing with
        | true =>
          simp only [hO, ↓reduceIte] at hb
          rcases hcase with ⟨x', hx', -⟩ | hdone
          · rw [← Result.ok_injective hb] at hx'; cases hx'
          · rw [← Result.ok_injective hb] at hdone
            cases hdone
            exact ⟨hg02.1, fun q k hqk => by cases hqk⟩
        | false =>
          simp only [hO, Bool.false_eq_true, ↓reduceIte] at hb
          rcases hcase with ⟨x', hx', hloop⟩ | hdone
          · rw [← Result.ok_injective hb] at hx'
            cases hx'
            obtain ⟨hext, hk⟩ := ih h2 i (by omega) (by omega) (by rw [hiv]; exact hg02) r hloop
            refine ⟨hext, fun q k hqk => ?_⟩
            obtain ⟨h1k, h2k, h3k⟩ := hk q k hqk
            refine ⟨by omega, h2k, fun i' hi' hji' hik => ?_⟩
            rcases Nat.lt_or_ge i' (j.val + 1) with hlt | hge
            · have : i' = j.val := by omega
              subst this
              exact ⟨O, hM, hO⟩
            · exact h3k i' hi' (by omega) hik
          · rw [← Result.ok_injective hb] at hdone; cases hdone

/-- The first pass of `any` and `all`, in a memo that has, for the place of every element before
`k`, an outcome that is not the absorbing boolean: from 0 it gives what it gives from `k`. -/
theorem js_replay {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hm : MemoReads nodes heap memo es)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (place : eval.outcome.Place) (v n : Usize) (body : eval.steps_lists.Body) (absorbing : Bool)
    (x : Value) (ts : List Ir.Thunk) (Φ : Frame) (op e : Expr)
    (hv : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes body.expr.val e) (k : Usize) (hk : k.val ≤ n.val)
    (hM : ∀ i (hi : i < ts.length), i < k.val →
      ∃ O, Memo.ofEntries es ⟨Φ.extend op ts[i] (i + 1), e⟩ = some O ∧
        O.IsBool absorbing = false) :
    eval.steps_lists.junction_stop heap memo place { v, n } body absorbing 0#usize =
      eval.steps_lists.junction_stop heap memo place { v, n } body absorbing k := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  unfold eval.steps_lists.junction_stop eval.steps_lists.junction_stop_loop
  apply cursor_loop_skip_usize _ (fun j => (heap, j)) k
  intro j hjk
  have hjt : j.val < ts.length := by omega
  have hjn : j < n := by
    show j.val < n.val
    omega
  obtain ⟨O, hO, hOb⟩ := hM j.val hjt hjk
  obtain ⟨⟨f0, hf0⟩, ⟨t0, ht0⟩⟩ := cursor_memo_elem hm.1 hO
  simp only
  unfold eval.steps_lists.junction_stop_loop.body
  simp only [hjn, ↓reduceIte]
  obtain ⟨⟨t, h1⟩, hel, hh1, ht⟩ := spec_imp_exists
    (element_found heap v j x ts hwf hv hts hjt ⟨t0, ht0⟩)
  simp only at hh1 ht
  subst hh1
  rw [hel]
  simp only [bind_ok, uncurry]
  obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
  rw [hi]
  simp only [bind_ok]
  have hnat : WordRep i (j.val + 1) := hiv ▸ WordRep.of_val i
  obtain ⟨⟨q, h2⟩, hep, hh2, hq⟩ := spec_imp_exists
    (element_place_found h1 place.expr place.frame t i body.expr Φ op ts[j.val] (j.val + 1) e hwf
      hprog hΦ hop ht hnat he ⟨f0, hf0⟩)
  simp only at hh2 hq
  subst hh2
  simp only [hep, bind_ok, uncurry]
  obtain ⟨o, hget, hpost⟩ := spec_imp_exists (get_spec memo es hm hwf hprog q _ hq)
  simp only [hget, bind_ok]
  rw [hO] at hpost
  cases o with
  | none => exact hpost.elim
  | some o1 =>
    simp only at hpost
    refine ⟨i, hiv, ?_⟩
    simp [s1_is_bool _ hpost absorbing, hOb]

theorem quantifier_cursor {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (place : eval.outcome.Place) (body : eval.steps_lists.Body) (absorbing : Bool)
    (Φ : Frame) (op le e : Expr) (q : eval.outcome.Place) (k : Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hl : ExprRep ctx.program.exprs.nodes.val body.l.val le)
    (he : ExprRep ctx.program.exprs.nodes.val body.expr.val e)
    (hrun : eval.steps_lists.step_quantifier heap0 memo0 place body absorbing 0#usize =
      ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps_lists.step_quantifier heap memo place body absorbing k =
      eval.steps_lists.step_quantifier heap memo place body absorbing 0#usize := by
  obtain ⟨hm0, hwf0, hprog⟩ := Lemma.Link.Lists.stepEnv_parts hE0
  obtain ⟨hm, hwf, -⟩ := Lemma.Link.Lists.stepEnv_parts hE
  unfold eval.steps_lists.step_quantifier at hrun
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
    | Ok _ => cursor_not_need hrest
    | Err qk =>
      obtain ⟨q', k'⟩ := qk
      simp only [ok.injEq, Prod.mk.injEq, eval.outcome.Stepped.Need.injEq] at hrest
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hrest
      obtain ⟨hext01, hk⟩ := js_trace hm0 hprog (listRoom_of_env hE0) place v n body absorbing x ts
        Φ op e hx0 hts hn hΦ hop he _ h0' 0#usize rfl (by simp) (by simpa using Grew.refl hwf0) _ hfm
      obtain ⟨-, hkn, hall⟩ := hk q' k' rfl
      have hext0 : HeapExtends h0' heap := heapExtends_trans hext01 hext
      have hMx := cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hM0
      obtain ⟨p', v', n', hlo', hx', hn'⟩ := cursor_operand1 hE place.frame body.l Φ le
        (heapExtends_frame hext0 hΦ) hl x ts hMx hts
      unfold eval.steps_lists.step_quantifier
      rw [hlo']
      simp only [bind_ok, uncurry]
      rw [js_replay hm hwf hprog (listRoom_of_env hE) place v' n' body absorbing x ts Φ op e hx' hts
        hn' (heapExtends_frame hext0 hΦ) hop he k' (by omega)
        (fun i hi hik => by
          obtain ⟨O, hO, hOb⟩ := hall i hi (by simp) hik
          exact ⟨O, cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hO, hOb⟩)]

end Lemma.Link.Cursor
