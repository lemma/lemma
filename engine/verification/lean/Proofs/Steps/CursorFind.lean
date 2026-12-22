module
public import Proofs.Steps.CursorJunction
public import Proofs.Steps.FindReads

/-! `find`. The rule reads the conditions in order and stops at the first
that is true, or that is no value; it needs a place either for a condition with no outcome, or when
forcing the element of the first true condition. Either way the conditions of the elements before
the cursor are false in the memo (`find_trace`), and with those the loop from 0 steps over them
without a new cell (`find_replay`), so the rule stepped with the cursor gives what it gives with the
cursor 0 (`find_cursor`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

local macro "read_done " h:ident : tactic => `(tactic| (
  obtain ⟨_, -, $h:ident⟩ := Lemma.Link.s1_bind_ok_inv $h
  obtain ⟨⟨r, _, _⟩, -, $h:ident⟩ := Lemma.Link.s1_bind_ok_inv $h
  cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at $h:ident))

/-- What `find` needs, after its loop has found a true condition: the element `k1` is forced, and
its place is needed with the cursor `k1`. -/
theorem find_found_need {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    {memo0 : eval.outcome.Memo} (fr ex cond : Usize) (p : eval.outcome.Place) (v n : Usize)
    (h : eval.heap.Heap) (k1 i : Usize) (x : Value) (ts : List Ir.Thunk)
    (hwf : WfHeap nodes h) (hlen : h.cells.val.length + 2 < Usize.max)
    (hv : ValueRep nodes h v.val x) (hts : x.asList? = some ts) (hk1 : k1.val < ts.length)
    (q : eval.outcome.Place) (k : Usize) (h' : eval.heap.Heap)
    (hr : eval.steps_lists.try_step_find_loop directFind (.Found k1) ctx.program ctx.annotations ctx.tables ctx.request h memo0 fr ex cond () p v n i =
      ok (.Ok (.Need q k), h', ())) :
    k = k1 ∧ HeapExtends h h' := by
  unfold eval.steps_lists.try_step_find_loop at hr
  obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
  unfold eval.steps_lists.try_step_find_loop.body at hb
  simp only at hb
  obtain ⟨⟨t, h1⟩, hel, hg1, -⟩ := spec_imp_exists (element_spec h v k1 x ts hwf hlen hv hts hk1)
  rw [hel] at hb
  simp only [bind_ok, uncurry] at hb
  rcases hcase with ⟨x', rfl, -⟩ | rfl
  · cursor_not_need hb
  · obtain ⟨f, hf, hb⟩ := Lemma.Link.s1_bind_ok_inv hb
    cases f with
    | Ok value => read_done hb
    | Err q' =>
      obtain ⟨value,read,hb⟩ := Lemma.Link.s1_bind_ok_inv hb
      cases value with
      | some o => read_done hb
      | none =>
        cases ok_injective hb
        exact ⟨rfl,hg1.1⟩

/-- `find`, after its loop has found a condition that is no value: it needs no place. -/
theorem find_novalue_need (ctx : eval.context.Ctx) {memo0 : eval.outcome.Memo}
    (fr ex cond : Usize) (p : eval.outcome.Place) (v n : Usize) (h : eval.heap.Heap)
    (k1 i : Usize) (o : eval.outcome.Outcome) (q : eval.outcome.Place) (k : Usize)
    (h' : eval.heap.Heap)
    (hr : eval.steps_lists.try_step_find_loop directFind (.NoValue k1 o) ctx.program ctx.annotations ctx.tables ctx.request h memo0 fr ex cond () p v n i =
      ok (.Ok (.Need q k), h', ())) : False := by
  unfold eval.steps_lists.try_step_find_loop at hr
  obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
  unfold eval.steps_lists.try_step_find_loop.body at hb
  simp only at hb
  rcases hcase with ⟨x', rfl, -⟩ | rfl
  · cursor_not_need hb
  · read_done hb

/-- The loop of `find` from the element `j`, with no condition found yet: when it needs a place with
the cursor `k`, the condition of every element from `j` to `k` is false in the memo. -/
theorem find_trace {nodes : List ir.program.Node} (ctx : eval.context.Ctx) {heap0 : eval.heap.Heap}
    {memo0 : eval.outcome.Memo} {es0 : List Entry} (hm : MemoReads nodes heap0 memo0 es0)
    (hprog : WfExprs nodes) (hroom : ListRoom heap0) (place : eval.outcome.Place)
    (cond : Usize) (p : eval.outcome.Place) (v n : Usize) (x : Value)
    (ts : List Ir.Thunk) (Φ : Frame) (op e : Expr)
    (hv : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hΦ : FrameRep nodes heap0 place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes cond.val e) :
    ∀ (d : Nat) (h : eval.heap.Heap) (j : Usize), n.val - j.val = d → j.val ≤ n.val →
      Grew nodes heap0 h (3 * j.val) →
      ∀ q k h', eval.steps_lists.try_step_find_loop directFind .Nothing ctx.program ctx.annotations ctx.tables ctx.request h memo0 place.frame place.expr cond ()
          p v n j = ok (.Ok (.Need q k), h', ()) →
        HeapExtends heap0 h' ∧ j.val ≤ k.val ∧ k.val < n.val ∧
          ∀ i (hi : i < ts.length), j.val ≤ i → i < k.val →
            ∃ O, Memo.ofEntries es0 ⟨Φ.extend op ts[i] (i + 1), e⟩ = some O ∧
              O.IsBool true = false ∧ O.IsBool false = true := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  intro d
  induction d with
  | zero =>
    intro h j hd hj hg q k h' hr
    unfold eval.steps_lists.try_step_find_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.try_step_find_loop.body at hb
    have hnj : ¬ j < n := by
      intro hlt
      have : j.val < n.val := hlt
      omega
    simp only [hnj, ↓reduceIte] at hb
    rcases hcase with ⟨x', rfl, -⟩ | rfl
    · cursor_not_need hb
    · obtain ⟨⟨r,_,_⟩,-,hb⟩ := Lemma.Link.s1_bind_ok_inv hb
      cases r with
      | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hb
      | Ok reads =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at hb
        obtain ⟨⟨o,_,_⟩,-,hb⟩ := Lemma.Link.s1_bind_ok_inv hb
        cases o <;> simp [uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hb
  | succ d ih =>
    intro h j hd hj hg q k h' hr
    unfold eval.steps_lists.try_step_find_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.try_step_find_loop.body at hb
    have hjn : j < n := by
      show j.val < n.val
      omega
    have hjt : j.val < ts.length := by omega
    simp only [hjn, ↓reduceIte] at hb
    have hwf := hg.2.1
    have hr0 := pass_room hroom hg (by omega)
    obtain ⟨⟨t, h1⟩, hel, hg1, ht⟩ := spec_imp_exists
      (element_spec h v j x ts hwf (by omega) (heapExtends_value hg.1 hv) hts hjt)
    obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
    have hg01 : Grew nodes heap0 h1 (3 * j.val + 2) := hg.trans hg1
    have hnat : WordRep i (j.val + 1) := hiv ▸ WordRep.of_val i
    obtain ⟨⟨f, h2⟩, hfe, hg2, hf⟩ := spec_imp_exists
      (frame_extend_spec h1 place.frame place.expr t i Φ op ts[j.val] (j.val + 1) hg1.2.1
        hprog (by have := hg01.2.2.1; have := hroom.slack; omega) (heapExtends_frame hg01.1 hΦ)
        hop ht hnat)
    simp only at hg2 hf
    have row := direct_body (p := place) (q := ⟨f,cond⟩) (e := cond)
      (h₂ := h2) hel hi (by simp [eval.reads.element_place,hfe,uncurry])
    simp only [row,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at hb
    have hg02 : Grew nodes heap0 h2 (3 * (j.val + 1)) := (hg01.trans hg2).mono (by omega)
    have hq' : PlaceRep nodes h2 ⟨f, cond⟩ ⟨Φ.extend op ts[j.val] (j.val + 1), e⟩ := ⟨hf, he⟩
    obtain ⟨o, hget, hpost⟩ := spec_imp_exists
      (get_spec memo0 es0 (memoReadsMono hg02.1 hm) hg02.2.1 hprog _ _ hq')
    simp only [hget, bind_ok] at hb
    cases o with
    | none =>
      rcases hcase with ⟨x', rfl, -⟩ | rfl
      · cursor_not_need hb
      · cases ok_injective hb
        exact ⟨hg02.1, le_rfl, by show j.val < n.val; omega, fun i _ h1 h2 => by omega⟩
    | some o1 =>
      cases hM : Memo.ofEntries es0 ⟨Φ.extend op ts[j.val] (j.val + 1), e⟩ with
      | none => rw [hM] at hpost; exact hpost.elim
      | some O =>
        rw [hM] at hpost
        simp only at hpost
        simp only [s1_is_bool h2 hpost true, s1_is_bool h2 hpost false, bind_ok] at hb
        rcases hcase with ⟨x', rfl, hloop⟩ | rfl
        · cases hT : O.IsBool true with
          | true =>
            simp only [hT, ↓reduceIte, ok.injEq, cont.injEq] at hb
            subst hb
            have hk := find_found_need ctx place.frame place.expr cond p v n h2 j i x ts hg02.2.1
              (by have := hg02.2.2.1; have := hroom.slack; omega) (heapExtends_value hg02.1 hv) hts hjt
              q k h' hloop
            obtain ⟨hkj, hext⟩ := hk
            refine ⟨heapExtends_trans hg02.1 hext, by rw [hkj], by rw [hkj]; exact hjn,
              fun i _ h1 h2 => ?_⟩
            rw [hkj] at h2
            omega
          | false =>
            cases hF : O.IsBool false with
            | true =>
              simp only [hT, hF, Bool.false_eq_true, ↓reduceIte, ok.injEq,
                cont.injEq] at hb
              subst hb
              obtain ⟨hext, h1k, h2k, h3k⟩ :=
                ih h2 i (by omega) (by omega) (by rw [hiv]; exact hg02) q k h' hloop
              refine ⟨hext, by omega, h2k, fun i' hi' hji' hik => ?_⟩
              rcases Nat.lt_or_ge i' (j.val + 1) with hlt | hge
              · have : i' = j.val := by omega
                subst this
                exact ⟨O, hM, hT, hF⟩
              · exact h3k i' hi' (by omega) hik
            | false =>
              simp only [hT, hF, Bool.false_eq_true, ↓reduceIte] at hb
              cases o1 with
              | Val => simp at hb
              | Violation =>
                cases ok_injective hb
                exact (find_novalue_need ctx _ _ _ _ _ _ _ _ _ _ _ _ _ hloop).elim
        · cursor_not_need hb

/-- The loop of `find`, in a memo in which the condition of every element before `k` is false: from
0 it gives what it gives from `k`. -/
theorem find_replay {nodes : List ir.program.Node} (ctx : eval.context.Ctx) {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hm : MemoReads nodes heap memo es)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (place : eval.outcome.Place) (cond : Usize) (p : eval.outcome.Place) (v n : Usize)
    (x : Value) (ts : List Ir.Thunk) (Φ : Frame) (op e : Expr)
    (hv : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes cond.val e) (k : Usize) (hk : k.val ≤ n.val)
    (hM : ∀ i (hi : i < ts.length), i < k.val →
      ∃ O, Memo.ofEntries es ⟨Φ.extend op ts[i] (i + 1), e⟩ = some O ∧
        O.IsBool true = false ∧ O.IsBool false = true) :
    eval.steps_lists.try_step_find_loop directFind .Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo place.frame place.expr cond () p v n
        0#usize =
      eval.steps_lists.try_step_find_loop directFind .Nothing ctx.program ctx.annotations ctx.tables ctx.request heap memo place.frame place.expr cond () p v n k := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  unfold eval.steps_lists.try_step_find_loop
  apply cursor_loop_skip_usize _ (fun j => (eval.steps_lists.FindStop.Nothing, heap, (), j)) k
  intro j hjk
  have hjt : j.val < ts.length := by omega
  have hjn : j < n := by
    show j.val < n.val
    omega
  obtain ⟨O, hO, hT, hF⟩ := hM j.val hjt hjk
  obtain ⟨⟨f0, hf0⟩, ⟨t0, ht0⟩⟩ := cursor_memo_elem hm.1 hO
  simp only
  unfold eval.steps_lists.try_step_find_loop.body
  simp only [hjn, ↓reduceIte]
  obtain ⟨⟨t, h1⟩, hel, hh1, ht⟩ := spec_imp_exists
    (element_found heap v j x ts hwf hv hts hjt ⟨t0, ht0⟩)
  simp only at hh1 ht
  subst hh1
  obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
  have hnat : WordRep i (j.val + 1) := hiv ▸ WordRep.of_val i
  obtain ⟨⟨f, h2⟩, hfe, hh2, hf⟩ := spec_imp_exists
    (frame_extend_found h1 place.frame place.expr t i Φ op ts[j.val] (j.val + 1) hwf hprog hΦ hop
      ht hnat ⟨f0, hf0⟩)
  simp only at hh2 hf
  subst hh2
  have row := direct_body (p := place) (q := ⟨f,cond⟩) (e := cond)
    (h₂ := h2) hel hi (by simp [eval.reads.element_place,hfe,uncurry])
  simp only [row,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨o, hget, hpost⟩ := spec_imp_exists
    (get_spec memo es hm hwf hprog ⟨f, cond⟩ ⟨Φ.extend op ts[j.val] (j.val + 1), e⟩ ⟨hf, he⟩)
  simp only [hget, bind_ok]
  rw [hO] at hpost
  cases o with
  | none => exact hpost.elim
  | some o1 =>
    simp only at hpost
    refine ⟨i, hiv, ?_⟩
    simp [s1_is_bool _ hpost true, s1_is_bool _ hpost false, hT, hF]

theorem find_cursor {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (place : eval.outcome.Place) (l cond : Usize)
    (Φ : Frame) (op le e : Expr) (q : eval.outcome.Place) (k : Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le)
    (he : ExprRep ctx.program.exprs.nodes.val cond.val e)
    (hrun : eval.steps_lists.step_find ctx heap0 memo0 place l cond 0#usize =
      ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps_lists.step_find ctx heap memo place l cond k =
      eval.steps_lists.step_find ctx heap memo place l cond 0#usize := by
  obtain ⟨hm0, hwf0, hprog⟩ := Lemma.Link.Lists.stepEnv_parts hE0
  obtain ⟨hm, hwf, -⟩ := Lemma.Link.Lists.stepEnv_parts hE
  unfold eval.steps_lists.step_find eval.steps_lists.try_step_find at hrun
  obtain ⟨⟨answer,finalHeap,⟨⟩⟩,run,eq⟩ := Lemma.Link.s1_bind_ok_inv hrun
  cases answer with
  | Err => simp [uncurry] at eq
  | Ok answer =>
  cases ok_injective eq
  obtain ⟨⟨lr, h0'⟩, hlo, hrest⟩ := Lemma.Link.s1_bind_ok_inv run
  obtain ⟨hh0, hel⟩ := cursor_operand0 hE0 place.frame l Φ le hΦ hl _ hlo
  simp only at hh0
  subst hh0
  simp only [uncurry] at hrest
  cases lr with
  | Need p =>
    cases ok_injective hrest
    rfl
  | Pass p o =>
    obtain ⟨v,fresh,-⟩ := direct_one_read p
    simp [fresh,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at hrest
  | Elements p v n =>
    obtain ⟨x, ts, hM0, hx0, hts, hn⟩ := hel p v n rfl
    simp only at hrest
    obtain ⟨hext01, -, hkn, hall⟩ := find_trace ctx hm0 hprog (listRoom_of_env hE0) place cond p v n
      x ts Φ op e hx0 hts hn hΦ hop he _ h0' 0#usize rfl (by simp)
      (by simpa using Grew.refl hwf0) q k heap1 hrest
    have hext0 : HeapExtends h0' heap := heapExtends_trans hext01 hext
    have hMx := cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hM0
    obtain ⟨p', v', n', hlo', hx', hn'⟩ := cursor_operand1 hE place.frame l Φ le
      (heapExtends_frame hext0 hΦ) hl x ts hMx hts
    unfold eval.steps_lists.step_find eval.steps_lists.try_step_find
    simp only [hlo']
    simp only [bind_ok, uncurry]
    rw [find_replay ctx hm hwf hprog (listRoom_of_env hE) place cond p' v' n' x ts Φ op e hx' hts
      hn' (heapExtends_frame hext0 hΦ) hop he k (by omega)
      (fun i hi hik => by
        obtain ⟨O, hO, hT, hF⟩ := hall i hi (by simp) hik
        exact ⟨O, cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hO, hT, hF⟩)]

end Lemma.Link.Cursor
