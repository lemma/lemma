module
public import Proofs.Steps.GivenStable
public import Proofs.Steps.GivenAmountLoopEq

/-! `reads_top` from a cursor. The first pass over the items of a list starts at
the cursor; the items before it are read again by the pass from 0. When each of them gives `Done` and
leaves the heap, the pass from the cursor is the pass from 0 (`gvc_reads_top_cursor`).

An item that gave `Done` in a heap and a memo gives `Done` again, and leaves the heap, in a well
formed heap that extends the heap it left and a memo that extends the memo
(`Replay.runs_reads_elem`). So `step_given` from the cursor of a `Need` that its run from 0 gave is
`step_given` from 0, in a heap that extends the heap that run left and a memo that extends its memo
(`givenCursorAt_proof`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The body of the first pass at an item that gives `Done` and leaves the heap: the next item, in
the same heap. -/
theorem gvc_body_done {p : ir.program.Program} {a : ir.annotations.Annotations}
    {tb : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal}
    {v1 : alloc.vec.Vec (Usize × Usize)} {v2 : alloc.vec.Vec Usize}
    {memo : eval.outcome.Memo} {known : eval.given.KnownPaths} {i i1 i2 i3 : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} {t : Usize}
    (ht : t.val < items.val.length)
    {u : Usize} (hu : items.val[t.val]? = some u)
    (hd : ∃ (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
      eval.given.reads_elem
        { program := p, annotations := a, tables := tb,
          request := { values := v, entries := v1, first := v2 } } heap memo known
        { frame := i, «instance» := i1, definition := i2, label := i3, ty := .List e } e1
        u = ok (.Done rs o, heap)) :
    ∃ t' : Usize, t'.val = t.val + 1 ∧
      eval.given.reads_top_loop0.body p a tb v v1 v2 memo known i i1 i2 i3 e items e1 heap t =
        ok (ControlFlow.cont (heap, t')) := by
  obtain ⟨rs, o, hrun⟩ := hd
  have hcmp : t < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
  obtain ⟨t', ht', htv⟩ : ∃ t' : Usize, t + 1#usize = ok t' ∧ t'.val = t.val + 1 := by
    have : (t + 1#usize) ⦃ z => z.val = t.val + 1 ⦄ := by
      have : t.val + 1 ≤ Usize.max := by
        have := items.property; simp only [alloc.vec.Vec.len] at hcmp; scalar_tac
      step*
    exact spec_imp_exists this
  refine ⟨t', htv, ?_⟩
  unfold eval.given.reads_top_loop0.body
  simp only [hcmp, ↓reduceIte]
  rw [Lemma.Link.HeapSpec.vec_index_ok hu]
  simp only [bind_ok]
  rw [hrun]
  simp [eval.given.split, ht']

/-- The body of the first pass after the last item does not depend on the cursor. -/
theorem gvc_body_end {p : ir.program.Program} {a : ir.annotations.Annotations}
    {tb : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal}
    {v1 : alloc.vec.Vec (Usize × Usize)} {v2 : alloc.vec.Vec Usize}
    {memo : eval.outcome.Memo} {known : eval.given.KnownPaths} {i i1 i2 i3 : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} {t t' : Usize}
    (ht : items.val.length ≤ t.val) (ht' : items.val.length ≤ t'.val) :
    eval.given.reads_top_loop0.body p a tb v v1 v2 memo known i i1 i2 i3 e items e1 heap t =
      eval.given.reads_top_loop0.body p a tb v v1 v2 memo known i i1 i2 i3 e items e1 heap t' := by
  have h1 : ¬ (t < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
  have h2 : ¬ (t' < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
  unfold eval.given.reads_top_loop0.body
  simp only [h1, h2, ↓reduceIte]

/-- The first pass from the item `j` reaches the item `m` in the same heap when every item from `j`
to `m` gives `Done` and leaves the heap. -/
theorem gvc_loop_skip {p : ir.program.Program} {a : ir.annotations.Annotations}
    {tb : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal}
    {v1 : alloc.vec.Vec (Usize × Usize)} {v2 : alloc.vec.Vec Usize}
    {memo : eval.outcome.Memo} {known : eval.given.KnownPaths} {i i1 i2 i3 : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} {m : Nat}
    (hm : m ≤ items.val.length)
    (hdone : ∀ (j : Nat) (u : Usize), items.val[j]? = some u → j < m →
      ∃ (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
        eval.given.reads_elem
          { program := p, annotations := a, tables := tb,
            request := { values := v, entries := v1, first := v2 } } heap memo known
          { frame := i, «instance» := i1, definition := i2, label := i3, ty := .List e } e1 u =
          ok (.Done rs o, heap)) :
    ∀ (n : Nat) (j : Usize), j.val + n = m →
      ∃ t : Usize, t.val = m ∧
        eval.given.reads_top_loop0 p a tb v v1 v2 heap memo known i i1 i2 i3 e items e1 j =
          eval.given.reads_top_loop0 p a tb v v1 v2 heap memo known i i1 i2 i3 e items e1 t := by
  intro n
  induction n with
  | zero => intro j hj; exact ⟨j, by omega, rfl⟩
  | succ n ih =>
    intro j hj
    have hjl : j.val < items.val.length := by omega
    obtain ⟨t', ht', hb⟩ := gvc_body_done (p := p) (a := a) (v := v) (v1 := v1) (memo := memo)
      (i := i) (i1 := i1) (i2 := i2) (i3 := i3) (e := e) (e1 := e1) (heap := heap) hjl
      (List.getElem?_eq_getElem hjl) (hdone j.val _ (List.getElem?_eq_getElem hjl) (by omega))
    obtain ⟨t, htm, heq⟩ := ih t' (by omega)
    refine ⟨t, htm, ?_⟩
    unfold eval.given.reads_top_loop0
    rw [Lemma.Link.Cursor.cursor_loop_cont _ _ _ hb]
    unfold eval.given.reads_top_loop0 at heq
    exact heq

/-- The first pass from the cursor `k` is the first pass from 0 when every item before `k` gives
`Done` and leaves the heap. -/
theorem gvc_top_loop_cursor {p : ir.program.Program} {a : ir.annotations.Annotations}
    {tb : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal}
    {v1 : alloc.vec.Vec (Usize × Usize)} {v2 : alloc.vec.Vec Usize}
    {memo : eval.outcome.Memo} {known : eval.given.KnownPaths} {i i1 i2 i3 : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} (k : Usize)
    (hdone : ∀ (j : Nat) (u : Usize), items.val[j]? = some u → j < k.val →
      ∃ (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
        eval.given.reads_elem
          { program := p, annotations := a, tables := tb,
            request := { values := v, entries := v1, first := v2 } } heap memo known
          { frame := i, «instance» := i1, definition := i2, label := i3, ty := .List e } e1 u =
          ok (.Done rs o, heap)) :
    eval.given.reads_top_loop0 p a tb v v1 v2 heap memo known i i1 i2 i3 e items e1 k =
      eval.given.reads_top_loop0 p a tb v v1 v2 heap memo known i i1 i2 i3 e items e1 0#usize := by
  by_cases hk : k.val ≤ items.val.length
  · obtain ⟨t, ht, heq⟩ := gvc_loop_skip (m := k.val) hk hdone k.val 0#usize (by simp)
    have : t = k := UScalar.eq_of_val_eq ht
    subst this
    exact heq.symm
  · obtain ⟨t, ht, heq⟩ := gvc_loop_skip (m := items.val.length) le_rfl
      (fun j u hu hj => hdone j u hu (by omega)) items.val.length 0#usize (by simp)
    rw [heq]
    unfold eval.given.reads_top_loop0
    rw [ga_loop_eq, ga_loop_eq]
    dsimp only
    rw [gvc_body_end (t := k) (t' := t) (by omega) (by omega)]

/-- `reads_top` from the cursor `k` is `reads_top` from 0 when, for a list, every item before `k`
gives `Done` and leaves the heap. -/
theorem gvc_reads_top_cursor (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (known : eval.given.KnownPaths) (s : eval.given.Sup) (id : Usize)
    (k : Usize)
    (hdone : ∀ (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (j : Nat) (u : Usize),
      s.ty = .List e → ctx.request.values.val[id.val]? = some (.List items) →
      items.val[j]? = some u → j < k.val →
      ∃ (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
        eval.given.reads_elem ctx heap memo known s e u = ok (.Done rs o, heap)) :
    eval.given.reads_top ctx heap memo known s id k = eval.given.reads_top ctx heap memo known s id 0#usize := by
  obtain ⟨p, a, tb, rq⟩ := ctx
  obtain ⟨v, v1, v2⟩ := rq
  obtain ⟨f, i1, d, lb, ty⟩ := s
  unfold eval.given.reads_top
  cases hget : v.val[id.val]? with
  | none =>
    have hf : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.request.ReqVal) v id =
        fail .arrayOutOfBounds := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hget]
    simp only [hf, bind_fail]
  | some rv =>
    simp only [Lemma.Link.HeapSpec.vec_index_ok hget, bind_ok]
    congr 1
    funext b
    split
    · cases ty with
      | List e =>
        cases rv with
        | List items =>
          dsimp only
          rw [HeapSpec.copy_elem_ok]
          simp only [bind_ok]
          exact gvc_top_loop_cursor k (fun j u hu hj => hdone e items j u rfl hget hu hj)
        | _ => rfl
      | _ => rfl
    · rfl

/-- `wrong` gives `Done`. -/
theorem gvc_wrong_done {ctx : eval.context.Ctx} {heap h1 : eval.heap.Heap} {s : eval.given.Sup}
    {q : eval.outcome.Place} {k : Usize}
    (H : eval.given.wrong ctx heap s = ok (.Need q k, h1)) : False := by
  unfold eval.given.wrong at H
  obtain ⟨_, -, H⟩ := s1_bind_ok_inv H
  obtain ⟨⟨_, _⟩, -, H⟩ := s1_bind_ok_inv H
  simp at H

/-- `rows_list` gives `Done`. -/
theorem gvc_rows_done {heap h1 : eval.heap.Heap} {s : eval.given.Sup} {d n : Usize}
    {q : eval.outcome.Place} {k : Usize}
    (H : eval.given.rows_list heap s d n = ok (.Need q k, h1)) : False := by
  unfold eval.given.rows_list at H
  obtain ⟨_, -, H⟩ := s1_bind_ok_inv H
  obtain ⟨⟨_, _⟩, -, H⟩ := s1_bind_ok_inv H
  simp only [uncurry_apply_pair] at H
  obtain ⟨⟨_, _⟩, -, H⟩ := s1_bind_ok_inv H
  simp only [uncurry_apply_pair] at H
  obtain ⟨⟨_, _⟩, -, H⟩ := s1_bind_ok_inv H
  simp at H

/-- The body of the first pass after the last item ends with `Done`. -/
theorem gvc_body_end_done {p : ir.program.Program} {a : ir.annotations.Annotations}
    {tb : eval.context.Tables} {v : alloc.vec.Vec eval.request.ReqVal}
    {v1 : alloc.vec.Vec (Usize × Usize)} {v2 : alloc.vec.Vec Usize}
    {memo : eval.outcome.Memo} {known : eval.given.KnownPaths} {i i1 i2 i3 : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {e1 : ir.syntax.Elem} {heap : eval.heap.Heap} {t : Usize}
    {c : ControlFlow (eval.heap.Heap × Usize) (eval.outcome.Stepped × eval.heap.Heap)}
    (ht : ¬ t < alloc.vec.Vec.len items)
    (H : eval.given.reads_top_loop0.body p a tb v v1 v2 memo known i i1 i2 i3 e items e1 heap t = ok c) :
    ∃ rs o h, c = .done (.Done rs o, h) := by
  unfold eval.given.reads_top_loop0.body at H
  simp only [ht, ↓reduceIte] at H
  obtain ⟨⟨h1, rs, os⟩, -, H⟩ := s1_bind_ok_inv H
  simp only [uncurry_apply_pair] at H
  obtain ⟨⟨s1, h1'⟩, -, H⟩ := s1_bind_ok_inv H
  simp only [uncurry_apply_pair] at H
  cases s1 with
  | Violation o =>
    simp only [ok.injEq] at H
    exact ⟨rs, o, h1', H.symm⟩
  | Values vs =>
    dsimp only at H
    obtain ⟨⟨h2, th⟩, -, H⟩ := s1_bind_ok_inv H
    simp only [uncurry_apply_pair] at H
    obtain ⟨⟨i6, h3⟩, -, H⟩ := s1_bind_ok_inv H
    simp only [uncurry_apply_pair, ok.injEq] at H
    exact ⟨rs, _, h3, H.symm⟩

/-- The first pass from the item `t` that gave `Need` at the item `k`: the heap it left extends the
heap it was given, and each item from `t` below `k` gives `Done` again, and leaves the heap, in a
well formed heap that extends the heap the pass left and a memo that extends its memo. -/
theorem gvc_pass_need {nodes : List ir.program.Node} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {v : alloc.vec.Vec eval.request.ReqVal}
    {v1 : alloc.vec.Vec (Usize × Usize)} {memo0 : eval.outcome.Memo}
    {known : eval.given.KnownPaths} {i i1 i2 i3 : Usize}
    {e : ir.syntax.Elem} {items : alloc.vec.Vec Usize} {e1 : ir.syntax.Elem}
    {q : eval.outcome.Place} {k : Usize} {heap1 : eval.heap.Heap}
    (hm0 : Replay.MemoExt memo0 memo0) :
    ∀ (n : Nat) (t : Usize) (H : eval.heap.Heap), items.val.length - t.val = n →
      eval.given.reads_top_loop0 p a tb v v1 v2 H memo0 known i i1 i2 i3 e items e1 t = ok (.Need q k, heap1) →
      H.cells.val.length ≤ heap1.cells.val.length ∧
      (Replay.LightInv H → heap1.cells.val.length < Usize.max →
        Replay.LightInv heap1 ∧ HeapExtends H heap1 ∧
        ∀ (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Replay.MemoExt memo0 memo →
          HeapExtends heap1 heap → WfHeap nodes heap →
          ∀ (j : Nat) (u : Usize), t.val ≤ j → j < k.val → items.val[j]? = some u →
            ∃ (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
              eval.given.reads_elem
                { program := p, annotations := a, tables := tb,
                  request := { values := v, entries := v1, first := v2 } } heap
                memo known { frame := i, «instance» := i1, definition := i2, label := i3, ty := .List e }
                e1 u = ok (.Done rs o, heap)) := by
  intro n
  induction n with
  | zero =>
    intro t H hn Hr
    unfold eval.given.reads_top_loop0 at Hr
    obtain ⟨c, hc, hcase⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ Hr
    have hge : ¬ (t < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
    obtain ⟨rs, o, h, rfl⟩ := gvc_body_end_done hge hc
    exfalso
    rcases hcase with ⟨x', hx', -⟩ | hd
    · cases hx'
    · simp at hd
  | succ n ih =>
    intro t H hn Hr
    unfold eval.given.reads_top_loop0 at Hr
    obtain ⟨c, hc, hcase⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ Hr
    have hlt : t < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
    have htl : t.val < items.val.length := by omega
    have hc' := hc
    dsimp only at hc'
    unfold eval.given.reads_top_loop0.body at hc'
    simp only [hlt, ↓reduceIte] at hc'
    obtain ⟨u, hu, hc'⟩ := s1_bind_ok_inv hc'
    obtain ⟨⟨st, H'⟩, hrun, hc'⟩ := s1_bind_ok_inv hc'
    simp only [uncurry_apply_pair] at hc'
    have hu' : items.val[t.val]? = some u := Replay.index_ok_get hu
    obtain ⟨-, hlenE, hrunE⟩ := Replay.runs_reads_elem (nodes := nodes) (memo0 := memo0)
      (memo := memo0) hm0 _ known _ e1 u H (st, H') hrun
    simp only [Replay.get_pair] at hlenE hrunE
    cases st with
    | Need p1 k1 =>
      simp only [eval.given.split, bind_ok, ok.injEq] at hc'
      subst hc'
      rcases hcase with ⟨x', hx', -⟩ | hd
      · cases hx'
      · simp only [ControlFlow.done.injEq, Prod.mk.injEq, eval.outcome.Stepped.Need.injEq] at hd
        obtain ⟨⟨-, rfl⟩, rfl⟩ := hd
        refine ⟨hlenE, fun hl hroom => ?_⟩
        obtain ⟨hl1, hx1, -⟩ := hrunE hl hroom
        exact ⟨hl1, hx1, fun _ _ _ _ _ j _ hj hj' _ => absurd hj' (by omega)⟩
    | Done rs o =>
      simp only [eval.given.split, bind_ok] at hc'
      obtain ⟨t', ht', hc'⟩ := s1_bind_ok_inv hc'
      simp only [ok.injEq] at hc'
      subst hc'
      rcases hcase with ⟨x', hx', Hr'⟩ | hd
      · simp only [ControlFlow.cont.injEq] at hx'
        subst hx'
        have htv : t'.val = t.val + 1 := by
          have := (HeapSpec.usize_add_eq_ok.mp ht').2
          have h1 : (1#usize).val = 1 := rfl
          omega
        obtain ⟨hlen', hrun'⟩ := ih t' H' (by omega) (by unfold eval.given.reads_top_loop0; exact Hr')
        refine ⟨le_trans hlenE hlen', fun hl hroom => ?_⟩
        obtain ⟨hlE, hxE, -⟩ := hrunE hl (lt_of_le_of_lt hlen' hroom)
        obtain ⟨hl1, hx1, hd1⟩ := hrun' hlE hroom
        refine ⟨hl1, HeapSpec.heapExtends_trans hxE hx1, fun heap memo hp hx hw j u' hj hjk hju => ?_⟩
        by_cases hjt : j = t.val
        · subst hjt
          rw [hu'] at hju
          cases hju
          obtain ⟨-, -, hrunR⟩ := Replay.runs_reads_elem (nodes := nodes) (memo0 := memo0)
            (memo := memo) hp _ known _ e1 u H (.Done rs o, H') hrun
          exact ⟨rs, o, (hrunR hl (lt_of_le_of_lt hlen' hroom)).2.2 ⟨rs, o, rfl⟩ heap
            (HeapSpec.heapExtends_trans hx1 hx) hw⟩
        · exact hd1 heap memo hp hx hw j u' (by omega) hjk hju
      · simp at hd

/-- `reads_top` from 0 that gave `Need` at the cursor `k`: the heap it left extends the heap it was
given, and, for a list, each item below `k` gives `Done` again, and leaves the heap, in a well formed
heap that extends the heap it left and a memo that extends its memo. -/
theorem gvc_top_need {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {ha heap1 : eval.heap.Heap} {memo0 : eval.outcome.Memo} {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {id : Usize}
    {q : eval.outcome.Place} {k : Usize} (hm0 : Replay.MemoExt memo0 memo0)
    (H : eval.given.reads_top ctx ha memo0 known s id 0#usize = ok (.Need q k, heap1)) :
    ha.cells.val.length ≤ heap1.cells.val.length ∧
    (Replay.LightInv ha → heap1.cells.val.length < Usize.max →
      Replay.LightInv heap1 ∧ HeapExtends ha heap1 ∧
      ∀ (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Replay.MemoExt memo0 memo →
        HeapExtends heap1 heap → WfHeap nodes heap →
        ∀ (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (j : Nat) (u : Usize),
          s.ty = .List e → ctx.request.values.val[id.val]? = some (.List items) →
          items.val[j]? = some u → j < k.val →
          ∃ (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
            eval.given.reads_elem ctx heap memo known s e u = ok (.Done rs o, heap)) := by
  obtain ⟨p, a, tb, rq⟩ := ctx
  obtain ⟨v, v1, v2⟩ := rq
  obtain ⟨f, i1, d, lb, ty⟩ := s
  unfold eval.given.reads_top at H
  obtain ⟨rv, hrv, H⟩ := s1_bind_ok_inv H
  obtain ⟨b, -, H⟩ := s1_bind_ok_inv H
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at H
    exact (gvc_wrong_done H).elim
  simp only [↓reduceIte] at H
  have hrv' := Replay.index_ok_get hrv
  cases ty with
  | Keyed _ _ => simp at H
  | Elem e =>
    dsimp only at H
    rw [HeapSpec.copy_elem_ok, bind_ok] at H
    obtain ⟨-, hlenE, hrunE⟩ := Replay.runs_reads_elem (nodes := nodes) (memo0 := memo0)
      (memo := memo0) hm0 _ known _ e id ha _ H
    simp only [Replay.get_pair] at hlenE hrunE
    refine ⟨hlenE, fun hl hroom => ?_⟩
    obtain ⟨hl1, hx1, -⟩ := hrunE hl hroom
    exact ⟨hl1, hx1, fun _ _ _ _ _ e' _ _ _ hty => by cases hty⟩
  | List e =>
    dsimp only at H
    cases rv with
    | List items =>
      dsimp only at H
      rw [HeapSpec.copy_elem_ok, bind_ok] at H
      obtain ⟨hlen, hrun⟩ := gvc_pass_need (nodes := nodes) hm0 _ 0#usize ha rfl H
      refine ⟨hlen, fun hl hroom => ?_⟩
      obtain ⟨hl1, hx1, hd⟩ := hrun hl hroom
      refine ⟨hl1, hx1, fun heap memo hp hx hw e' items' j u hty hit hu hj => ?_⟩
      simp only at hty
      cases hty
      rw [hrv'] at hit
      cases hit
      exact hd heap memo hp hx hw j u (Nat.zero_le _) hj hu
    | Rows n =>
      dsimp only at H
      cases e with
      | Inst ds =>
        dsimp only at H
        obtain ⟨_, -, H⟩ := s1_bind_ok_inv H
        exact (gvc_rows_done H).elim
      | Row d => exact (gvc_rows_done H).elim
      | _ => simp at H
    | _ => simp at H

/-- `step_given` from the cursor `k` of a `Need` that its run from 0 gave is `step_given` from 0, in
a heap that extends the heap that run left and a memo whose entries extend those of its memo. -/
def GivenCursorAt : Prop :=
  ∀ {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry} (place : eval.outcome.Place)
    (l : Usize) (fallback : Option Usize) (known : eval.given.KnownPaths) (π : Place)
    (q : eval.outcome.Place) (k : Usize),
  StepEnv ctx heap0 c memo0 es0 → PlaceRep ctx.program.exprs.nodes.val heap0 place π →
  ctx.program.exprs.nodes.val[place.expr.val]? = some (.Given l fallback) →
  eval.given.step_given ctx heap0 memo0 place (l, fallback) 0#usize known = ok (.Need q k, heap1) →
  HeapExtends heap1 heap → memo0.entries.val <+: memo.entries.val → StepEnv ctx heap c memo es →
  eval.given.step_given ctx heap memo place (l, fallback) k known =
    eval.given.step_given ctx heap memo place (l, fallback) 0#usize known

theorem givenCursorAt_proof : GivenCursorAt := by
  intro ctx heap0 heap1 heap c memo0 memo es0 es place l fallback known π q k hE0 _ _ H1 hx hp hE
  have hw0 : WfHeap ctx.program.exprs.nodes.val heap0 := hE0.2.1.2.2.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hE.2.1.2.2.1
  have hroom : heap1.cells.val.length < Usize.max :=
    lt_of_le_of_lt hx.1.length_le (Replay.wf_room hw)
  by_cases hk : k = 0#usize
  · subst hk
    rfl
  unfold eval.given.step_given at H1 ⊢
  simp only [uncurry_apply_pair] at H1 ⊢
  obtain ⟨inst, hinst, H1⟩ := s1_bind_ok_inv H1
  obtain ⟨o, ho, H1⟩ := s1_bind_ok_inv H1
  cases o with
  | some t =>
    exfalso
    dsimp only at H1
    obtain ⟨fc, -, H1⟩ := s1_bind_ok_inv H1
    cases fc with
    | Got _ _ => simp at H1
    | Need _ =>
      simp only [ok.injEq, Prod.mk.injEq, eval.outcome.Stepped.Need.injEq] at H1
      exact hk H1.1.2.symm
  | none =>
    dsimp only at H1
    obtain ⟨base, hbase, H1⟩ := s1_bind_ok_inv H1
    obtain ⟨⟨key, ha⟩, hpush, H1⟩ := s1_bind_ok_inv H1
    simp only [uncurry_apply_pair] at H1
    obtain ⟨o1, ho1, H1⟩ := s1_bind_ok_inv H1
    cases o1 with
    | none =>
      exfalso
      dsimp only at H1
      cases fallback with
      | none =>
        dsimp only at H1
        obtain ⟨⟨_, _⟩, -, H1⟩ := s1_bind_ok_inv H1
        simp at H1
      | some e =>
        dsimp only at H1
        obtain ⟨st, hst, H1⟩ := s1_bind_ok_inv H1
        simp only [ok.injEq, Prod.mk.injEq] at H1
        obtain ⟨rfl, -⟩ := H1
        unfold eval.reads.pass eval.reads.pass_with_reads at hst
        simp only [ite_true] at hst
        obtain ⟨og, -, hst⟩ := s1_bind_ok_inv hst
        cases og with
        | none =>
          simp only [ok.injEq, eval.outcome.Stepped.Need.injEq] at hst
          exact hk hst.2.symm
        | some _ =>
          dsimp only at hst
          obtain ⟨_, -, hst⟩ := s1_bind_ok_inv hst
          simp at hst
    | some rv =>
      dsimp only at H1
      obtain ⟨d, hd, H1⟩ := s1_bind_ok_inv H1
      obtain ⟨om, hom, H1⟩ := s1_bind_ok_inv H1
      cases om with
      | none => simp at H1
      | some m =>
        dsimp only at H1
        obtain ⟨t, ht, H1⟩ := s1_bind_ok_inv H1
        have hm00 : Replay.MemoExt memo0 memo0 :=
          gv_memoExt hE0.core hE0.core (List.prefix_refl _)
        obtain ⟨hlen, hfacts⟩ := gvc_top_need (nodes := ctx.program.exprs.nodes.val) hm00 H1
        obtain ⟨-, -, hrun0⟩ := Replay.runs_path_push (nodes := ctx.program.exprs.nodes.val)
          base (.Label l) (fun _ => True) heap0 (key, ha) hpush
        simp only [Replay.get_pair] at hrun0
        obtain ⟨hla, hxa, hrea⟩ := hrun0 (Replay.lightInv_of_wf hw0) (lt_of_le_of_lt hlen hroom)
        obtain ⟨-, hxa1, hdone⟩ := hfacts hla hroom
        have hxa' : HeapExtends ha heap := HeapSpec.heapExtends_trans hxa1 hx
        have hx0 : HeapExtends heap0 heap := HeapSpec.heapExtends_trans hxa hxa'
        have hpush' := hrea trivial heap hxa' hw
        simp only [Replay.set_pair] at hpush'
        simp only [Replay.rx_frame_instance hx0 hinst, Replay.rx_instance_argument hx0 ho,
          Replay.rx_instance_path hx0 hbase, hpush', ho1, Replay.rx_instance_definition hxa' hd,
          hom, ht, bind_ok, uncurry_apply_pair]
        exact gvc_reads_top_cursor ctx heap memo known _ rv k
          (hdone heap memo (gv_memoExt hE0.core hE.core hp) hx hw)

end Lemma.Link
