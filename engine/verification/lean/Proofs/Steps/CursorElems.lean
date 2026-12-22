module
public import Proofs.Steps.CursorBase

public import Proofs.Steps.ListsCQuant

/-! A scan that suspends at row k found memo entries at every earlier
row. None was decisive. These entries remain in the extended memo,
so restarting there gives the same answer as scanning from zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

/-- The room of a heap that a pass has grown by three cells for each element before `j`. -/
theorem pass_room {nodes : List ir.program.Node} {heap0 h : eval.heap.Heap} {j : Nat}
    (hroom : ListRoom heap0) (hg : Grew nodes heap0 h (3 * j)) (hj : j ≤ stepRoom) :
    h.cells.val.length + 3 < Usize.max := by
  have := hg.2.2.1
  have := hroom.slack
  omega

/-- The first pass of a row operator from the element `j`: when it stops at the element `k` for want
of an outcome, the memo has an outcome for the place of every element from `j` to `k`, and none of
them is the absorbing boolean. -/
theorem js_trace {nodes : List ir.program.Node} {heap0 : eval.heap.Heap}
    {memo0 : eval.outcome.Memo} {es0 : List Entry} (hm : MemoReads nodes heap0 memo0 es0)
    (hprog : WfExprs nodes) (hroom : ListRoom heap0) (place : eval.outcome.Place)
    (v n : Usize) (body : eval.steps_lists.Body) (absorbing : Option Bool) (x : Value)
    (ts : List Ir.Thunk) (Φ : Frame) (op e : Expr)
    (hv : ValueRep nodes heap0 v.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hΦ : FrameRep nodes heap0 place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes body.expr.val e) :
    ∀ (d : Nat) (h : eval.heap.Heap) (j : Usize), n.val - j.val = d → j.val ≤ n.val →
      Grew nodes heap0 h (3 * j.val) →
      ∀ r, eval.steps_lists.body_stop_loop directMap h memo0 place { v, n } () body absorbing j = ok r →
        HeapExtends heap0 r.2.1 ∧ ∀ q k, r.1 = .Ok (.Err (q, k)) → j.val ≤ k.val ∧ k.val < n.val ∧
          ∀ i (hi : i < ts.length), j.val ≤ i → i < k.val →
            ∃ O, Memo.ofEntries es0 ⟨Φ.extend op ts[i] (i + 1), e⟩ = some O ∧
              absorbing.any O.IsBool = false := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  intro d
  induction d with
  | zero =>
    intro h j hd hj hg r hr
    unfold eval.steps_lists.body_stop_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.body_stop_loop.body at hb
    have hnj : j ≥ n := by scalar_tac
    simp only [hnj, ↓reduceIte] at hb
    rcases hcase with ⟨x', hx', -⟩ | hdone
    · rw [← Result.ok_injective hb] at hx'; cases hx'
    · rw [← Result.ok_injective hb] at hdone
      cases hdone
      exact ⟨hg.1, fun q k h => by cases h⟩
  | succ d ih =>
    intro h j hd hj hg r hr
    unfold eval.steps_lists.body_stop_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.body_stop_loop.body at hb
    have hjn : ¬ j ≥ n := by scalar_tac
    have hjt : j.val < ts.length := by omega
    simp only [hjn, ↓reduceIte] at hb
    have hwf := hg.2.1
    have hr0 := pass_room hroom hg (by omega)
    obtain ⟨⟨t, h1⟩, hel, hg1, ht⟩ := spec_imp_exists
      (element_spec h v j x ts hwf (by omega) (heapExtends_value hg.1 hv) hts hjt)
    obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
    have hg01 : Grew nodes heap0 h1 (3 * j.val + 2) := hg.trans hg1
    have hnat : WordRep i (j.val + 1) := hiv ▸ WordRep.of_val i
    obtain ⟨⟨q', h2⟩, hep, hg2, hq'⟩ := spec_imp_exists
      (element_place_spec h1 place.expr place.frame t i body.expr Φ op ts[j.val] (j.val + 1) e
        hg1.2.1 hprog (by have := hg01.2.2.1; have := hroom.slack; omega) (heapExtends_frame hg01.1 hΦ)
        hop ht hnat he)
    simp only at hg2 hq'
    simp only [direct_body (p := place) hel hi hep, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch] at hb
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
        simp only [core.result.Result.Ok.injEq, core.result.Result.Err.injEq, Prod.mk.injEq] at hqk
        obtain ⟨-, rfl⟩ := hqk
        exact ⟨le_rfl, by show j.val < n.val; omega, fun i _ h1 h2 => by omega⟩
    | some o1 =>
      cases hM : Memo.ofEntries es0 ⟨Φ.extend op ts[j.val] (j.val + 1), e⟩ with
      | none => rw [hM] at hpost; exact hpost.elim
      | some O =>
        rw [hM] at hpost
        simp only at hpost
        cases hO : absorbing.any O.IsBool with
        | true =>
          cases absorbing with
          | none => cases hO
          | some b =>
            simp only [Option.any] at hO
            simp only [s1_is_bool h2 hpost b, bind_ok, hO, ↓reduceIte] at hb
            rcases hcase with ⟨x', hx', -⟩ | hdone
            · rw [← Result.ok_injective hb] at hx'; cases hx'
            · rw [← Result.ok_injective hb] at hdone
              cases hdone
              exact ⟨hg02.1, fun q k hqk => by cases hqk⟩
        | false =>
          have next : st = .cont (h2,(),absorbing,i) := by
            cases absorbing with
            | none => exact (ok_injective hb).symm
            | some b =>
              simp only [Option.any] at hO
              simp only [s1_is_bool h2 hpost b, bind_ok,hO,Bool.false_eq_true,ite_false] at hb
              exact (ok_injective hb).symm
          subst st
          rcases hcase with ⟨x', hx', hloop⟩ | hdone
          · cases hx'
            obtain ⟨hext, hk⟩ := ih h2 i (by omega) (by omega) (by rw [hiv]; exact hg02) r hloop
            refine ⟨hext, fun q k hqk => ?_⟩
            obtain ⟨h1k, h2k, h3k⟩ := hk q k hqk
            refine ⟨by omega, h2k, fun i' hi' hji' hik => ?_⟩
            rcases Nat.lt_or_ge i' (j.val + 1) with hlt | hge
            · have : i' = j.val := by omega
              subst this
              exact ⟨O, hM, hO⟩
            · exact h3k i' hi' (by omega) hik
          · cases hdone

/-- The first pass of a row operator, in a memo that has, for the place of every element before
`k`, an outcome that is not the absorbing boolean: from 0 it gives what it gives from `k`. -/
theorem js_replay {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hm : MemoReads nodes heap memo es)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (place : eval.outcome.Place) (v n : Usize) (body : eval.steps_lists.Body) (absorbing : Option Bool)
    (x : Value) (ts : List Ir.Thunk) (Φ : Frame) (op e : Expr)
    (hv : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (hn : n.val = ts.length)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes body.expr.val e) (k : Usize) (hk : k.val ≤ n.val)
    (hM : ∀ i (hi : i < ts.length), i < k.val →
      ∃ O, Memo.ofEntries es ⟨Φ.extend op ts[i] (i + 1), e⟩ = some O ∧
        absorbing.any O.IsBool = false) :
    eval.steps_lists.body_stop directMap heap memo place { v, n } (body,absorbing) 0#usize () =
      eval.steps_lists.body_stop directMap heap memo place { v, n } (body,absorbing) k () := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  unfold eval.steps_lists.body_stop eval.steps_lists.body_stop_loop
  apply cursor_loop_skip_usize _ (fun j => (heap, (), absorbing, j)) k
  intro j hjk
  have hjt : j.val < ts.length := by omega
  have hjn : ¬ j ≥ n := by scalar_tac
  obtain ⟨O, hO, hOb⟩ := hM j.val hjt hjk
  obtain ⟨⟨f0, hf0⟩, ⟨t0, ht0⟩⟩ := cursor_memo_elem hm.1 hO
  simp only
  unfold eval.steps_lists.body_stop_loop.body
  simp only [hjn, ↓reduceIte]
  obtain ⟨⟨t, h1⟩, hel, hh1, ht⟩ := spec_imp_exists
    (element_found heap v j x ts hwf hv hts hjt ⟨t0, ht0⟩)
  simp only at hh1 ht
  subst hh1
  obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
  have hnat : WordRep i (j.val + 1) := hiv ▸ WordRep.of_val i
  obtain ⟨⟨q, h2⟩, hep, hh2, hq⟩ := spec_imp_exists
    (element_place_found h1 place.expr place.frame t i body.expr Φ op ts[j.val] (j.val + 1) e hwf
      hprog hΦ hop ht hnat he ⟨f0, hf0⟩)
  simp only at hh2 hq
  subst hh2
  simp only [direct_body (p := place) hel hi hep, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨o, hget, hpost⟩ := spec_imp_exists (get_spec memo es hm hwf hprog q _ hq)
  simp only [hget, bind_ok]
  rw [hO] at hpost
  cases o with
  | none => exact hpost.elim
  | some o1 =>
    simp only at hpost
    refine ⟨i, hiv, ?_⟩
    cases absorbing with
    | none => rfl
    | some b =>
      simp only [Option.any] at hOb
      simp [s1_is_bool _ hpost b, hOb]

end Lemma.Link.Cursor
