module
public import Proofs.Steps.ListsCFind
public import Proofs.Steps.ListsStepMap

/-! The loop of `any` and `all` (`body_stop_loop`) is `quantScan` of the
memo of the entries: from the element `k` on, the number of elements it reads up to the first that
decides, or the first place that the memo has none of, and the index of its element. The heap is not
changed when it ends with a number. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

abbrev directQuant := plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsQuantifierBuffer

/-- What the loop of `any` and `all` gives from the element `k0`, for the result `sc` of reading the
conditions from there: the place needed (the condition of the element `k`, from `k0` on), or the
element after the last read. -/
def JStopPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (op : Expr) (Φ : Frame)
    (ce : Expr) (ts : List Ir.Thunk) (k0 : Nat) (sc : JScan)
    (r : core.result.Result Usize (eval.outcome.Place × Usize) × eval.heap.Heap) : Prop :=
  match sc, r.1 with
  | .need π, .Err (q, k) => Grew nodes heap r.2 3 ∧ PlaceRep nodes r.2 q π ∧ k0 ≤ k.val ∧
      ∃ hk : k.val < ts.length, π = ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩
  | .done rs _, .Ok stop => r.2 = heap ∧ stop.val = k0 + rs.length
  | _, _ => False

theorem jstopPost_prepend {nodes : List ir.program.Node} {heap : eval.heap.Heap} {op : Expr}
    {Φ : Frame} {ce : Expr} {ts : List Ir.Thunk} {k0 : Nat} {π : Place} {o : Outcome}
    {sc : JScan} {r : core.result.Result Usize (eval.outcome.Place × Usize) × eval.heap.Heap}
    (h : JStopPost nodes heap op Φ ce ts (k0 + 1) sc r) :
    JStopPost nodes heap op Φ ce ts k0 (sc.prepend π o) r := by
  obtain ⟨r1, r2⟩ := r
  cases sc with
  | need q =>
    cases r1 with
    | Ok s => simp [JStopPost] at h
    | Err qk =>
      obtain ⟨q', k⟩ := qk
      simp only [JStopPost, JScan.prepend] at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨h1, h2, by omega, h4⟩
  | done rs os =>
    cases r1 with
    | Err qk => simp [JStopPost] at h
    | Ok s =>
      simp only [JStopPost, JScan.prepend] at h ⊢
      obtain ⟨h1, h2⟩ := h
      refine ⟨h1, ?_⟩
      simp only [List.length_cons]
      omega

/-- The loop of `any` and `all`, from the element `k` (any cursor): it is `quantScan` of the
elements from there. -/
theorem quant_loop {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (place : eval.outcome.Place) (list : eval.steps_lists.ListAt) (body : eval.steps_lists.Body)
    (absorbing : Bool) (Φ : Frame) (op ce : Expr) (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val body.expr.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap list.v.val x) (hts : x.asList? = some ts)
    (hn : list.n.val = ts.length) (h30 : ts.length ≤ stepRoom) :
    ∀ (m : Nat) (k : Usize), ts.length - k.val = m → k.val ≤ ts.length →
      eval.steps_lists.body_stop_loop directMap heap memo place list () body (some absorbing) k ⦃ r =>
        ∃ result finalHeap, r = (.Ok result,finalHeap,()) ∧
          JStopPost ctx.program.exprs.nodes.val heap op Φ ce ts k.val
            (quantScan (Memo.ofEntries es) absorbing op Φ ce (k.val + 1) (ts.drop k.val)) (result,finalHeap) ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hroom := listRoom_of_env hE
  intro m
  induction m with
  | zero =>
    intro k hm hkle
    have hk : k.val = ts.length := by omega
    have hnk : k ≥ list.n := by scalar_tac
    have hl : eval.steps_lists.body_stop_loop directMap heap memo place list () body (some absorbing) k =
        ok (.Ok (.Ok list.n), heap, ()) := by
      unfold eval.steps_lists.body_stop_loop
      apply lc_loop_done
      unfold eval.steps_lists.body_stop_loop.body
      simp only [hnk, ↓reduceIte]
    rw [hl]
    refine (spec_ok _).mpr ?_
    have hd : ts.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨_,_,rfl,?_⟩
    rw [hd]
    simp only [JStopPost, quantScan, List.length_nil, Nat.add_zero]
    exact ⟨trivial, by omega⟩
  | succ m ih =>
    intro k hm hkle
    have hk : k.val < ts.length := by omega
    have hkn : ¬ k ≥ list.n := by scalar_tac
    have hdrop : ts.drop k.val = ts[k.val] :: ts.drop (k.val + 1) := List.drop_eq_getElem_cons hk
    obtain ⟨t, heap1, i, q, heap2, he1, hri, hi, he2, hg, hqr, hm2, hsame⟩ :=
      lb_elem_place heap memo es place list.v k body.expr Φ op ce x ts hmemo hwf hprog hroom hΦ
        hop hce hx hts h30 hk
    obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg.2.1 hprog hm2 hqr)
    have hbody : eval.steps_lists.body_stop_loop.body directMap memo place list body heap () (some absorbing) k =
        (do
          let o ← eval.reads.get memo q
          match o with
          | none => ok (done (core.result.Result.Ok (.Err (q, k)), heap2, ()))
          | some o1 =>
            let b ← eval.outcomes.is_bool heap2 absorbing o1
            if b then ok (done (core.result.Result.Ok (.Ok i), heap2, ())) else ok (cont (heap2, (), some absorbing, i))) := by
      unfold eval.steps_lists.body_stop_loop.body
      simp only [hkn, ↓reduceIte, direct_body (p := place) he1 hri he2, Std.bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      rfl
    rw [hrg, Std.bind_ok] at hbody
    cases hM : Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ with
    | none =>
      rw [hM] at hog
      cases og with
      | some o1 => exact hog.elim
      | none =>
        have hl : eval.steps_lists.body_stop_loop directMap heap memo place list () body (some absorbing) k =
            ok (.Ok (.Err (q, k)), heap2, ()) := by
          unfold eval.steps_lists.body_stop_loop
          exact lc_loop_done hbody
        rw [hl]
        refine (spec_ok _).mpr ?_
        have hsc : quantScan (Memo.ofEntries es) absorbing op Φ ce (k.val + 1) (ts.drop k.val) =
            .need ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ := by
          rw [hdrop]; simp [quantScan, hM]
        rw [hsc]
        exact ⟨_,_,rfl,hg, hqr, le_refl _, hk, rfl⟩
    | some o0 =>
      rw [hM] at hog
      obtain ⟨-, hh2, -⟩ := hsame (by rw [hM]; simp)
      subst hh2
      cases og with
      | none => exact hog.elim
      | some o1 =>
        have hb := s1_is_bool heap2 hog absorbing
        simp only [hb, Std.bind_ok] at hbody
        by_cases hd : o0.IsBool absorbing = true
        · simp only [hd, ↓reduceIte] at hbody
          have hl : eval.steps_lists.body_stop_loop directMap heap2 memo place list () body (some absorbing) k =
              ok (.Ok (.Ok i), heap2, ()) := by
            unfold eval.steps_lists.body_stop_loop
            exact lc_loop_done hbody
          rw [hl]
          refine (spec_ok _).mpr ?_
          have hsc : quantScan (Memo.ofEntries es) absorbing op Φ ce (k.val + 1) (ts.drop k.val) =
              .done [⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩] [o0] := by
            rw [hdrop]; simp [quantScan, hM, hd]
          rw [hsc]
          exact ⟨_,_,rfl,rfl, by simp [hi]⟩
        · simp only [hd] at hbody
          have hl : eval.steps_lists.body_stop_loop directMap heap2 memo place list () body (some absorbing) k =
              eval.steps_lists.body_stop_loop directMap heap2 memo place list () body (some absorbing) i := by
            unfold eval.steps_lists.body_stop_loop
            exact lc_loop_cont hbody
          rw [hl]
          have hsc : quantScan (Memo.ofEntries es) absorbing op Φ ce (k.val + 1) (ts.drop k.val) =
              (quantScan (Memo.ofEntries es) absorbing op Φ ce (k.val + 1 + 1)
                (ts.drop (k.val + 1))).prepend ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ o0 := by
            rw [hdrop]; simp [quantScan, hM, hd]
          rw [hsc]
          have hih := ih i (by omega) (by omega)
          rw [hi] at hih
          refine spec_mono hih ?_
          rintro r ⟨result,finalHeap,rfl,hr⟩
          exact ⟨_,_,rfl,jstopPost_prepend hr⟩

/-- The places that `quantScan` reads are the first places of the elements, from `k`, and they
have the outcomes it gives. -/
theorem quantScan_done_places {M : Memo} {b : Bool} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (k : Nat) (rs : List Place) (os : List Outcome),
      quantScan M b op Φ cond k ts = .done rs os →
        rs = (elemPlaces op Φ cond k ts).take rs.length ∧ Gets M rs os := by
  intro ts
  induction ts with
  | nil =>
    intro k rs os h
    simp only [quantScan, JScan.done.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .nil⟩
  | cons t rest ih =>
    intro k rs os h
    unfold quantScan at h
    cases hm : M ⟨Φ.extend op t k, cond⟩ with
    | none => rw [hm] at h; cases h
    | some o =>
      rw [hm] at h
      simp only at h
      split at h
      · simp only [JScan.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [elemPlaces], .cons hm .nil⟩
      · cases hr : quantScan M b op Φ cond (k + 1) rest with
        | need q => rw [hr] at h; simp [JScan.prepend] at h
        | done rs1 os1 =>
          rw [hr] at h
          simp only [JScan.prepend, JScan.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := ih _ _ _ hr
          refine ⟨?_, .cons hm h2⟩
          simp only [elemPlaces, List.length_cons, List.take_succ_cons]
          rw [← h1]

end Lemma.Link.Lists
