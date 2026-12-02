module
public import Proofs.Steps.ListsCFind

/-! Package S3 (part C): the loop of `any` and `all` (`junction_elements_loop`) is `quantScan` of
the memo of the entries: the places read and their outcomes up to the first that decides, or the
first place that the memo has none of. The heap is not changed when it ends with the outcomes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- What the loop of `any` and `all` gives, for the result `sc` of reading the conditions from
here, and the places and the outcomes `pre`, `osPre` that were read before. -/
def JPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (pre : List Place)
    (osPre : List Outcome) (sc : JScan)
    (r : (core.result.Result ((alloc.vec.Vec eval.outcome.Place) ×
      (alloc.vec.Vec eval.outcome.Outcome)) eval.outcome.Place) × eval.heap.Heap) : Prop :=
  match sc, r.1 with
  | .need π, .Err q => Grew nodes heap r.2 3 ∧ PlaceRep nodes r.2.cells.val q π
  | .done rs os, .Ok (rds, ods) =>
    r.2 = heap ∧ List.Forall₂ (PlaceRep nodes heap.cells.val) rds.val (pre ++ rs) ∧
      List.Forall₂ (OutcomeRep nodes heap.cells.val) ods.val (osPre ++ os)
  | _, _ => False

theorem jpost_prepend {nodes : List ir.program.Node} {heap : eval.heap.Heap} {pre : List Place}
    {osPre : List Outcome} {π : Place} {o : Outcome} {sc : JScan}
    {r : (core.result.Result ((alloc.vec.Vec eval.outcome.Place) ×
      (alloc.vec.Vec eval.outcome.Outcome)) eval.outcome.Place) × eval.heap.Heap}
    (h : JPost nodes heap (pre ++ [π]) (osPre ++ [o]) sc r) :
    JPost nodes heap pre osPre (sc.prepend π o) r := by
  obtain ⟨r1, r2⟩ := r
  cases sc with
  | need q =>
    cases r1 with
    | Ok got => simp [JPost] at h
    | Err q' => simpa [JPost, JScan.prepend] using h
  | done rs os =>
    cases r1 with
    | Err q' => simp [JPost] at h
    | Ok got =>
      obtain ⟨rds, ods⟩ := got
      simp only [JPost, JScan.prepend] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, ?_, ?_⟩
      · rwa [List.append_assoc, List.singleton_append] at h2
      · rwa [List.append_assoc, List.singleton_append] at h3

/-- `rest`: what is left to read, at the element `k`, when the loop has `decided`. -/
noncomputable def quantRest (M : Memo) (b : Bool) (op : Expr) (Φ : Frame) (cond : Expr)
    (ts : List Thunk) (k : Nat) (decided : Bool) : JScan :=
  if decided then .done [] [] else quantScan M b op Φ cond (k + 1) (ts.drop k)

/-- One iteration of the loop of `any` and `all`, at the element `k` of `ts`, when the loop has not
decided. -/
theorem quant_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (v n expr : Usize) (absorbing : Bool) (Φ : Frame) (op ce : Expr)
    (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val expr.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30)
    (k : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (pre : List Place) (osPre : List Outcome)
    (hk : k.val < ts.length) (hpre : pre.length = k.val) (hospre : osPre.length = k.val)
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pre)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val osPre) :
    eval.steps_lists.junction_elements_loop.body memo place v n expr absorbing heap reads os false
      k ⦃ r =>
      match r with
      | .done z => JPost ctx.program.exprs.nodes.val heap pre osPre
          (quantRest (Memo.ofEntries es) absorbing op Φ ce ts k.val false) z
      | .cont (heap', reads', os', decided', k') => heap' = heap ∧ k'.val = k.val + 1 ∧
          ∃ o0, Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ = some o0 ∧
            decided' = o0.IsBool absorbing ∧
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads'.val
              (pre ++ [(⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ : Place)]) ∧
            List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os'.val
              (osPre ++ [o0]) ∧
            quantRest (Memo.ofEntries es) absorbing op Φ ce ts k.val false =
              (quantRest (Memo.ofEntries es) absorbing op Φ ce ts (k.val + 1) decided').prepend
                ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ o0 ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hkn : k < n := by scalar_tac
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  have hcap0 : ∀ i' bs o, heap.cells.val[place.frame.val]? = some (.Frame i' bs o) →
      bs.val.length < Usize.max := by
    intro i' bs o h
    have := hroom.frame h
    have := hroom.len 0 (by omega)
    omega
  have hdrop : ts.drop k.val = ts[k.val] :: ts.drop (k.val + 1) := List.drop_eq_getElem_cons hk
  unfold eval.steps_lists.junction_elements_loop.body
  simp only [hkn, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨t, heap1⟩, hr1, hg1, hT1, hf1⟩ :=
    spec_imp_exists (lc_element heap v k x ts hwf hlen2 hx hts hk)
  dsimp only at hg1 hT1 hf1
  obtain ⟨i2, hr2, hi2⟩ : ∃ i2, k + 1#usize = ok i2 ∧ i2.val = k.val + 1 := by
    obtain ⟨i2, h, h2⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    exact ⟨i2, h, by simpa using h2⟩
  have hlen1 : heap1.cells.val.length < Usize.max := by have := hg1.2.2.1; omega
  have hcap1 := frame_cap_ext hΦ hg1.1 hcap0
  obtain ⟨⟨q, heap2⟩, hr3, hg2, hFr, hf2⟩ := spec_imp_exists
    (lc_element_place heap1 place.expr place.frame t i2 expr Φ op ts[k.val] (k.val + 1) ce
      hg1.2.1 hprog hlen1 (frameMono hg1.1 hΦ) hop hT1
      ⟨hi2, by show k.val + 1 < 4294967296; omega⟩ hce hcap1)
  dsimp only at hg2 hFr hf2
  have hext12 : HeapExtends heap heap2 := hg1.1.trans hg2.1
  have hm2 : MemoRep ctx.program.exprs.nodes.val heap2.cells.val memo es :=
    gv_memoRep_ext hext12 hmemo
  obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg2.2.1 hprog hm2 hFr)
  simp only [hr1, hr2, hr3, hrg, Std.bind_ok, uncurry]
  have hM1 : ∀ o0, Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ = some o0 →
      heap1 = heap ∧ heap2 = heap := by
    intro o0 hM
    obtain ⟨f0, hf0⟩ := lc_memo_frame hmemo hM
    have e1 : heap1 = heap := hf1 (lc_thunk_of_frame hf0)
    subst e1
    exact ⟨rfl, hf2 ⟨f0, hf0⟩⟩
  generalize hTe : ts[k.val] = T at hT1 hf1 hFr hf2 hog hdrop hM1 ⊢
  cases hM : Memo.ofEntries es ⟨Φ.extend op T (k.val + 1), ce⟩ with
  | none =>
    rw [hM] at hog
    cases og with
    | some o1 => exact hog.elim
    | none =>
      refine (spec_ok _).mpr ?_
      show JPost _ heap pre osPre _ (core.result.Result.Err q, heap2)
      have hsc : quantRest (Memo.ofEntries es) absorbing op Φ ce ts k.val false =
          .need ⟨Φ.extend op T (k.val + 1), ce⟩ := by
        simp only [quantRest, Bool.false_eq_true, ↓reduceIte]
        rw [hdrop]; simp [quantScan, hM]
      rw [hsc]
      exact ⟨(hg1.trans hg2).mono (by omega), hFr⟩
  | some o0 =>
    rw [hM] at hog
    obtain ⟨e1, e2⟩ := hM1 o0 hM
    subst heap1
    subst heap2
    cases og with
    | none => exact hog.elim
    | some o1 =>
      have hcapR : reads.val.length < Usize.max := by
        have := hreads.length_eq
        have := hroom.1
        omega
      have hcapO : os.val.length < Usize.max := by
        have := hos.length_eq
        have := hroom.1
        omega
      obtain ⟨reads1, hp1, hreads1⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec reads q hcapR)
      have hb1 := s1_is_bool heap hog absorbing
      obtain ⟨o2, hc2, hc2'⟩ := spec_imp_exists (s1_copy_outcome o1)
      obtain ⟨os1, hp2, hos1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os o2 hcapO)
      simp only [hp1, hb1, hc2, hp2, Std.bind_ok]
      refine (spec_ok _).mpr ?_
      refine ⟨rfl, hi2, o0, rfl, rfl, ?_, ?_, ?_⟩
      · rw [hreads1]
        exact List.rel_append hreads (.cons hFr .nil)
      · rw [hos1, hc2']
        exact List.rel_append hos (.cons hog .nil)
      · simp only [quantRest, Bool.false_eq_true, ↓reduceIte]
        rw [hdrop]
        by_cases hb : Outcome.IsBool absorbing o0 = true
        · simp [quantScan, hM, hb, JScan.prepend]
        · simp [quantScan, hM, hb, JScan.prepend, Nat.add_assoc]

/-- The loop of `any` and `all` ends: it has decided, or it is at the end of the list. -/
theorem quant_end {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (v n expr : Usize) (absorbing : Bool) (Φ : Frame) (op ce : Expr)
    (ts : List Ir.Thunk) (hn : n.val = ts.length)
    (k : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (decided : Bool) (pre : List Place)
    (osPre : List Outcome) (hend : decided = true ∨ k.val = ts.length)
    (hreads : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pre)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val osPre) :
    eval.steps_lists.junction_elements_loop.body memo place v n expr absorbing heap reads os
      decided k ⦃ r =>
      match r with
      | .done z => JPost ctx.program.exprs.nodes.val heap pre osPre
          (quantRest (Memo.ofEntries es) absorbing op Φ ce ts k.val decided) z
      | .cont _ => False ⦄ := by
  unfold eval.steps_lists.junction_elements_loop.body
  cases decided with
  | true =>
    simp only [↓reduceIte]
    refine (spec_ok _).mpr ?_
    show JPost _ heap pre osPre _ (core.result.Result.Ok (reads, os), heap)
    simp only [quantRest, ↓reduceIte]
    exact ⟨rfl, by simpa using hreads, by simpa using hos⟩
  | false =>
    have hk : k.val = ts.length := by
      rcases hend with h | h
      · cases h
      · exact h
    have hnk : ¬ k < n := by scalar_tac
    simp only [hnk, Bool.false_eq_true, ↓reduceIte]
    refine (spec_ok _).mpr ?_
    show JPost _ heap pre osPre _ (core.result.Result.Ok (reads, os), heap)
    have hd : ts.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [quantRest, Bool.false_eq_true, ↓reduceIte, hd, quantScan]
    exact ⟨rfl, by simpa using hreads, by simpa using hos⟩

/-- The loop of `any` and `all`, from the element `k`: it is `quantScan` of the elements from
there. -/
theorem quant_loop {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (v n expr : Usize) (absorbing : Bool) (Φ : Frame) (op ce : Expr)
    (x : Value) (ts : List Ir.Thunk)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hce : ExprRep ctx.program.exprs.nodes.val expr.val ce)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x) (hts : x.asList? = some ts)
    (hn : n.val = ts.length) (h30 : ts.length ≤ 2 ^ 30) :
    ∀ (m : Nat) (k : Usize) (reads : alloc.vec.Vec eval.outcome.Place)
      (os : alloc.vec.Vec eval.outcome.Outcome) (decided : Bool) (pre : List Place)
      (osPre : List Outcome), ts.length - k.val = m → k.val ≤ ts.length → pre.length = k.val →
      osPre.length = k.val →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val pre →
      List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val osPre →
      eval.steps_lists.junction_elements_loop heap memo place v n expr absorbing reads os decided
        k ⦃ r => JPost ctx.program.exprs.nodes.val heap pre osPre
          (quantRest (Memo.ofEntries es) absorbing op Φ ce ts k.val decided) r ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k reads os decided pre osPre hm hkle hpre hospre hreads hos
    have hk : k.val = ts.length := by omega
    have hb := quant_end (heap := heap) memo es place v n expr absorbing Φ op ce ts hn k reads os
      decided pre osPre (Or.inr hk) hreads hos
    obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
    cases r with
    | cont st => exact hpost.elim
    | done z =>
      have hl : eval.steps_lists.junction_elements_loop heap memo place v n expr absorbing reads os
          decided k = ok z := by
        unfold eval.steps_lists.junction_elements_loop
        exact lc_loop_done hrb
      rw [hl]
      exact (spec_ok _).mpr hpost
  | succ m ih =>
    intro k reads os decided pre osPre hm hkle hpre hospre hreads hos
    have hk : k.val < ts.length := by omega
    cases decided with
    | true =>
      have hb := quant_end (heap := heap) memo es place v n expr absorbing Φ op ce ts hn k reads
        os true pre osPre (Or.inl rfl) hreads hos
      obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | cont st => exact hpost.elim
      | done z =>
        have hl : eval.steps_lists.junction_elements_loop heap memo place v n expr absorbing reads
            os true k = ok z := by
          unfold eval.steps_lists.junction_elements_loop
          exact lc_loop_done hrb
        rw [hl]
        exact (spec_ok _).mpr hpost
    | false =>
      have hb := quant_body hE place v n expr absorbing Φ op ce x ts hΦ hop hce hx hts hn h30 k
        reads os pre osPre hk hpre hospre hreads hos
      obtain ⟨r, hrb, hpost⟩ := spec_imp_exists hb
      cases r with
      | done z =>
        have hl : eval.steps_lists.junction_elements_loop heap memo place v n expr absorbing reads
            os false k = ok z := by
          unfold eval.steps_lists.junction_elements_loop
          exact lc_loop_done hrb
        rw [hl]
        exact (spec_ok _).mpr hpost
      | cont st =>
        obtain ⟨heap', reads', os', decided', k'⟩ := st
        obtain ⟨hh, hk', o0, hM, hd', hrd', hos', hsc⟩ := hpost
        subst heap'
        have hl : eval.steps_lists.junction_elements_loop heap memo place v n expr absorbing reads
            os false k = eval.steps_lists.junction_elements_loop heap memo place v n expr
              absorbing reads' os' decided' k' := by
          unfold eval.steps_lists.junction_elements_loop
          exact lc_loop_cont hrb
        rw [hl]
        have hpre' : (pre ++ [(⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ : Place)]).length =
            k'.val := by simp [hpre, hk']
        have hospre' : (osPre ++ [o0]).length = k'.val := by simp [hospre, hk']
        have hih := ih k' reads' os' decided' _ _ (by omega) (by omega) hpre' hospre' hrd' hos'
        rw [hk'] at hih
        rw [hsc]
        exact spec_mono hih (fun r hr => jpost_prepend hr)

end Lemma.Link.Lists
