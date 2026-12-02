module
public import Proofs.Steps.GivenReadsRangeMain

/-! Package F2-C3: the end of the reading of a list: the thunks of the values (`thunk_ready` for
each), the list value, and the outcome of the items as a strict operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The loop of the thunks of the values of a list: a ready thunk for each, in order. -/
theorem gvr_thunks_loop {nodes : List ir.program.Node} (vs : alloc.vec.Vec Usize)
    (xs : List Value) (heap0 : eval.heap.Heap) (hvs : List.Forall₂ (ValueRep nodes heap0.cells.val) (ids vs) xs)
    (hroom : heap0.cells.val.length + vs.val.length < Usize.max)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (k : Usize) (hk : k.val ≤ vs.val.length)
    (hg : Lists.Grew nodes heap0 heap k.val)
    (hth : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids thunks)
      ((xs.take k.val).map Thunk.ready)) :
    eval.given.reads_top_loop0_loop1 heap vs thunks k ⦃ r =>
      Lists.Grew nodes heap0 r.1 vs.val.length ∧
      List.Forall₂ (ThunkRep nodes r.1.cells.val) (ids r.2) (xs.map Thunk.ready) ⦄ := by
  have hxl : xs.length = vs.val.length := by
    have := hvs.length_eq; simpa [ids] using this.symm
  unfold eval.given.reads_top_loop0_loop1 eval.given.reads_top_loop0_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => vs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ vs.val.length ∧ Lists.Grew nodes heap0 q.1 q.2.2.val ∧
      List.Forall₂ (ThunkRep nodes q.1.cells.val) (ids q.2.1) ((xs.take q.2.2.val).map Thunk.ready))
  · rintro ⟨h1, th, j⟩ ⟨hj, hgj, hthj⟩
    simp only at hj hgj hthj ⊢
    by_cases hlt : j.val < vs.val.length
    · have hcmp : j < alloc.vec.Vec.len vs := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : vs.val[j.val]? = some vs.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx]
      simp only [bind_ok]
      have hjx : j.val < xs.length := by omega
      obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hvj : ValueRep nodes heap0.cells.val (vs.val[j.val]).val xj := by
        have := given_forall₂_getElem? hvs j.val
        have e1 : (ids vs)[j.val]? = some (vs.val[j.val]).val := by simp [ids, hx]
        rw [e1, hxj] at this
        exact this
      have hvj' := Lists.repMono hgj.1 hvj
      obtain ⟨⟨i2, heap2⟩, h2, hg2, hth2⟩ := s1_spec_exists
        (Lists.thunk_ready_spec h1 vs.val[j.val] xj hgj.2.1
          (by have := hgj.2.2.1; omega) hvj')
      simp only at hg2 hth2
      rw [h2]
      simp only [bind_ok, uncurry]
      have hthl : th.val.length = j.val := by
        have := hthj.length_eq; simpa [ids, hjx.le, List.length_take] using this
      have hpush : th.val.length < Usize.max := by omega
      step as ⟨th1, hth1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · have := hgj.trans hg2
        rw [hj1]; exact this
      · rw [hj1]
        have hT : xs.take (j.val + 1) = xs.take j.val ++ [xj] := by
          rw [List.take_add_one, hxj]; rfl
        rw [hT, List.map_append]
        have : ids th1 = ids th ++ [i2.val] := by simp [ids, hth1]
        rw [this]
        exact List.rel_append (hthj.imp fun _ _ h => Lists.thunkMono hg2.1 h) (.cons hth2 .nil)
    · have hcmp : ¬ (j < alloc.vec.Vec.len vs) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = vs.val.length := by omega
      refine ⟨by rw [← this]; exact hgj, ?_⟩
      have hxl' : xs.take j.val = xs := by
        rw [List.take_of_length_le]; omega
      rw [hxl'] at hthj
      exact hthj
  · exact ⟨hk, hg, hth⟩


theorem gvr_mapM_length {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : xs.length = os.length := by
  induction os generalizing xs with
  | nil => simp at h; subst h; rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some] at h
      obtain ⟨ys, hys, h2⟩ := Option.bind_eq_some_iff.mp h
      have := Option.some.inj h2
      subst this
      simp [ih hys]
    | violation S hS => simp [Outcome.value?] at h

/-- The end of the reading of a list, as the Rust has it. -/
def gvrListFin (heap : eval.heap.Heap) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) :
    Result (ControlFlow (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Outcome × Usize) (eval.outcome.Stepped × eval.heap.Heap)) := do
  let s1 ← eval.outcomes.strict heap (alloc.vec.Vec.deref os)
  match s1 with
  | eval.outcomes.Strict.Values vs =>
    let (heap1, thunks) ←
      eval.given.reads_top_loop0_loop1 heap vs (alloc.vec.Vec.new Usize) 0#usize
    let (i6, heap2) ← eval.cells.value_list heap1 thunks
    ok (done (eval.outcome.Stepped.Done reads (eval.outcome.Outcome.Val i6), heap2))
  | eval.outcomes.Strict.Violation o => ok (done (eval.outcome.Stepped.Done reads o, heap))

theorem gvr_list_fin {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (henv : GvPure ctx heap c) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (hn : os.val.length ≤ 2 ^ 30)
    (hroom : heap.cells.val.length + os.val.length + 1 < Usize.max) {os' : List Outcome}
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    gvrListFin heap reads os ⦃ r =>
      ∃ (st' : eval.outcome.Stepped) (heap2 : eval.heap.Heap) (o : eval.outcome.Outcome)
        (o' : Outcome), r = .done (st', heap2) ∧ st' = .Done reads o ∧ HeapExtends heap heap2 ∧
        WfHeap ctx.program.exprs.nodes.val heap2.cells.val ∧ CellsSmall heap2 ∧
        heap2.cells.val.length ≤ heap.cells.val.length + os.val.length + 1 ∧
        OutcomeRep ctx.program.exprs.nodes.val heap2.cells.val o o' ∧
        strict os' (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o' ⦄ := by
  unfold gvrListFin
  obtain ⟨r, hr, hpost⟩ := gv_strict ctx heap c (alloc.vec.Vec.deref os) os' henv
    (by rw [deref_val]; exact hos)
  simp only [hr, bind_ok]
  obtain ⟨_, hWP, hwf, hδ, hcs⟩ := henv
  have hosl := hos.length_eq
  cases r with
  | Values vs =>
    obtain ⟨xs, hxs, hvs⟩ := hpost
    have hxsl : xs.length = os'.length := gvr_mapM_length hxs
    have hvl : vs.val.length = xs.length := by
      have := hvs.length_eq; simpa [ids] using this
    have hloop := gvr_thunks_loop vs xs heap hvs (by omega) heap (alloc.vec.Vec.new Usize) 0#usize
      (by simp) ⟨List.prefix_refl _, hwf, by omega, id⟩ (by simp [ids, alloc.vec.Vec.new])
    obtain ⟨⟨heap1, thunks⟩, h1, hg1, hth⟩ := s1_spec_exists hloop
    simp only at hg1 hth
    dsimp only
    rw [h1]
    simp only [bind_ok, uncurry]
    have hthl : thunks.val.length ≤ 2 ^ 30 := by
      have := hth.length_eq; simp [ids] at this; omega
    obtain ⟨⟨i6, heap2⟩, h2, hg2, hval⟩ := s1_spec_exists
      (Lists.value_list_spec heap1 thunks (xs.map Thunk.ready) hg1.2.1
        (by have := hg1.2.2.1; omega) hthl hth)
    simp only at hg2 hval
    rw [h2]
    simp only [bind_ok, uncurry, spec_ok]
    refine ⟨_, heap2, .Val i6, .val (.list (xs.map Thunk.ready)), rfl, rfl, hg1.1.trans hg2.1, hg2.2.1,
      hg2.2.2.2 (hg1.2.2.2 hcs), by have := hg1.2.2.1; have := hg2.2.2.1; omega, .val hval, ?_⟩
    unfold strict
    simp [gvr_isVal_of_mapM hxs, hxs]
  | Violation o =>
    obtain ⟨hn', hrep⟩ := hpost
    cases ho' : Outcome.needed os' with
    | none => rw [ho'] at hrep; simp [OptOutcomeRep] at hrep
    | some o' =>
      rw [ho'] at hrep
      simp only [OptOutcomeRep] at hrep
      simp only [spec_ok]
      refine ⟨_, heap, o, o', rfl, rfl, List.prefix_refl _, hwf, hcs, by omega, hrep, ?_⟩
      unfold strict
      simp [hn', ho']

end Lemma.Link
