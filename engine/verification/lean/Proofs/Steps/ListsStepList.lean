module
public import Proofs.Steps.ListsStepGen
public import Proofs.Steps.ListsStepMap

/-! The rules of `list` and `append`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


theorem step_list_loop_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (place : eval.outcome.Place) (es : Slice Usize) (xs : List Expr) (Φ : Frame)
    (hprog : WfExprs nodes) (hlen : heap0.cells.val.length + es.val.length < Usize.max)
    (hΦ : FrameRep nodes heap0 place.frame.val Φ)
    (hes : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) xs)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize)
    (hj : j.val ≤ es.val.length) (hg : Grew nodes heap0 heap j.val)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((xs.take j.val).map fun e => Ir.Thunk.pending e Φ)) :
    eval.steps.list_thunks_loop plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer
      heap place.frame es thunks () j ⦃ r => ∃ out ts, r = (.Ok ts, out, ()) ∧
      Grew nodes heap0 out es.val.length ∧
      List.Forall₂ (ThunkRep nodes out) (ids ts) (xs.map fun e => Ir.Thunk.pending e Φ) ⦄ := by
  unfold eval.steps.list_thunks_loop
  have hlenT : xs.length = es.val.length := by simpa using hes.length_eq.symm
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × plan.occurrences.Direct × Usize) =>
      es.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ es.val.length ∧ Grew nodes heap0 q.1 q.2.2.2.val ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1)
        ((xs.take q.2.2.2.val).map fun e => Ir.Thunk.pending e Φ))
  · rintro ⟨hp, c, host, k⟩ ⟨hk, hgp, hc⟩
    simp only at hk hgp hc ⊢
    unfold eval.steps.list_thunks_loop.body
    dsimp only
    split_ifs with hlt
    · simp only [spec_ok]
      have : k.val = es.val.length := by
        have := Slice.len_val es
        scalar_tac
      refine ⟨hp,c,rfl,by rw [← this]; exact hgp, ?_⟩
      rw [this, ← hlenT, List.take_length] at hc
      exact hc
    · have hlt' : k.val < es.val.length := by
        have := Slice.len_val es
        scalar_tac
      have hkx : k.val < xs.length := by omega
      have hes' := List.forall₂_iff_get.mp hes
      have hes1 := hes'.2 k.val (by simpa using hlt') hkx
      rw [Lemma.Link.typ_slice_index es k _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      have hl1 : hp.cells.val.length + 2 ≤ Usize.max := by have := hgp.2.2.1; omega
      have hΦ' := Lemma.Link.HeapSpec.heapExtends_frame hgp.1 hΦ
      have hbe : ExprRep nodes (es.val[k.val]).val xs[k.val] := by simpa using hes1
      have hpd := thunk_pending_spec hp es.val[k.val] place.frame xs[k.val] Φ hgp.2.1 hprog hl1 hbe hΦ'
      obtain ⟨⟨i3,h2⟩,hpending,hg2,hpt⟩ := spec_imp_exists hpd
      simp only [
        plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.pending,hpending,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      have hl3 : c.val.length < Usize.max := by
        have := hc.length_eq
        simp only [ids, List.length_map, List.length_take] at this
        have := c.property
        omega
      step as ⟨c', hc'⟩
      step as ⟨k', hk'⟩
      have hg3 : Grew nodes heap0 h2 k'.val := by
        have := (hgp.trans hg2).mono (k := k.val + 1) (l := k'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, ?_, by omega⟩
      have hmono := Lemma.Link.HeapSpec.heapExtends_thunks (h' := h2) hg2.1 hc
      have hs := Lemma.Ir.AbsStep.f2_append_one hmono hpt
      have hids : ids c' = ids c ++ [i3.val] := by simp [ids, hc']
      rw [hids, hk', List.take_add_one, List.getElem?_eq_getElem hkx]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      exact hs
  · exact ⟨hj, hg, hth⟩

theorem step_list_char {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (place : eval.outcome.Place) (es : Slice Usize) (xs : List Expr) (Φ : Frame)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length + stepRoom + 2 ≤ Usize.max)
    (hes_len : es.val.length ≤ stepRoom)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hes : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) xs) :
    eval.steps.step_list heap place es ⦃ r => Grew nodes heap r.2 (es.val.length + 1) ∧
      ∃ rs o, r.1 = .Done rs o ∧
        DoneRep nodes r.2 rs o []
          (.val (.list (xs.map fun e => Ir.Thunk.pending e Φ))) ⦄ := by
  unfold eval.steps.step_list
  have hloop := step_list_loop_spec heap place es xs Φ hprog (by omega) hΦ hes heap
    (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl hwf).mono (by simp)) (by simp [ids])
  obtain ⟨_,loopRun,heap1,thunks,rfl,hg1,hth⟩ := spec_imp_exists hloop
  have hl1 : heap1.cells.val.length + 2 ≤ Usize.max := by have := hg1.2.2.1; omega
  have hlt := hth.length_eq
  simp only [ids, List.length_map] at hlt
  have hl30 : thunks.val.length ≤ stepRoom := by
    have := hes.length_eq; simp only [List.length_map] at this; omega
  have hvl := value_list_spec heap1 thunks _ hg1.2.1 hl1 hl30 hth
  unfold eval.cells.value_list at hvl
  obtain ⟨⟨v,heap2⟩,value,hg2,hvr⟩ := spec_imp_exists hvl
  simp only [eval.steps.try_step_list,eval.steps.list_thunks,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,loopRun,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,value,spec_ok]
  have hg3 : Grew nodes heap heap2 (es.val.length + 1) := hg1.trans hg2
  refine ⟨hg3, _, _, rfl, ?_, .val hvr⟩
  simp [alloc.vec.Vec.new]


end Lemma.Link.Lists
