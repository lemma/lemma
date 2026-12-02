module
public import Proofs.Steps.StepKit

/-! Package S1: the rule of `boolean`, `number`, `text` and `self` (`StepRefines.leaf`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_node_index (ctx : eval.context.Ctx) (place : eval.outcome.Place) (n : ir.program.Node)
    (h : ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
      ctx.program.exprs.nodes place.expr = ok n := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem s1_room_succ {heap : eval.heap.Heap} (h : S1Room heap) :
    heap.cells.val.length + 1 ≤ Usize.max := by
  unfold S1Room HeapRoom at h; omega

/-- The rule of `boolean`, `number`, `text` and `self`, for a heap with room. -/
theorem stepAt_leaf_room : S1StepAt Fam.leaf := by
  rintro ctx heap c L memo es place π henv hroom hπ hfam hfit -
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ hroom
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | boolean b =>
    cases hex with
    | boolean hn =>
      obtain ⟨v, heap1, hv, hint, hrep⟩ := s1_value_bool hwf hwe hroom' b
      have hexec : eval.steps.step ctx heap memo place =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        rw [hv]
        simp only [bind_ok]
        rfl
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint (by simp [S1CellSmall])) hrep (fun M => Step.boolean) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | number q =>
    cases hex with
    | number hn hv hq hs =>
      rename_i r
      have hfq : Fits q := hfit q rfl
      subst hq
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_num hwf hwe hroom' r (Rational.valid_iff.mpr ⟨hv, hfq⟩)
      have hexec : eval.steps.step ctx heap memo place =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok, rational_clone_eq]
        rw [hv']
        simp only [bind_ok]
        rfl
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint (by simp [S1CellSmall])) hrep (fun M => Step.number) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | text ps =>
    cases hex with
    | text hn hp =>
      rename_i s
      obtain ⟨cw, hcw, hcwv⟩ := s1_spec_exists (kd_copy_words_spec (alloc.vec.Vec.deref s))
      have hcwv' : cw.val = s.val := by rw [hcwv, s1_deref_val]
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_text hwf hwe hroom' cw ps
        (by rw [hcwv']; exact hp)
      have hexec : eval.steps.step ctx heap memo place =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        rw [hcw]
        simp only [bind_ok]
        rw [hv']
        simp only [bind_ok]
        rfl
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint (by simp [S1CellSmall])) hrep (fun M => Step.text) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | self =>
    cases hex with
    | self hn =>
      cases hfr with
      | @mk _ j bs o I bl ol hc hj hb ho =>
        obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_inst hwf hwe hroom' j I hj
        have hfi : eval.cells.frame_instance heap place.frame = ok j := by
          unfold eval.cells.frame_instance
          rw [given_index_cell heap place.frame _ hc]
          simp
        have hexec : eval.steps.step ctx heap memo place =
            ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
          unfold eval.steps.step
          rw [s1_node_index ctx place _ hn]
          simp only [bind_ok]
          unfold eval.steps.step_self
          rw [hfi]
          simp only [bind_ok]
          rw [hv']
          simp only [bind_ok]
          rfl
        refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint (by simp [S1CellSmall])) hrep (fun M => Step.self) ?_
        intro M rs' o' hs
        cases hs
        exact ⟨rfl, rfl⟩
  | _ => exact absurd hfam (by simp [Fam.leaf])

end Lemma.Link
