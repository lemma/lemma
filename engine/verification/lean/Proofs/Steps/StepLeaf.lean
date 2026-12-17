module
public import Proofs.Steps.StepKit
public import Proofs.Steps.ListsFrame

/-! The rule of `boolean`, `number`, `text` and `self` (`StepRefines.leaf`). -/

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
    heap.cells.val.length + 2 ≤ Usize.max := by
  have := h.slack; omega

/-- The rule of `boolean`, `number`, `text` and `self`, for a heap with room. -/
theorem stepAt_leaf_room : S1StepAt Fam.leaf := by
  rintro ctx heap c L memo es place π henv hroom hπ hfam hfit hHas
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ hroom
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | boolean b =>
    cases hex with
    | boolean hn =>
      obtain ⟨v, heap1, hv, hint, hrep⟩ := s1_value_bool hwf hroom' b
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        rw [hv]
        simp only [bind_ok]
        rfl
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint trivial) hrep (fun M => Step.boolean) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | number q =>
    cases hex with
    | number hn hv hq hs =>
      rename_i r
      have hfq : Fits q := hfit q rfl
      subst hq
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_num hwf hroom' r (Rational.valid_iff.mpr ⟨hv, hfq⟩)
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok, rational_clone_eq]
        rw [hv']
        simp only [bind_ok]
        rfl
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint trivial) hrep (fun M => Step.number) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | text ps =>
    cases hex with
    | text hn hp =>
      rename_i s
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_text hwf hroom' (alloc.vec.Vec.deref s) ps
        (by rw [s1_deref_val]; exact hp)
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        rw [hv']
        simp only [bind_ok]
        rfl
      have hlen : ps.length < nameLimit := by
        rcases hHas with hH | ⟨m, u, hmu⟩
        · exact (henv.2.2.1.1.2.1.2.2.2.2.2.2.1 _ hH).2
        · cases hmu
      have hsm : HeapSpec.DraftSmall heap.cells.val.length (.Text (alloc.vec.Vec.deref s)) := by
        simp only [HeapSpec.DraftSmall, s1_deref_val]
        rw [← hp, List.length_map] at hlen
        exact hlen
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint hsm) hrep (fun M => Step.text) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | self =>
    cases hex with
    | self hn =>
      obtain ⟨I, bl, ol⟩ := Φ
      obtain ⟨j, o, hfi, -, hj, -⟩ := Lists.frame_instance_owner hfr
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_inst hwf hroom' j I hj
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        unfold eval.steps.step_self
        rw [hfi]
        simp only [bind_ok]
        rw [hv']
        simp only [bind_ok]
        rfl
      refine s1_stepAt_const hexec hint.1 hint.2.1 (by have := hint.2.2.2.1; omega) (s1_small_of_interned (s1_env_small henv) hint trivial) hrep (fun M => Step.self) ?_
      intro M rs' o' hs
      cases hs
      exact ⟨rfl, rfl⟩
  | _ => exact absurd hfam (by simp [Fam.leaf])

end Lemma.Link
