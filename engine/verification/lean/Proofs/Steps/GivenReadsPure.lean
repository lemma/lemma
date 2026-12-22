module
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.PureOrders
public import Proofs.Steps.PureIntern
public import Proofs.Steps.GivenSpecs
public import Proofs.Math.LinkExact
public import Proofs.CommonRust

/-! `range_out` with the growth of the heap (`GvRangeOut`), `fits` for a number of
a request and `strict` for the readings of a supplied value, whose
environment (`GvPure`) has no room for the heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_ordered_range {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : GvPure ctx heap c) (a b : Usize) (x y : Value)
    (hroom : heap.cells.val.length + 1 < Usize.max)
    (hx : ValueRep ctx.program.exprs.nodes.val heap a.val x)
    (hy : ValueRep ctx.program.exprs.nodes.val heap b.val y) :
    eval.orders.ordered_range heap a b ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap' r.val (Ir.orderedRange x y) ⦄ := by
  obtain ⟨_, -, hwf, _, hsm, -⟩ := henv
  have hroom' : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  unfold eval.orders.ordered_range
  rw [ho]
  simp only [bind_ok]
  have key : ∀ (p q : Usize) (u v : Value),
      ValueRep ctx.program.exprs.nodes.val heap p.val u →
      ValueRep ctx.program.exprs.nodes.val heap q.val v →
      eval.heap.Heap.intern heap (.Range p q) ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap' r.val (.range u v) ⦄ := by
    intro p q u v hp hq
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_range hwf hroom' p q u v hp hq
    rw [hi]
    simp only [spec_ok]
    exact ⟨hint.1, hint.2.1, hint.2.2.2.1, s1_small_of_interned hsm hint (by simp [HeapSpec.DraftSmall]), hrep⟩
  cases o with
  | none =>
    have : opCmp x y = none := by cases hh : opCmp x y <;> simp_all [KdOptOrd]
    simpa [Ir.orderedRange, eval.orders.endpoints, uncurry, this] using key a b x y hx hy
  | some ord =>
    cases ord with
    | Less | Equal =>
      have : opCmp x y ≠ some .gt := by
        cases hh : opCmp x y <;> simp_all [KdOptOrd]
        rename_i p; cases p <;> simp_all [OrderingRep]
      simpa [Ir.orderedRange, eval.orders.endpoints, uncurry, this] using key a b x y hx hy
    | Greater =>
      have : opCmp x y = some .gt := by
        cases hh : opCmp x y <;> simp_all [KdOptOrd]
        rename_i p; cases p <;> simp_all [OrderingRep]
      simpa [Ir.orderedRange, eval.orders.endpoints, uncurry, this] using key b a y x hy hx

theorem gvRangeOut_proof : GvRangeOut := by
  intro ctx heap c vs xs henv hvs hroom
  unfold GvGives eval.lists.range_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  by_cases h2 : Slice.len vs = 2#usize
  · have hl : vs.val.length = 2 := by
      have := congrArg UScalar.val h2
      simpa [Slice.len_val] using this
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen ▸ hl : xs.length = 2)
    obtain ⟨a, b, hab, ha, hb⟩ := s1_vs_two hvs
    simp only [h2, ↓reduceIte]
    have e0 : vs.val[0]? = some a := by simp [hab]
    have e1 : vs.val[1]? = some b := by simp [hab]
    have i0 : Slice.index_usize vs 0#usize = ok a := by simp [Slice.index_usize, e0]
    have i1 : Slice.index_usize vs 1#usize = ok b := by simp [Slice.index_usize, e1]
    rw [i0, i1]
    simp only [bind_ok]
    obtain ⟨i3, heap1, hr, hp⟩ := s1_spec_exists_pair (gv_ordered_range henv a b x y hroom ha hb)
    rw [hr]
    simp only [bind_ok]
    refine ⟨_, _, rfl, hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.1, ?_⟩
    simpa [Ir.rangeOut, OptOutcomeRep] using OutcomeRep.val hp.2.2.2.2
  · have hl : ¬ vs.val.length = 2 := by
      intro h; apply h2; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h
    simp only [h2, ↓reduceIte]
    have : Ir.rangeOut xs = none := by
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp [Ir.rangeOut] at hlen ⊢
      omega
    rw [this]
    exact ⟨_, _, rfl, HeapSpec.heapExtends_refl _, by omega, henv.2.2.2.2.1, henv.2.2.1, trivial⟩

end Lemma.Link
