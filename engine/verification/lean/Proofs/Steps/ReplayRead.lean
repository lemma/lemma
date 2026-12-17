module
public import Proofs.Heap.Frame
public import Proofs.Steps.Replay
public import Proofs.Steps.GivenAmountLoopEq
public import Proofs.Steps.ListsMemo

/-! The readers of the heap and of the memo give in an extension what they gave: the cells and the
ranges of the arrays of a heap are those of an extension, and the first entry of a place in a
memo is the first entry of it in a memo whose entries extend it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

/-- A loop whose body gives in the second run what it gives in the first, and whose state
decreases in a measure when it continues, gives in the second run what it gives in the first. -/
theorem loop_ext {α β : Type} (m : α → Nat) {b0 b1 : α → Result (ControlFlow α β)}
    (hb : ∀ x r, b0 x = ok r → b1 x = ok r ∧ ∀ x', r = cont x' → m x' < m x) :
    ∀ x y, loop b0 x = ok y → loop b1 x = ok y := by
  suffices ∀ n x, m x = n → ∀ y, loop b0 x = ok y → loop b1 x = ok y by
    intro x; exact this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx y H
    obtain ⟨r, hr, hcase⟩ := ga_loop_ok b0 x y H
    obtain ⟨hr1, hdec⟩ := hb x r hr
    rcases hcase with ⟨x', rfl, H'⟩ | rfl
    · rw [ga_loop_cont b1 x x' hr1]
      exact ih (m x') (by rw [← hx]; exact hdec x' rfl) x' rfl y H'
    · exact ga_loop_done b1 x y hr1

theorem index_ok_get {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (H : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index] at H
  exact (vec_index_usize_eq_ok_iff _ _ _).mp H

/-- A cell of a heap is that cell of an extension. -/
theorem rx_cell {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {i : Usize} {c : eval.heap.Cell}
    (H : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h0.cells i =
      ok c) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells i = ok c :=
  gv_index_ok (cell_ext hx (index_ok_get H))

/-- A range of an array is that range of an array that extends it. -/
theorem rx_range {α : Type} {xs ys : alloc.vec.Vec (alloc.vec.Vec α)} (he : ChunksExtend xs.val ys.val)
    {s : eval.heap.Span} {sl : Slice α} (H : eval.heap.range_of (alloc.vec.Vec.deref xs) s = ok sl) :
    eval.heap.range_of (alloc.vec.Vec.deref ys) s = ok sl := by
  obtain ⟨hin, hv⟩ := (range_of_eq_ok_iff _ _ _).mp H
  exact (range_of_eq_ok_iff _ _ _).mpr ⟨spanIn_extend he hin, by rw [spanOf_extend he hin]; exact hv⟩

section Heap

variable {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h)
include hx

theorem rx_ids_of {s : eval.heap.Span} {r : Slice Usize} (H : h0.ids_of s = ok r) :
    h.ids_of s = ok r := by
  unfold eval.heap.Heap.ids_of at H ⊢
  exact rx_range hx.2.1 H

theorem rx_words_of {s : eval.heap.Span} {r : Slice U32} (H : h0.words_of s = ok r) :
    h.words_of s = ok r := by
  unfold eval.heap.Heap.words_of at H ⊢
  exact rx_range hx.2.2.1 H

theorem rx_dims_of {s : eval.heap.Span} {r : Slice (Usize × I64)} (H : h0.dims_of s = ok r) :
    h.dims_of s = ok r := by
  unfold eval.heap.Heap.dims_of at H ⊢
  exact rx_range hx.2.2.2.1 H

theorem rx_args_of {s : eval.heap.Span} {r : Slice eval.heap.Arg} (H : h0.args_of s = ok r) :
    h.args_of s = ok r := by
  unfold eval.heap.Heap.args_of at H ⊢
  exact rx_range hx.2.2.2.2.2.1 H

theorem rx_rational {x : eval.heap.Number} {q : math.rationals.Rational}
    (H : h0.rational x = ok q) : h.rational x = ok q := by
  unfold eval.heap.Heap.rational at H ⊢
  cases x with
  | Small _ => exact H
  | Large neg s n =>
    dsimp only at H ⊢
    obtain ⟨w, hw, H⟩ := gvr_bind_ok_inv H
    rw [rx_range hx.2.2.1 hw, bind_ok]
    exact H

theorem rx_frame_instance {f r : Usize} (H : eval.cells.frame_instance h0 f = ok r) :
    eval.cells.frame_instance h f = ok r := by
  unfold eval.cells.frame_instance at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  exact H

theorem rx_frame_owner {f : Usize} {r : Option Usize} (H : eval.cells.frame_owner h0 f = ok r) :
    eval.cells.frame_owner h f = ok r := by
  unfold eval.cells.frame_owner at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  exact H

theorem rx_instance_definition {i r : Usize} (H : eval.cells.instance_definition h0 i = ok r) :
    eval.cells.instance_definition h i = ok r := by
  unfold eval.cells.instance_definition at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  exact H

theorem rx_instance_path {i r : Usize} (H : eval.cells.instance_path h0 i = ok r) :
    eval.cells.instance_path h i = ok r := by
  unfold eval.cells.instance_path at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  exact H

theorem rx_instance_of_value {v : Usize} {r : Option Usize}
    (H : eval.cells.instance_of_value h0 v = ok r) : eval.cells.instance_of_value h v = ok r := by
  unfold eval.cells.instance_of_value at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  exact H

theorem rx_instance_argument {i l : Usize} {r : Option Usize}
    (H : eval.cells.instance_argument h0 i l = ok r) : eval.cells.instance_argument h i l = ok r := by
  unfold eval.cells.instance_argument at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  all_goals first
    | exact H
    | (obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
       rw [rx_args_of hx ha, bind_ok]
       exact H)

theorem rx_num_of {v : Usize} {r : Option math.rationals.Rational}
    (H : eval.cells.num_of h0 v = ok r) : eval.cells.num_of h v = ok r := by
  unfold eval.cells.num_of at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  all_goals first
    | exact H
    | (obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
       rw [rx_rational hx ha, bind_ok]
       exact H)

theorem rx_operand_of {v : Usize} {r : Option primitives.Operand}
    (H : eval.cells.operand_of h0 v = ok r) : eval.cells.operand_of h v = ok r := by
  unfold eval.cells.operand_of at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  case Num x =>
    obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
    rw [rx_rational hx ha, bind_ok]
    exact H
  case Amount x m =>
    cases m <;> dsimp only at H ⊢
    case Ratio =>
      obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
      rw [rx_rational hx ha, bind_ok]
      exact H
    case Dimension d =>
      obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
      rw [rx_rational hx ha, bind_ok]
      obtain ⟨b, hb, H⟩ := gvr_bind_ok_inv H
      rw [rx_dims_of hx hb, bind_ok]
      exact H
  case Text s =>
    obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
    rw [rx_words_of hx ha, bind_ok]
    exact H
  case Radical | Pair =>
    obtain ⟨o, ho, H⟩ := gvr_bind_ok_inv H
    rw [(okTo_orders_sc_of hx v).run o ho, bind_ok]
    obtain ⟨s, hs, H⟩ := gvr_bind_ok_inv H
    rw [hs, bind_ok]
    obtain ⟨d, hd, H⟩ := gvr_bind_ok_inv H
    rw [rx_dims_of hx hd, bind_ok]
    exact H
  all_goals exact H

end Heap

/-! ## The memo -/

/-- A memo that extends the memo `memo0`: its entries extend those of `memo0`, the indices of both
agree with their entries, and no two of its entries have the same place. -/
def MemoExt (memo0 memo : eval.outcome.Memo) : Prop :=
  memo0.entries.val <+: memo.entries.val ∧ MemoIndexAgrees memo0 ∧ MemoIndexAgrees memo ∧
    (memo.entries.val.map (·.place)).Nodup

theorem rx_index_of {memo0 memo : eval.outcome.Memo} (hp : MemoExt memo0 memo)
    {p : eval.outcome.Place} {f : Usize} (H : eval.outcome.Memo.index_of memo0 p = ok (some f)) :
    eval.outcome.Memo.index_of memo p = ok (some f) := by
  obtain ⟨o0, ho0, hf0⟩ := s1_spec_exists (MemoSpec.index_of_spec memo0 p hp.2.1)
  rw [H] at ho0
  cases (Result.ok_injective ho0)
  obtain ⟨e, he, hep⟩ := hf0
  have he' : memo.entries.val[f.val]? = some e := by
    obtain ⟨t, ht⟩ := hp.1
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
    exact he
  obtain ⟨o, ho, hx⟩ := s1_spec_exists (MemoSpec.index_of_exact memo p hp.2.2.1 hp.2.2.2)
  rw [ho]
  cases o with
  | none => simp at hx; exact (hx f.val e he' hep).elim
  | some g =>
    have := (hx f.val).mpr ⟨e, he', hep⟩
    simp only [Option.map_some, Option.some.injEq] at this
    rw [UScalar.eq_of_val_eq this]

theorem rx_get {memo0 memo : eval.outcome.Memo} (hp : MemoExt memo0 memo)
    {p : eval.outcome.Place} {o : eval.outcome.Outcome}
    (H : eval.reads.get memo0 p = ok (some o)) : eval.reads.get memo p = ok (some o) := by
  unfold eval.reads.get at H ⊢
  obtain ⟨i, hi, H⟩ := gvr_bind_ok_inv H
  cases i with
  | none => simp at H
  | some f =>
    obtain ⟨o0, ho0, hf0⟩ := s1_spec_exists (MemoSpec.index_of_spec memo0 p hp.2.1)
    rw [hi] at ho0
    cases (Result.ok_injective ho0)
    obtain ⟨e, he', -⟩ := hf0
    obtain ⟨t, ht⟩ := hp.1
    obtain ⟨hf, -⟩ := List.getElem?_eq_some_iff.mp he'
    have he2 : memo.entries.val[f.val]? = some e := by
      rw [← ht, List.getElem?_append_left hf]
      exact he'
    rw [rx_index_of hp hi, bind_ok]
    simp only [core.option.Option.map,
      eval.reads.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOutcome.call_once,
      gv_index_ok he', gv_index_ok he2] at H ⊢
    exact H

/-- `force` of a thunk that gave an outcome gives it again in an extension of the heap and a memo
whose entries extend those of the memo. -/
theorem rx_force {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {memo0 memo : eval.outcome.Memo}
    (hp : MemoExt memo0 memo) {t : Usize}
    {rs : alloc.vec.Vec eval.outcome.Place} {o : eval.outcome.Outcome}
    (H : eval.reads.force h0 memo0 t = ok (.Got rs o)) :
    eval.reads.force h memo t = ok (.Got rs o) := by
  unfold eval.reads.force at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  case Pending e f =>
    obtain ⟨g, hg, H⟩ := gvr_bind_ok_inv H
    cases g with
    | none => simp at H
    | some o1 =>
      rw [rx_get hp hg, bind_ok]
      exact H
  all_goals exact H

end Lemma.Link.Replay
