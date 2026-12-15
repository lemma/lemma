module
public import Specification.Link.Steps

/-! The small functions of `engine/src/core/eval/cells.rs` that the rule of `given` uses: what they give
for a cell of the heap (package S2). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The cell at an index of a heap, when the index is in range. -/
theorem given_index_cell (heap : eval.heap.Heap) (i : Usize) (c : eval.heap.Cell)
    (h : heap.cells.val[i.val]? = some c) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells i
      = ok c := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem given_instance_definition (heap : eval.heap.Heap) (i d p : Usize)
    (args : eval.heap.Span)
    (h : heap.cells.val[i.val]? = some (.Instance d p args)) :
    eval.cells.instance_definition heap i = ok d := by
  unfold eval.cells.instance_definition
  rw [given_index_cell heap i _ h]
  simp

theorem given_instance_path (heap : eval.heap.Heap) (i d p : Usize)
    (args : eval.heap.Span)
    (h : heap.cells.val[i.val]? = some (.Instance d p args)) :
    eval.cells.instance_path heap i = ok p := by
  unfold eval.cells.instance_path
  rw [given_index_cell heap i _ h]
  simp

theorem given_frame_root_instance (heap : eval.heap.Heap) (f i : Usize) (o : Option Usize)
    (h : heap.cells.val[f.val]? = some (.FrameRoot i o)) :
    eval.cells.frame_instance heap f = ok i := by
  unfold eval.cells.frame_instance
  rw [given_index_cell heap f _ h]
  simp

theorem given_frame_instance (heap : eval.heap.Heap) (f i : Usize) (o : Option Usize)
    (b : eval.heap.Bind) (p : Usize)
    (h : heap.cells.val[f.val]? = some (.Frame i o b p)) :
    eval.cells.frame_instance heap f = ok i := by
  unfold eval.cells.frame_instance
  rw [given_index_cell heap f _ h]
  simp

theorem given_instance_of_value (heap : eval.heap.Heap) (v i : Usize)
    (h : heap.cells.val[v.val]? = some (.Inst i)) :
    eval.cells.instance_of_value heap v = ok (some i) := by
  unfold eval.cells.instance_of_value
  rw [given_index_cell heap v _ h]
  simp

theorem given_instance_of_value_other (heap : eval.heap.Heap) (v : Usize) (c : eval.heap.Cell)
    (h : heap.cells.val[v.val]? = some c) (hc : ∀ i, c ≠ .Inst i) :
    eval.cells.instance_of_value heap v = ok none := by
  unfold eval.cells.instance_of_value
  rw [given_index_cell heap v _ h]
  cases c <;> first | exact absurd rfl (hc _) | simp

/-- The thunk of the first argument that binds a label, as `Instance.argument`. -/
theorem given_instance_argument_loop (label : Usize) (args : Slice eval.heap.Arg)
    (found : Option Usize) (i : Usize) (hi : i.val ≤ args.val.length)
    (hf : found = ((args.val.take i.val).find? (fun a => a.label = label)).map (·.thunk)) :
    eval.cells.instance_argument_loop label args found i
      ⦃ r => r = ((args.val.find? (fun a => a.label = label)).map (·.thunk)) ⦄ := by
  unfold eval.cells.instance_argument_loop
  apply loop.spec_decr_nat (measure := fun (q : Option Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      q.1 = ((args.val.take q.2.val).find? (fun a => a.label = label)).map (·.thunk))
  · rintro ⟨fnd, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.cells.instance_argument_loop.body
    have hall : ∀ r : Option eval.heap.Arg, (List.find? (fun a => decide (a.label = label))
        (List.take j.val args.val)) = r → r.isSome →
        List.find? (fun a => decide (a.label = label)) args.val = r := by
      intro r hr hs
      conv_lhs => rw [← List.take_append_drop j.val args.val]
      rw [List.find?_append, hr]
      cases r <;> simp_all
    by_cases hn : fnd.isSome
    · have hs : (List.find? (fun a => decide (a.label = label)) (List.take j.val args.val)).isSome := by
        rw [hq] at hn; simpa using hn
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
      simp only [core.option.Option.is_none, Option.isNone_iff_eq_none]
      have : fnd ≠ none := by intro h; simp [h] at hn
      simp only [hq, ha, hall (some a) ha rfl]
      simp
    · have hn' : fnd = none := by simpa using hn
      simp only [core.option.Option.is_none, hn']
      simp only [Option.isNone_none, ite_true]
      split
      · rename_i hlt
        have hj' : j.val < args.val.length := by scalar_tac
        have hfind : List.find? (fun a => decide (a.label = label)) (List.take j.val args.val) = none := by
          rw [hq] at hn'; simpa using hn'
        have hta : List.take (j.val + 1) args.val = List.take j.val args.val ++ [args.val[j.val]] := by
          rw [List.take_add_one]; simp [hj']
        step*
        subst a_post
        split
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi2, hta, List.find?_append, hfind]
          simp [hl]
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi2, hta, List.find?_append, hfind]
          simp [hl]
      · rename_i hlt
        have : j.val = args.val.length := by scalar_tac
        have ht : List.take j.val args.val = args.val := List.take_of_length_le (by omega)
        rw [ht, hn'] at hq
        simp only [spec_ok]
        symm at hq
        simpa using hq
  · exact ⟨hi, hf⟩

end Lemma.Link
