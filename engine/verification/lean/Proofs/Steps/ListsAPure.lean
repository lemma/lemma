module
public import Proofs.Steps.ListsFound
public import Proofs.Steps.PureProofs

/-! The pure functions of ranges (`engine/src/core/eval/lists.rs`): `range_out`,
`end_out`, `member_out`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem slice_len_eq (vs : Slice Usize) (k : Usize) :
    (Slice.len vs = k) ↔ vs.val.length = k.val := by
  constructor
  · intro h
    have := congrArg (fun u : Usize => u.val) h
    simpa [Slice.len_val] using this
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val] using h

theorem valuesRep_two {nodes : List ir.program.Node} {cs : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (h : ValuesRep nodes cs vs xs) (h2 : vs.val.length = 2) :
    ∃ a b x y, vs.val = [a, b] ∧ xs = [x, y] ∧ ValueRep nodes cs a.val x ∧
      ValueRep nodes cs b.val y := by
  unfold ValuesRep at h
  have hl := h.length_eq
  simp only [List.length_map] at hl
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp h2
  rw [hab] at h
  simp only [List.map_cons, List.map_nil] at h
  cases h with
  | cons h1 h' =>
    cases h' with
    | cons h2' h'' =>
      cases h''
      rename_i x y
      exact ⟨a, b, x, y, hab, rfl, h1, h2'⟩

theorem valuesRep_length {nodes : List ir.program.Node} {cs : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (h : ValuesRep nodes cs vs xs) : vs.val.length = xs.length := by
  have := h.length_eq
  simpa using this

end Lemma.Link.Lists
