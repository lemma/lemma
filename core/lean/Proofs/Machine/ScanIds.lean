module
public import Proofs.Machine.Has
public import Proofs.Machine.IdStacks

/-! Package M3 (the sweep scan): `has_id`, `add_id` and `add_place`, lists of ids and places
without duplicates. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem scan_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem scan_vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem has_id_loop_spec (ids : Slice Usize) (x : Usize) (found : Bool) (i : Usize)
    (hi : i.val ≤ ids.val.length) (hf : found = true ↔ x ∈ ids.val.take i.val) :
    eval.machine.has_id_loop ids x found i ⦃ r => r = true ↔ x ∈ ids.val ⦄ := by
  unfold eval.machine.has_id_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => ids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ids.val.length ∧ (q.1 = true ↔ x ∈ ids.val.take q.2.val))
  · rintro ⟨f, j⟩ ⟨hj, hfj⟩
    simp only at hj hfj ⊢
    unfold eval.machine.has_id_loop.body
    by_cases hft : f = true
    · simp only [hft, ite_true, spec_ok]
      exact ⟨fun _ => List.mem_of_mem_take (hfj.mp hft), fun _ => by simp⟩
    · have hff : f = false := by simpa using hft
      subst hff
      by_cases hlt : j < Slice.len ids
      · have hj' : j.val < ids.val.length := by simpa using hlt
        simp only [Bool.false_eq_true, ite_false, hlt, ite_true]
        step as ⟨y, hy⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hnot : x ∉ ids.val.take j.val := fun h => absurd (hfj.mpr h) (by simp)
        rw [hj1, List.take_add_one, List.getElem?_eq_getElem hj', ← hy]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, hnot, false_or,
          decide_eq_true_eq]
        exact eq_comm
      · have hj' : ids.val.length ≤ j.val := by simpa using hlt
        simp only [Bool.false_eq_true, ite_false, hlt, spec_ok]
        have := hfj
        rw [List.take_of_length_le (by omega)] at this
        simpa using this.symm
  · exact ⟨hi, hf⟩

theorem has_id_spec (ids : Slice Usize) (x : Usize) :
    eval.machine.has_id ids x ⦃ r => r = true ↔ x ∈ ids.val ⦄ := by
  unfold eval.machine.has_id
  exact has_id_loop_spec ids x false 0#usize (by simp) (by simp)

theorem add_id_spec (ids : alloc.vec.Vec Usize) (x : Usize)
    (hlen : ids.val.length < Usize.max) :
    eval.machine.add_id ids x ⦃ r =>
      (r.val = ids.val ∧ x ∈ ids.val) ∨ (r.val = ids.val ++ [x] ∧ x ∉ ids.val) ⦄ := by
  unfold eval.machine.add_id
  have h := has_id_spec (alloc.vec.Vec.deref ids) x
  step with h as ⟨b, hb⟩
  rw [scan_deref_val] at hb
  by_cases hbt : b = true
  · simp only [hbt, ite_true, spec_ok]
    exact Or.inl ⟨trivial, hb.mp hbt⟩
  · have hbf : b = false := by simpa using hbt
    subst hbf
    simp only [Bool.false_eq_true, ite_false]
    step with alloc.vec.Vec.push_spec ids x hlen as ⟨v, hv⟩
    exact Or.inr ⟨hv, fun hm => by simpa using hb.mpr hm⟩

theorem add_place_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {places : alloc.vec.Vec eval.outcome.Place}
    {ps : List Place} (hps : List.Forall₂ (PlaceRep nodes cells) places.val ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes cells p π)
    (hlen : places.val.length < Usize.max) :
    eval.machine.add_place places p ⦃ r =>
      (r.val = places.val ∧ π ∈ ps) ∨ (r.val = places.val ++ [p] ∧ π ∉ ps) ⦄ := by
  unfold eval.machine.add_place
  have h := has_place_spec hn hw (places := alloc.vec.Vec.deref places) (by rw [scan_deref_val]; exact hps) hp
  step with h as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ite_true, spec_ok]
    exact Or.inl ⟨trivial, hb.mp hbt⟩
  · have hbf : b = false := by simpa using hbt
    subst hbf
    simp only [Bool.false_eq_true, ite_false]
    step with alloc.vec.Vec.push_spec places p hlen as ⟨v, hv⟩
    exact Or.inr ⟨hv, fun hm => by simpa using hb.mpr hm⟩

end Lemma.Machine
