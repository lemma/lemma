module
public import Proofs.Machine.Parts

/-! Package M (the machine): `has_place`, `has_id`, `add_place` and `add_id`: lists without
duplicates. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem has_place_loop_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {places : Slice eval.outcome.Place}
    {ps : List Place} (hps : List.Forall₂ (PlaceRep nodes cells) places.val ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes cells p π) (found : Bool)
    (i : Usize) (hi : i.val ≤ places.val.length)
    (hf : found = true ↔ ∃ (k : Nat) (x : Place), k < i.val ∧ ps[k]? = some x ∧ x = π) :
    eval.machine.has_place_loop places p found i ⦃ r => r = true ↔ π ∈ ps ⦄ := by
  have hlen := List.Forall₂.length_eq hps
  unfold eval.machine.has_place_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => places.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ places.val.length ∧
      (q.1 = true ↔ ∃ (k : Nat) (x : Place), k < q.2.val ∧ ps[k]? = some x ∧ x = π))
  · rintro ⟨f, j⟩ ⟨hj, hfj⟩
    simp only at hj hfj ⊢
    unfold eval.machine.has_place_loop.body
    by_cases hft : f = true
    · simp only [hft, ite_true, spec_ok]
      obtain ⟨k, x, hk, hx, rfl⟩ := hfj.mp hft
      exact ⟨fun _ => List.mem_of_getElem? hx, fun _ => by simp⟩
    · have hff : f = false := by simpa using hft
      subst hff
      by_cases hlt : j < Slice.len places
      · have hj' : j.val < places.val.length := by simpa using hlt
        simp only [Bool.false_eq_true, ite_false, hlt, ite_true]
        step as ⟨q, hq⟩
        have hjps : j.val < ps.length := by omega
        have hx : ps[j.val]? = some ps[j.val] := List.getElem?_eq_getElem hjps
        generalize hxdef : ps[j.val] = x at hx
        have hqrep : PlaceRep nodes cells q x := by
          have := (List.forall₂_iff_get.mp hps).2 j.val hj' hjps
          rw [hq]
          simpa [hxdef] using this
        have hsp := same_place_spec hn hw hqrep hp
        step with hsp as ⟨b, hb⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        constructor
        · intro hbt
          exact ⟨j.val, x, by omega, hx, hb.mp hbt⟩
        · rintro ⟨k, y, hk, hy, rfl⟩
          by_cases hkj : k = j.val
          · subst hkj
            rw [hx] at hy
            cases hy
            exact hb.mpr rfl
          · exfalso
            have := hfj.mpr ⟨k, y, by omega, hy, rfl⟩
            exact absurd this (by simp)
      · have hj' : places.val.length ≤ j.val := by simpa using hlt
        simp only [Bool.false_eq_true, ite_false, hlt, spec_ok]
        constructor
        · intro h; exact absurd h (by simp)
        · intro hm
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
          have hkl : k < ps.length := (List.getElem?_eq_some_iff.mp hk).1
          exact absurd (hfj.mpr ⟨k, π, by omega, hk, rfl⟩) (by simp)
  · exact ⟨hi, hf⟩

theorem has_place_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {places : Slice eval.outcome.Place}
    {ps : List Place} (hps : List.Forall₂ (PlaceRep nodes cells) places.val ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes cells p π) :
    eval.machine.has_place places p ⦃ r => r = true ↔ π ∈ ps ⦄ := by
  unfold eval.machine.has_place
  exact has_place_loop_spec hn hw hps hp false 0#usize (by simp) (by simp)

end Lemma.Machine
