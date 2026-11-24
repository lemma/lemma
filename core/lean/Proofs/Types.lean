import Proofs.Loops
import Specification.Core

/-! Types (`core/src/types.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs Specification

theorem exists_getElem {α : Type} (l : List α) (P : α → Prop) :
    (∃ i, ∃ h : i < l.length, P l[i]) ↔ ∃ a ∈ l, P a := by
  constructor
  · rintro ⟨i, h, hp⟩; exact ⟨_, List.getElem_mem h, hp⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem ha
    exact ⟨i, h, hp⟩

theorem forall_getElem {α : Type} (l : List α) (P : α → Prop) :
    (∀ i, ∀ h : i < l.length, P l[i]) ↔ ∀ a ∈ l, P a := by
  constructor
  · intro hp a ha
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem ha
    exact hp i h
  · intro hp i h; exact hp _ (List.getElem_mem h)

@[step]
theorem is_among_spec (ds : Slice Usize) (d : Usize) :
    types.is_among ds d ⦃ b => b = true ↔ d ∈ ds.val ⦄ := by
  unfold types.is_among types.is_among_loop
  refine spec_mono (any_loop_spec (Slice.len ds) (types.is_at ds d)
    (P := fun i => ∃ h : i < ds.val.length, ds.val[i] = d) ?_
    (types.is_among_loop.body ds d) fun _ _ => rfl) fun b hb => ?_
  · intro i hi
    have hi' : i.val < ds.val.length := by scalar_tac
    unfold types.is_at
    step as ⟨j, hj⟩
    simp [hj, hi']
  · rw [hb]
    constructor
    · rintro ⟨i, -, h, rfl⟩; exact List.getElem_mem h
    · intro hm
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hm
      exact ⟨i, by simpa using h, h, rfl⟩

/-- `all_loop_spec` over the elements of a slice. -/
theorem all_elements_spec {α : Type} (s : Slice α) (f : Usize → Result Bool) {P : α → Prop}
    (hf : ∀ (i : Usize) (h : i.val < s.val.length), f i ⦃ b => b = true ↔ P s.val[i.val] ⦄)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < Slice.len s then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ ∀ a ∈ s.val, P a ⦄ := by
  refine spec_mono (all_loop_spec (Slice.len s) f
    (P := fun i => ∀ h : i < s.val.length, P s.val[i]) ?_ body hbody) fun b hb => ?_
  · intro i hi
    have hi' : i.val < s.val.length := by scalar_tac
    refine spec_mono (hf i hi') fun b hb => ?_
    rw [hb]
    exact ⟨fun h _ => h, fun h => h hi'⟩
  · rw [hb, ← forall_getElem]
    constructor
    · intro h i hi; exact h i (by simpa using hi) hi
    · intro h i _ hi; exact h i hi

@[step]
theorem is_subset_spec (a b : Slice Usize) :
    types.is_subset a b ⦃ r => r = true ↔ ∀ d ∈ a.val, d ∈ b.val ⦄ := by
  unfold types.is_subset types.is_subset_loop
  refine all_elements_spec a (types.is_member a b) (fun i hi => ?_)
    (types.is_subset_loop.body a b) fun _ _ => rfl
  unfold types.is_member
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [hr, hd]

end Lemma.Proofs
