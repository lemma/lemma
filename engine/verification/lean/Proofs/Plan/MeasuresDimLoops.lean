module
public import Proofs.Plan.MeasuresDimBase

/-! Package PM-C: `position`, `contains`, `single` (`engine/src/core/plan`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem position_spec (ids : Slice Usize) (m : Usize) :
    plan.measures.position ids m ⦃ o => match o with
      | none => ∀ x ∈ ids.val, x ≠ m
      | some p => ids.val[p.val]? = some m ⦄ := by
  unfold plan.measures.position plan.measures.position_loop
  apply loop.spec_decr_nat (measure := fun (q : Option Usize × Usize) => ids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ids.val.length ∧
      (q.1 = none → ∀ j, j < q.2.val → ids.val[j]? ≠ some m) ∧
      ∀ p, q.1 = some p → ids.val[p.val]? = some m)
  · rintro ⟨fd, k⟩ ⟨hk, h1, h2⟩
    simp only at hk h1 h2
    unfold plan.measures.position_loop.body
    cases fd with
    | some p =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact h2 p rfl
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hl : (Slice.len ids).val = ids.val.length := by simp
      by_cases hlt : k.val < ids.val.length
      · have : k < Slice.len ids := by scalar_tac
        simp only [this, ↓reduceIte]
        have hel : ids.val[k.val]? = some ids.val[k.val] := List.getElem?_eq_getElem hlt
        rw [mslice_at k hel]
        simp only [bind_ok]
        by_cases heq : ids.val[k.val] = m
        · simp only [heq, ↓reduceIte, bind_ok]
          step as ⟨k', hk'⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · intro h; simp at h
          · intro p hp; simp at hp; subst hp; simp [hel, heq]
        · have hne : ¬ (ids.val[k.val] = m) := heq
          simp only [hne, ↓reduceIte, bind_ok]
          step as ⟨k', hk'⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · intro _ j hj
            rcases Nat.lt_or_ge j k.val with hl2 | hl2
            · exact h1 rfl j hl2
            · have : j = k.val := by omega
              subst this; simp [hel]; exact fun h => heq (UScalar.eq_of_val_eq (by simpa using h))
          · intro p hp; simp at hp
      · have : ¬ k < Slice.len ids := by scalar_tac
        simp only [this, ↓reduceIte, spec_ok]
        intro x hx hxm
        obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
        have := h1 rfl j (by omega)
        apply this
        rw [List.getElem?_eq_getElem hj, hjx, hxm]
  · refine ⟨by simp, fun _ j hj => by simp at hj, fun p hp => by simp at hp⟩

theorem contains_spec (s : Slice Usize) (x : Usize) :
    plan.types.contains s x ⦃ b => b = true ↔ x ∈ s.val ⦄ := by
  unfold plan.types.contains plan.types.contains_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∃ j, j < q.2.val ∧ s.val[j]? = some x))
  · rintro ⟨fd, k⟩ ⟨hk, h1⟩
    simp only at hk h1
    unfold plan.types.contains_loop.body
    cases fd with
    | true =>
      simp only [↓reduceIte, spec_ok]
      obtain ⟨j, hj, hjx⟩ := h1.mp rfl
      exact ⟨fun _ => List.mem_of_getElem? hjx, fun _ => trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k.val < s.val.length
      · have : k < Slice.len s := by scalar_tac
        simp only [this, ↓reduceIte]
        have hel : s.val[k.val]? = some s.val[k.val] := List.getElem?_eq_getElem hlt
        rw [mslice_at k hel]
        simp only [bind_ok]
        step as ⟨k', hk'⟩
        refine ⟨by omega, ?_, by omega⟩
        constructor
        · intro h
          refine ⟨k.val, by omega, ?_⟩
          have : s.val[k.val] = x := by simpa using h
          rw [hel, this]
        · rintro ⟨j, hj, hjx⟩
          rcases Nat.lt_or_ge j k.val with hl2 | hl2
          · exfalso
            have := h1.mpr ⟨j, hl2, hjx⟩
            simp at this
          · have : j = k.val := by omega
            subst this
            rw [hel] at hjx
            simp [Option.some.inj hjx]
      · have : ¬ k < Slice.len s := by scalar_tac
        simp only [this, ↓reduceIte, spec_ok]
        constructor
        · intro h; simp at h
        · intro h
          obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem h
          have := h1.mpr ⟨j, by omega, by rw [List.getElem?_eq_getElem hj, hjx]⟩
          simp at this
  · refine ⟨by simp, ?_⟩
    simp

theorem single_spec (d : Usize) : plan.types.single d ⦃ v => v.val = [d] ⦄ := by
  unfold plan.types.single
  simp only [lift, bind_ok]
  unfold alloc.vec.Vec.extend_from_slice
  have hlen : (alloc.vec.Vec.new Usize).length + (Array.to_slice (Array.make 1#usize [d])).length ≤
      Usize.max := by simp [Array.to_slice]; scalar_tac
  simp only [hlen, ↓reduceDIte]
  have hc := List.clone_spec (clone := core.clone.CloneUsize.clone)
    (l := (Array.to_slice (Array.make 1#usize [d])).val) (by intro x _; rfl)
  apply spec_bind hc
  rintro l' ⟨h1, h2⟩
  simp only [spec_ok]
  simp [h1, alloc.vec.Vec.from, alloc.vec.Vec.new, alloc.vec.Vec.val, Array.to_slice]

end Lemma.Link.Meas
