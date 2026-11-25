import Generated.LemmaCore
import Proofs.Basic

/-! Loops that check or find something at every index (`core/src/math/loops.rs`), and the vector
with one more element (`core/src/math/vectors.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- A loop that checks every index. -/
theorem all_loop_spec {F : Type} {inst : core.ops.function.Fn F Usize Bool} {holds : F}
    (n : Usize) (f : Usize → Result Bool) {P : Nat → Prop}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ b => b = true ↔ P i.val ⦄)
    (hcall : ∀ i, inst.call holds i = f i := by intro; rfl) :
    math.loops.all inst n holds ⦃ r => r = true ↔ ∀ i, i < n.val → P i ⦄ := by
  unfold math.loops.all math.loops.all_loop math.loops.all_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.1 = true ↔ ∀ i, i < q.2.val → P i))
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hcall]
    split_ifs with hc ha
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨b, hb⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb, hi'']
      have hall := h.mp ha
      constructor
      · intro hp j hj
        rcases Nat.lt_or_ge j i.val with hl | hl
        · exact hall j hl
        · have : j = i.val := by omega
          exact this ▸ hp
      · intro hp; exact hp i.val (by omega)
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx ha
      · intro hp; exact h.mpr fun j hj => hp j (by omega)
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp⟩

/-- A loop that looks for an index. -/
theorem any_loop_spec {F : Type} {inst : core.ops.function.Fn F Usize Bool} {holds : F}
    (n : Usize) (f : Usize → Result Bool) {P : Nat → Prop}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ b => b = true ↔ P i.val ⦄)
    (hcall : ∀ i, inst.call holds i = f i := by intro; rfl) :
    math.loops.any inst n holds ⦃ r => r = true ↔ ∃ i, i < n.val ∧ P i ⦄ := by
  unfold math.loops.any math.loops.any_loop math.loops.any_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.1 = true ↔ ∃ i, i < q.2.val ∧ P i))
  · rintro ⟨any, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hcall]
    split_ifs with hc ha
    · simp only [spec_ok]
      obtain ⟨j, hj, hp⟩ := h.mp ha
      exact ⟨fun _ => ⟨j, by omega, hp⟩, fun _ => ha⟩
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨b, hb⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb, hi'']
      constructor
      · intro hp; exact ⟨i.val, by omega, hp⟩
      · rintro ⟨j, hj, hp⟩
        rcases Nat.lt_or_ge j i.val with hl | hl
        · exact absurd (h.mpr ⟨j, hl, hp⟩) ha
        · have : j = i.val := by omega
          exact this ▸ hp
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp⟩

/-- A loop that finds the first index at which something is. -/
theorem find_loop_spec {α F : Type} {inst : core.ops.function.Fn F Usize (Option α)} {look : F}
    (n : Usize) (f : Usize → Result (Option α)) {g : Nat → Option α}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ r => r = g i.val ⦄)
    (hcall : ∀ i, inst.call look i = f i := by intro; rfl) :
    math.loops.find_first inst n look ⦃ r => r = (List.range n.val).findSome? g ⦄ := by
  unfold math.loops.find_first math.loops.find_first_loop math.loops.find_first_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Option α × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1 = (List.range q.2.val).findSome? g)
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hcall]
    split_ifs with hc ha
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨b, hb⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.range_succ, List.findSome?_append, ← h, hb]
      rw [Option.isNone_iff_eq_none.mp ha]
      simp
    · simp only [spec_ok]
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr ha)
      have hsplit : n.val = i.val + (n.val - i.val) := by omega
      rw [hsplit, List.range_add, List.findSome?_append, ← h, hx]
      rfl
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp⟩

@[step]
theorem pushed_spec {α : Type} (v : alloc.vec.Vec α) (a : α) (h : v.val.length < Usize.max) :
    math.vectors.pushed v a ⦃ r => r.val = v.val ++ [a] ⦄ := by
  unfold math.vectors.pushed
  step as ⟨r, hr⟩
  exact hr

end Lemma.Proofs
