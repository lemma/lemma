module
public import Proofs.Steps.GivenAt

/-! The parts of the proof that `instance_at` is sound (it gives an instance that
`InstanceAt` finds in the memo, whenever it ends): partial correctness of loops, and the functions
that the loop calls, for a cell that is known to stand for a value. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_bind_elim {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- Partial correctness of a loop: what holds of every state of the loop that it ends with, from a
state that satisfies the invariant, when the body ends and each step either decreases the measure or
ends. -/
theorem gv_loop_partial {α β : Type} (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → ∀ r, body x = ok r → match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ x, inv x → ∀ y, loop body x = ok y → post y := by
  suffices ∀ n x, measure x = n → inv x → ∀ y, loop body x = ok y → post y from
    fun x => this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hm hx y hy
  unfold loop at hy
  have hb := gv_bind_elim hy
  obtain ⟨r, hr, hy⟩ := hb
  have h1 := hBody x hx r hr
  cases r with
  | done z =>
    simp only [ok.injEq] at hy
    subst hy
    exact h1
  | cont x' =>
    exact ih (measure x') (by rw [← hm]; exact h1.2) x' rfl h1.1 y hy

theorem gv_massert_elim {b : Prop} [Decidable b] {β : Type} {f : Unit → Result β} {y : β}
    (h : (massert b >>= f) = ok y) : b ∧ f () = ok y := by
  by_cases hb : b
  · have : massert b = ok () := (massert_ok b).mpr hb
    rw [this] at h
    exact ⟨hb, by simpa using h⟩
  · simp [massert, hb] at h

theorem gv_add1 (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ z, x + 1#usize = ok z ∧ z.val = x.val + 1 := by
  have : x + 1#usize ⦃ z => z.val = x.val + 1 ⦄ := by
    step as ⟨z, hz⟩
    simpa using hz
  exact gv_spec_ok this

theorem gv_add2 (x : Usize) (h : x.val + 2 ≤ Usize.max) :
    ∃ z, x + 2#usize = ok z ∧ z.val = x.val + 2 := by
  have : x + 2#usize ⦃ z => z.val = x.val + 2 ⦄ := by
    step as ⟨z, hz⟩
    simpa using hz
  exact gv_spec_ok this

theorem gv_sub1 (x : Usize) (h : 1 ≤ x.val) :
    ∃ z, x - 1#usize = ok z ∧ z.val = x.val - 1 := by
  have : x - 1#usize ⦃ z => z.val = x.val - 1 ⦄ := by
    step as ⟨z, hz⟩
    simpa using hz
  exact gv_spec_ok this

theorem gv_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  have : alloc.vec.Vec.push v x ⦃ w => w.val = v.val ++ [x] ⦄ := by
    step as ⟨w, hw⟩
    simpa using hw
  exact gv_spec_ok this

/-- The cell of a value is an instance, or `instance_of_value` gives none. -/
theorem gv_instance_of_value_cases {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {v : Usize} {w : Value} (hv : ValueRep nodes heap v.val w) :
    (∃ (j : Usize) (I : Instance), w = .inst I ∧
      eval.cells.instance_of_value heap v = ok (some j) ∧
      InstanceRep nodes heap j.val I) ∨
    (eval.cells.instance_of_value heap v = ok none ∧ ∀ I, w ≠ .inst I) := by
  cases hv with
  | bool h => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | num h _ _ => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | amt h _ _ _ => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | radical h => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | pair h => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | text h _ => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | range h _ _ => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | list h _ => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | keyed h _ => right; exact ⟨given_instance_of_value_other heap v _ h (by simp), by simp⟩
  | inst h hj =>
    left
    exact ⟨_, _, rfl, given_instance_of_value heap v _ h, hj⟩

end Lemma.Link
