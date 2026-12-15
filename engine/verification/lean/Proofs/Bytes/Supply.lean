module
public import Proofs.Bytes.Grow

/-! `Request::supply` (`engine/src/core/eval/request.rs`), the loop that grows `first` (request.rs:78): it
has no caller outside the tests of the Rust, so no premise bounds its `key`. Every state of the
loop has `first` of at most `max len0 (key + 1)` items, `len0` the items before; so it fits in
bytes when that does. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Bytes

open Lemma.Link

/-- **The loop of `Request::supply`**: in every state (the invariant) and at its end, `first` has
at most `max len0 (key + 1)` items and at least `key + 1`, and the values and entries are kept. -/
theorem supply_loop_spec (self : eval.request.Request) (key : Usize)
    (hkey : key.val < Usize.max) :
    eval.request.Request.supply_loop self key ⦃ r =>
      r.1 = self.values ∧ r.2.1 = self.entries ∧ key.val < r.2.2.val.length ∧
        r.2.2.val.length ≤ max self.first.val.length (key.val + 1) ⦄ := by
  unfold eval.request.Request.supply_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.request.Request) => key.val + 1 - s.first.val.length)
    (inv := fun s => s.values = self.values ∧ s.entries = self.entries ∧
      s.first.val.length ≤ max self.first.val.length (key.val + 1))
  · rintro s ⟨hv, he, hl⟩
    unfold eval.request.Request.supply_loop.body
    by_cases hlt : alloc.vec.Vec.len s.first ≤ key
    · simp only [hlt, ↓reduceIte]
      have hlt' : s.first.val.length ≤ key.val := by simpa using hlt
      step with alloc.vec.Vec.push_spec s.first 0#usize (by scalar_tac) as ⟨v, hv'⟩
      refine ⟨hv, he, ?_, ?_⟩ <;> simp only [hv', List.length_append, List.length_singleton]
        <;> omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : key.val < s.first.val.length := by simp at hlt; scalar_tac
      exact ⟨hv, he, this, hl⟩
  · exact ⟨rfl, rfl, le_max_left _ _⟩

/-- The `first` of every state of the loop fits in bytes when `len0` and `key` are at most
`2 ^ 58`. -/
theorem supply_first_fits {n len0 key : Nat} (hn : n ≤ max len0 (key + 1))
    (hl : len0 ≤ 2 ^ 58) (hk : key < 2 ^ 58) : VecFits n slotBytes := by
  unfold VecFits slotBytes isizeMax
  have : n ≤ 2 ^ 58 := by
    rcases le_total len0 (key + 1) with h | h
    · rw [max_eq_right h] at hn; omega
    · rw [max_eq_left h] at hn; omega
  omega

end Lemma.Bytes
