import LemmaVerified.Basic

/-! Loops that check or find something at every index, in the shape all of `core` uses:

`while i < n && all { all = check(i); i += 1; }` and
`while i < n && found.is_none() { found = look(i); i += 1; }`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- A loop that checks every index. -/
theorem all_loop_spec (n : Usize) (f : Usize → Result Bool) {P : Nat → Prop}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ b => b = true ↔ P i.val ⦄)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < n then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ ∀ i, i < n.val → P i ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.1 = true ↔ ∀ i, i < q.2.val → P i))
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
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
theorem any_loop_spec (n : Usize) (f : Usize → Result Bool) {P : Nat → Prop}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ b => b = true ↔ P i.val ⦄)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ any i, body any i =
      if i < n then
        if any = true then ok (done any)
        else do
          let any1 ← f i
          let i1 ← i + 1#usize
          ok (cont (any1, i1))
      else ok (done any)) :
    loop (fun x => match x with | (any, i) => body any i) (false, 0#usize)
      ⦃ r => r = true ↔ ∃ i, i < n.val ∧ P i ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.1 = true ↔ ∃ i, i < q.2.val ∧ P i))
  · rintro ⟨any, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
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
theorem find_loop_spec {α : Type} (n : Usize) (f : Usize → Result (Option α)) {g : Nat → Option α}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ r => r = g i.val ⦄)
    (body : Option α → Usize → Result (ControlFlow (Option α × Usize) (Option α)))
    (hbody : ∀ found i, body found i =
      if i < n then
        if found.isNone = true then do
          let found1 ← f i
          let i1 ← i + 1#usize
          ok (cont (found1, i1))
        else ok (done found)
      else ok (done found)) :
    loop (fun x => match x with | (found, i) => body found i) (none, 0#usize)
      ⦃ r => r = (List.range n.val).findSome? g ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Option α × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1 = (List.range q.2.val).findSome? g)
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
    split_ifs with hc ha
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨b, hb⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.range_succ, List.findSome?_append, ← h, hb]
      simp only [Option.isNone_iff_eq_none] at ha
      rw [ha]
      simp
    · simp only [spec_ok]
      simp only [Option.isNone_iff_eq_none] at ha
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ha
      have hsplit : n.val = i.val + (n.val - i.val) := by omega
      rw [hsplit, List.range_add, List.findSome?_append, ← h, hx]
      rfl
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp⟩

end Lemma.Proofs
