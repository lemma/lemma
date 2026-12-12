module
public import Proofs.Room.Q26Level

/-! `plan::room` (`query_room`), `cnt_same`, `same_table`, and the loops by fuel of
`member_counts`: a round that gives back the table it was given keeps it, and the loop stops there;
the value is that of the step repeated `fuel` times. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

theorem cnt_same_spec (x y : plan.room.Cnt) : plan.room.cnt_same x y ⦃ r => r = true → x = y ⦄ := by
  unfold plan.room.cnt_same
  obtain ⟨xv, xei, xel, xfa, xee, xfe⟩ := x
  obtain ⟨yv, yei, yel, yfa, yee, yfe⟩ := y
  dsimp only
  split_ifs <;> simp_all

/-- The loop over the entries of the row `d` of `same_table`. -/
theorem same_row_spec (a b : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (d : Usize)
    (hd : d.val < a.val.length) (hdb : d.val < b.val.length) (s0 : Bool)
    (hs0 : s0 = true → a.val[d.val].val.length = b.val[d.val].val.length) :
    plan.room.same_table_loop0_loop0 a b s0 d 0#usize ⦃ r => r = true → a.val[d.val] = b.val[d.val] ⦄ := by
  unfold plan.room.same_table_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val[d.val].val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val[d.val].val.length ∧
      (q.1 = true → a.val[d.val].val.length = b.val[d.val].val.length ∧
        ∀ k (h1 : k < a.val[d.val].val.length) (h2 : k < b.val[d.val].val.length), k < q.2.val →
          a.val[d.val].val[k] = b.val[d.val].val[k]))
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    dsimp only at hi hs ⊢
    unfold plan.room.same_table_loop0_loop0.body
    cases s with
    | false => simp
    | true =>
      obtain ⟨hlen, heq⟩ := hs rfl
      simp only [↓reduceIte]
      rw [slice_at d (List.getElem?_eq_getElem hd)]
      simp only [bind_ok]
      by_cases hlt : i < alloc.vec.Vec.len a.val[d.val]
      · have hlt' : i.val < a.val[d.val].val.length := (vec_len_lt _ i).mp hlt
        have hlt'' : i.val < b.val[d.val].val.length := by omega
        simp only [hlt, ↓reduceIte]
        simp only [alloc.vec.Vec.index_slice_index]
        rw [vec_idx i (List.getElem?_eq_getElem hlt')]
        simp only [bind_ok]
        rw [slice_at d (List.getElem?_eq_getElem hdb)]
        simp only [bind_ok]
        rw [vec_idx i (List.getElem?_eq_getElem hlt'')]
        simp only [bind_ok]
        have hi1 : i.val + 1 ≤ Usize.max := by have := a.val[d.val].property; scalar_tac
        generalize hxa : a.val[d.val].val[i.val] = xa
        generalize hxb : b.val[d.val].val[i.val] = xb
        obtain ⟨la, ca⟩ := xa
        obtain ⟨lb, cb⟩ := xb
        change (do
          let same1 ← (if la = lb then plan.room.cnt_same ca cb else ok false)
          let i4 ← i + 1#usize
          ok (cont (same1, i4) : ControlFlow (Bool × Usize) Bool)) ⦃ _ ⦄
        by_cases hl : la = lb
        · subst hl
          simp only [↓reduceIte]
          step with cnt_same_spec ca cb as ⟨s1, hs1⟩
          step as ⟨i4, hi4⟩
          refine ⟨by omega, fun h => ⟨hlen, fun k h1 h2 hk => ?_⟩, by omega⟩
          by_cases hki : k < i.val
          · exact heq k h1 h2 hki
          · have : k = i.val := by omega
            subst this
            rw [hxa, hxb, hs1 h]
        · simp only [hl, ↓reduceIte, bind_ok]
          step as ⟨i4, hi4⟩
          refine ⟨by omega, (fun h => by cases h), by omega⟩
      · have hge : i.val = a.val[d.val].val.length := by
          have : ¬ i.val < a.val[d.val].val.length := fun h => hlt ((vec_len_lt _ i).mpr h)
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        intro _
        apply alloc.vec.Vec.ext
        apply List.ext_getElem hlen
        intro k h1 h2
        exact heq k h1 h2 (by omega)
  · exact ⟨by simp, fun h => ⟨hs0 h, fun k _ _ hk => by simp at hk⟩⟩

/-- `same_table`: `true` only for equal tables. -/
theorem same_table_spec (a b : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) :
    plan.room.same_table a b ⦃ r => r = true → a = b ⦄ := by
  unfold plan.room.same_table plan.room.same_table_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧
      (q.1 = true → a.val.length = b.val.length ∧
        ∀ k (h1 : k < a.val.length) (h2 : k < b.val.length), k < q.2.val → a.val[k] = b.val[k]))
  · rintro ⟨s, d⟩ ⟨hd, hs⟩
    dsimp only at hd hs ⊢
    unfold plan.room.same_table_loop0.body
    cases s with
    | false => simp
    | true =>
      obtain ⟨hlen, heq⟩ := hs rfl
      simp only [↓reduceIte]
      by_cases hlt : d < Slice.len a
      · have hlt' : d.val < a.val.length := by scalar_tac
        have hlt'' : d.val < b.val.length := by omega
        simp only [hlt, ↓reduceIte]
        rw [slice_at d (List.getElem?_eq_getElem hlt')]
        simp only [bind_ok]
        rw [slice_at d (List.getElem?_eq_getElem hlt'')]
        simp only [bind_ok]
        apply spec_bind (same_row_spec a b d hlt' hlt'' _ (fun h => by
          simp only [decide_eq_true_eq] at h
          have := congrArg (fun x : Usize => x.val) h
          simpa using this))
        intro s1 hs1
        have hd1 : d.val + 1 ≤ Usize.max := by have := a.property; scalar_tac
        step as ⟨d1, hd1'⟩
        refine ⟨by omega, fun h => ⟨hlen, fun k h1 h2 hk => ?_⟩, by omega⟩
        by_cases hkd : k < d.val
        · exact heq k h1 h2 hkd
        · have : k = d.val := by omega
          subst this
          exact hs1 h
      · have hge : d.val = a.val.length := by
          have : ¬ d.val < a.val.length := fun h => hlt (by scalar_tac)
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        intro _
        apply Slice.ext
        apply List.ext_getElem hlen
        intro k h1 h2
        exact heq k h1 h2 (by omega)
  · refine ⟨by simp, fun h => ⟨?_, fun k _ _ hk => by simp at hk⟩⟩
    simp only [decide_eq_true_eq] at h
    have := congrArg (fun x : Usize => x.val) h
    simpa using this

/-- A loop by fuel that stops where a round gives back its value (`member_counts`): it has the
value of the step repeated `fuel` times. -/
theorem fix2_loop_spec {α : Type} (body : α × U128 × Bool → Result (ControlFlow (α × U128 × Bool) α))
    (fuel : Nat) (hfuel : fuel < U128.max) (step : α → Result α) (same : α → α → Result Bool)
    (hsame : ∀ a b, same a b ⦃ r => r = true → a = b ⦄)
    (hdone : ∀ v k, body (v, k, true) = ok (done v))
    (hend : ∀ v (k : U128), fuel ≤ k.val → body (v, k, false) = ok (done v))
    (hshape : ∀ v (k : U128), k.val < fuel → body (v, k, false) = (do
      let nx ← step v
      let b ← same nx v
      if b then ok (cont (v, k, true))
      else do
        let k1 ← k + 1#u128
        ok (cont (nx, k1, false))))
    (R : Nat → α → Prop) (hR : ∀ j v, R j v → step v ⦃ nx => R (j + 1) nx ⦄)
    (v0 : α) (h0 : R 0 v0) :
    loop body (v0, 0#u128, false) ⦃ r => R fuel r ⦄ := by
  have hfix : ∀ v k, R k v → step v = ok v → ∀ j, k ≤ j → R j v := by
    intro v k hRk hok j hj
    induction j with
    | zero => have : k = 0 := by omega
              exact this ▸ hRk
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hj with h | h
      · exact h ▸ hRk
      · have := hR j v (ih (by omega))
        rw [hok] at this
        simpa using this
  apply loop.spec_decr_nat
    (measure := fun (q : α × U128 × Bool) => fuel - q.2.1.val + (if q.2.2 then 0 else 1))
    (inv := fun q => q.2.1.val ≤ fuel ∧ R q.2.1.val q.1 ∧ (q.2.2 = true → step q.1 = ok q.1))
  · rintro ⟨v, k, s⟩ ⟨hk, hRk, hs⟩
    dsimp only at hk hRk hs ⊢
    cases s with
    | true =>
      rw [hdone]
      simp only [spec_ok]
      exact hfix v k.val hRk (hs rfl) fuel hk
    | false =>
      by_cases hkf : k.val < fuel
      · rw [hshape v k hkf]
        obtain ⟨nx, hnx, hRn⟩ := Lemma.Proofs.spec_imp_exists (hR k.val v hRk)
        rw [hnx]
        simp only [bind_ok]
        step with hsame nx v as ⟨b, hb⟩
        cases b with
        | true =>
          simp only [↓reduceIte, spec_ok]
          have := hb rfl
          subst this
          exact ⟨hk, hRk, fun _ => hnx, by simp⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, by rw [hk1]; exact hRn, (fun h => by cases h), by simp; omega⟩
      · rw [hend v k (by omega)]
        simp only [spec_ok]
        have : k.val = fuel := by omega
        exact this ▸ hRk
  · exact ⟨by simp, by simpa using h0, fun h => by cases h⟩

end Lemma.Link.RoomQ
