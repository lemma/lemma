module
public import Proofs.Room.Q8Leaves

/-! `plan::room` (`query_room`), `sup_into`: the entry of a label in a row of a table becomes the
greatest of it and a count, part by part; a label without an entry gets one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- Changing an element that the predicate rejects to one it rejects: the same first match. -/
theorem find?_set_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (x : α), (hk : k < l.length) → p l[k] = false → p x = false →
      (l.set k x).find? p = l.find? p
  | [], _, _, hk, _, _ => by simp at hk
  | y :: l, 0, x, _, hy, hx => by simp at hy; simp [hx, hy]
  | y :: l, k + 1, x, hk, hy, hx => by
    simp only [List.set_cons_succ, List.find?_cons]
    simp only [List.getElem_cons_succ] at hy
    rw [find?_set_false p l k x (by simp at hk; omega) hy hx]

/-- Changing the first match to another match: the new element. -/
theorem find?_set_first {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (x : α), (hk : k < l.length) →
      (∀ j (hj : j < k), p (l[j]'(by omega)) = false) → p x = true → (l.set k x).find? p = some x
  | [], _, _, hk, _, _ => by simp at hk
  | y :: l, 0, x, _, _, hx => by simp [hx]
  | y :: l, k + 1, x, hk, hb, hx => by
    simp only [List.set_cons_succ, List.find?_cons]
    have hy : p y = false := hb 0 (by omega)
    simp only [hy]
    exact find?_set_first p l k x (by simp at hk; omega)
      (fun j hj => by have := hb (j + 1) (by omega); simpa using this) hx

/-- The first match is at `k`. -/
theorem find?_first {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat), (hk : k < l.length) →
      (∀ j (hj : j < k), p (l[j]'(by omega)) = false) → p l[k] = true → l.find? p = some l[k]
  | [], _, hk, _, _ => by simp at hk
  | y :: l, 0, _, _, hx => by simp at hx; simp [hx]
  | y :: l, k + 1, hk, hb, hx => by
    simp only [List.find?_cons]
    have hy : p y = false := hb 0 (by omega)
    simp only [hy, List.getElem_cons_succ]
    exact find?_first p l k (by simp at hk; omega)
      (fun j hj => by have := hb (j + 1) (by omega); simpa using this) (by simpa using hx)

/-- No match: none. -/
theorem find?_none_of {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ j (hj : j < l.length), p l[j] = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simp [h j hj]

/-- The loop of `sup_into`: the first entry of the label, `n` when there is none. -/
theorem sup_into_loop_spec (t : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (d l n : Usize)
    (hd : d.val < t.val.length) (hn : n.val = (t.val[d.val]).val.length) :
    plan.room.sup_into_loop t d l n n 0#usize ⦃ r =>
      (r.val < n.val → ∃ h : r.val < (t.val[d.val]).val.length,
        ((t.val[d.val]).val[r.val]).1 = l ∧
          ∀ j (hj : j < r.val), ((t.val[d.val]).val[j]'(by omega)).1 ≠ l) ∧
      (¬ r.val < n.val → r = n ∧ ∀ j (hj : j < (t.val[d.val]).val.length),
        ((t.val[d.val]).val[j]).1 ≠ l) ⦄ := by
  unfold plan.room.sup_into_loop plan.room.sup_into_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => n.val + 1 - q.2.val - (if q.1 = n then 0 else 1))
    (inv := fun q => q.2.val ≤ n.val ∧
      (q.1 = n → ∀ j (hj : j < min q.2.val (t.val[d.val]).val.length),
        ((t.val[d.val]).val[j]'(by omega)).1 ≠ l) ∧
      (q.1 ≠ n → ∃ h : q.1.val < (t.val[d.val]).val.length,
        ((t.val[d.val]).val[q.1.val]).1 = l ∧
          ∀ j (hj : j < q.1.val), ((t.val[d.val]).val[j]'(by omega)).1 ≠ l))
  · rintro ⟨at0, i⟩ ⟨hi, hnf, hf⟩
    dsimp only at hi hnf hf ⊢
    by_cases hat : at0 = n
    · subst hat
      simp only [↓reduceIte]
      have hnone := hnf rfl
      by_cases hin : i < at0
      · have hin' : i.val < at0.val := by scalar_tac
        simp only [hin, ↓reduceIte]
        rw [slice_at d (List.getElem?_eq_getElem hd)]
        simp only [bind_ok]
        have hiv : i.val < (t.val[d.val]).val.length := by omega
        have hx : (t.val[d.val]).val[i.val]? = some (t.val[d.val]).val[i.val] :=
          List.getElem?_eq_getElem hiv
        step as ⟨k, c, hkc⟩
        have hx' : (t.val[d.val]).val[i.val] = (k, c) := hkc.symm
        by_cases hl : k = l
        · simp only [hl, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          have hne : i ≠ at0 := by intro h; subst h; omega
          refine ⟨by omega, fun h => absurd h hne, fun _ => ⟨hiv, by rw [hx', hl], ?_⟩, ?_⟩
          · intro j hj; exact hnone j (by omega)
          · simp only [hne, ↓reduceIte]; omega
        · simp only [hl, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, fun _ j hj => ?_, by simp, ?_⟩
          · by_cases hji : j < i.val
            · exact hnone j (by omega)
            · have : j = i.val := by omega
              subst this
              rw [hx']; exact hl
          · simp only [↓reduceIte]; omega
      · have hin' : ¬ i.val < at0.val := by scalar_tac
        simp only [hin, ↓reduceIte, spec_ok]
        refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨trivial, fun j hj => hnone j (by omega)⟩⟩
    · simp only [hat, ↓reduceIte, spec_ok]
      obtain ⟨h1, h2, h3⟩ := hf hat
      have hlt : at0.val < n.val := by omega
      exact ⟨fun _ => ⟨h1, h2, h3⟩, fun h => absurd hlt h⟩
  · refine ⟨by simp, fun _ j hj => by simp at hj, fun h => absurd rfl h⟩

/-- Setting an element with the same first component: the same first components. -/
theorem map_set_fst {α β : Type} (l : List (α × β)) (k : Nat) (x : α × β)
    (h : ∀ hk : k < l.length, x.1 = l[k].1) : (l.set k x).map (·.1) = l.map (·.1) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split
  · rename_i hj; subst hj; exact h (by simpa using h1)
  · rfl

/-- A count with no part: the greatest of it and another is the other. -/
theorem sup_of_zero_rep (F C : Cnt) (h : CntRep zeroC F) : Cnt.sup F C = C := by
  have h0 : ∀ x : Nat, 0 = cl x → x = 0 := by
    intro x hx; unfold cl planCap at hx; omega
  have hv := h0 _ (by simpa [zeroC] using h.v)
  have hei := h0 _ (by simpa [zeroC] using h.ei)
  have hel := h0 _ (by simpa [zeroC] using h.el)
  have hfa := h0 _ (by simpa [zeroC] using h.fa)
  have hee := h0 _ (by simpa [zeroC] using h.ee)
  have hfe := h0 _ (by simpa [zeroC] using h.fe)
  obtain ⟨v, ei, el, fa, ee, fe⟩ := F
  simp only at hv hei hel hfa hee hfe
  subst hv hei hel hfa hee hfe
  simp [Cnt.sup]

/-- `sup_into`: the count of the label `l` of `d` becomes the greatest of it and `C`; the other
rows stay, the row of `d` grows by at most one entry. -/
theorem sup_into_spec (t : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (d l : Usize)
    (c : plan.room.Cnt) (f : Nat → Nat → Cnt) (C : Cnt) (ht : TabRep t.val f) (hc : CntRep c C)
    (hd : d.val < t.val.length) (hn : (trow t.val d.val).length < Usize.max) :
    plan.room.sup_into t d l c ⦃ r =>
      TabRep r.val (fun dd ll => if dd = d.val ∧ ll = l.val then Cnt.sup (f d.val l.val) C
        else f dd ll) ∧
      r.val.length = t.val.length ∧ (∀ dd, dd ≠ d.val → trow r.val dd = trow t.val dd) ∧
      (trow r.val d.val).length ≤ (trow t.val d.val).length + 1 ∧
      (∀ x ∈ (trow r.val d.val).map (·.1), x = l ∨ x ∈ (trow t.val d.val).map (·.1)) ∧
      (((trow t.val d.val).map (·.1)).Nodup → ((trow r.val d.val).map (·.1)).Nodup) ⦄ := by
  unfold plan.room.sup_into
  have hrow : trow t.val d.val = (t.val[d.val]).val := by
    simp [trow, List.getElem?_eq_getElem hd]
  rw [slice_at d (List.getElem?_eq_getElem hd)]
  step with sup_into_loop_spec t d l (alloc.vec.Vec.len (t.val[d.val])) hd
    (alloc.vec.Vec.len_val _) as ⟨k, hk1, hk2⟩
  let p : Usize × plan.room.Cnt → Bool := fun q => decide (q.1.val = l.val)
  have hpe : ∀ q : Usize × plan.room.Cnt, p q = decide (q.1 = l) := by
    intro q; simp only [p]
    by_cases h : q.1 = l
    · simp [h]
    · have : q.1.val ≠ l.val := fun h' => h (by scalar_tac)
      simp [h, this]
  have hset : ∀ (row : alloc.vec.Vec (Usize × plan.room.Cnt)) (dd : Nat),
      trow (t.val.set d.val row) dd = if dd = d.val then row.val else trow t.val dd := by
    intro row dd
    unfold trow
    by_cases h : dd = d.val
    · subst h; simp [List.getElem?_set_self hd]
    · simp [h, List.getElem?_set_ne (Ne.symm h)]
  have hother : ∀ (row : alloc.vec.Vec (Usize × plan.room.Cnt)) dd ll, dd ≠ d.val →
      tget (t.val.set d.val row) dd ll = tget t.val dd ll := by
    intro row dd ll h
    unfold tget; rw [hset row dd]; simp [h]
  by_cases hkn : k < alloc.vec.Vec.len (t.val[d.val])
  · have hkn' : k.val < (alloc.vec.Vec.len (t.val[d.val])).val := by scalar_tac
    obtain ⟨hkl, hkt, hkb⟩ := hk1 hkn'
    simp only [hkn, ↓reduceIte]
    have hx : (t.val[d.val]).val[k.val]? = some (t.val[d.val]).val[k.val] :=
      List.getElem?_eq_getElem hkl
    rw [vec_idx k hx]
    simp only [bind_ok]
    have hold : tget t.val d.val l.val = ((t.val[d.val]).val[k.val]).2 := by
      unfold tget rfind
      rw [hrow, find?_first p _ k.val hkl (fun j hj => by rw [hpe]; simpa using hkb j hj)
        (by rw [hpe]; simpa using hkt)]
      rfl
    have hF : CntRep ((t.val[d.val]).val[k.val]).2 (f d.val l.val) := hold ▸ ht d.val l.val
    have hkb' : ∀ j (hj : j < k.val),
        decide (((t.val[d.val]).val[j]'(by omega)).1.val = l.val) = false := by
      intro j hj
      simp only [decide_eq_false_iff_not]
      intro h
      exact hkb j hj (UScalar.eq_of_val_eq h)
    have hdl : ∀ ll, ll ≠ l.val → decide (((t.val[d.val]).val[k.val]).1.val = ll) = false := by
      intro ll hll
      simp only [decide_eq_false_iff_not]
      rw [hkt]
      exact fun h => hll h.symm
    generalize hE : (t.val[d.val]).val[k.val] = E at hF hkt hx hdl ⊢
    obtain ⟨lk, ck⟩ := E
    simp only at hF hkt hdl
    step with cnt_sup_spec ck c _ C hF hc as ⟨c2, hc2⟩
    step with Slice.index_mut_usize_spec t d hd as ⟨v2, back, hv2, hback⟩
    subst hv2 hback
    step with alloc.vec.Vec.index_mut_usize_spec (t.val[d.val]) k hkl as ⟨i0, c0, back1, hq, hback1⟩
    subst hback1
    rw [hE] at hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨h1, -⟩ := hq
    rw [h1]
    simp only [Slice.set_val_eq]
    have hrowd : trow (t.val.set d.val ((t.val[d.val]).set k (lk, c2))) d.val =
        ((t.val[d.val]).val).set k.val (lk, c2) := by
      rw [hset]; simp [alloc.vec.Vec.set_val_eq]
    refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro dd ll
      by_cases hdd : dd = d.val
      · subst hdd
        unfold tget rfind
        rw [hrowd]
        by_cases hll : ll = l.val
        · subst hll
          simp only [and_self, ↓reduceIte]
          rw [find?_set_first _ _ k.val _ hkl hkb' (by simp [hkt])]
          exact hc2
        · simp only [hll, and_false, ↓reduceIte]
          rw [find?_set_false _ _ k.val _ hkl (by rw [hE]; exact hdl ll hll)
            (by simp only [decide_eq_false_iff_not]; rw [hkt]; exact fun h => hll h.symm)]
          have := ht d.val ll
          unfold tget rfind at this
          rw [hrow] at this
          exact this
      · simp only [hdd, false_and, ↓reduceIte]
        rw [hother _ _ _ hdd]
        exact ht dd ll
    · intro dd hdd
      rw [hset]; simp [hdd]
    · rw [hrowd, hrow]; simp
    · have hm : ((t.val[d.val]).val.set k.val (lk, c2)).map (·.1) = (t.val[d.val]).val.map (·.1) :=
   map_set_fst _ _ _ (fun _ => by rw [hE])
      rw [hrowd, hm, hrow]
      exact fun x hx => Or.inr hx
    · rw [hrowd, hrow]
      have hm : ((t.val[d.val]).val.set k.val (lk, c2)).map (·.1) = (t.val[d.val]).val.map (·.1) :=
        map_set_fst _ _ _ (fun _ => by rw [hE])
      rw [hm]; exact id
  · have hkn' : ¬ k.val < (alloc.vec.Vec.len (t.val[d.val])).val := by scalar_tac
    obtain ⟨hkeq, hnone⟩ := hk2 hkn'
    simp only [hkn, ↓reduceIte]
    simp only [Slice.index_mut_usize]
    rw [slice_at d (List.getElem?_eq_getElem hd)]
    have hpl : (t.val[d.val]).val.length < Usize.max := by rw [← hrow]; exact hn
    step as ⟨v2, hv2⟩
    simp only [Slice.set_val_eq]
    have hnone' : ∀ ll, ll = l.val → List.find? (fun q : Usize × plan.room.Cnt =>
        decide (q.1.val = ll)) (t.val[d.val]).val = none := by
      intro ll hll
      apply find?_none_of
      intro j hj
      simp only [decide_eq_false_iff_not]
      intro h
      exact hnone j hj (UScalar.eq_of_val_eq (by rw [h, hll]))
    have h0 : CntRep zeroC (f d.val l.val) := by
      have := ht d.val l.val
      unfold tget rfind at this
      rw [hrow, hnone' l.val rfl] at this
      simpa using this
    have hrowd : trow (t.val.set d.val v2) d.val = (t.val[d.val]).val ++ [(l, c)] := by
      rw [hset]; simp [hv2]
    refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro dd ll
      by_cases hdd : dd = d.val
      · subst hdd
        unfold tget rfind
        rw [hrowd, List.find?_append]
        by_cases hll : ll = l.val
        · subst hll
          simp only [and_self, ↓reduceIte]
          rw [hnone' _ rfl, sup_of_zero_rep _ _ h0]
          simpa using hc
        · simp only [hll, and_false, ↓reduceIte]
          have hlc : List.find? (fun q : Usize × plan.room.Cnt => decide (q.1.val = ll)) [(l, c)] =
              none := by
            simp only [List.find?_cons, List.find?_nil]
            have : ¬ l.val = ll := fun h => hll h.symm
            simp [this]
          rw [hlc, Option.or_none]
          have := ht d.val ll
          unfold tget rfind at this
          rw [hrow] at this
          exact this
      · simp only [hdd, false_and, ↓reduceIte]
        rw [hother _ _ _ hdd]
        exact ht dd ll
    · intro dd hdd
      rw [hset]; simp [hdd]
    · rw [hrowd, hrow]; simp
    · rw [hrowd, hrow]
      intro x hx
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
        at hx
      tauto
    · rw [hrowd, hrow]
      intro hnd
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
      simp only [List.getElem_map, List.length_map] at hja hj
      intro hab
      exact hnone j hj (hja.trans hab)

end Lemma.Link.RoomQ
