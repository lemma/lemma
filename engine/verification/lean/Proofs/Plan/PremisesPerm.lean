module
public import Proofs.Plan.PremisesOpen

/-! The pure lists that the function `permutation` of the premises computes with. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The items of `b` whose flag is set, and those whose flag is not. -/
def PremSplit {α : Type} : List Bool → List α → List α × List α
  | u :: us, y :: ys =>
    if u then (y :: (PremSplit us ys).1, (PremSplit us ys).2)
    else ((PremSplit us ys).1, y :: (PremSplit us ys).2)
  | _, _ => ([], [])

theorem PremSplit_perm {α : Type} : ∀ (u : List Bool) (b : List α), u.length = b.length →
    b.Perm ((PremSplit u b).1 ++ (PremSplit u b).2)
  | [], [], _ => by simp [PremSplit]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: us, y :: ys, h => by
    have ih := PremSplit_perm us ys (by simpa using h)
    cases c
    · simp only [PremSplit, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons y).trans List.perm_middle.symm
    · simp only [PremSplit, ↓reduceIte, List.cons_append]
      exact ih.cons y

theorem PremSplit_replicate {α : Type} (b : List α) :
    PremSplit (List.replicate b.length false) b = ([], b) := by
  induction b with
  | nil => simp [PremSplit]
  | cons y ys ih => simp [List.replicate_succ, PremSplit, ih]

/-- Setting the flag of an item that is not set moves it from the one list to the other. -/
theorem PremSplit_set {α : Type} : ∀ (u : List Bool) (b : List α) (k : Nat) (y : α),
    u.length = b.length → u[k]? = some false → b[k]? = some y →
    (PremSplit (u.set k true) b).1.Perm (y :: (PremSplit u b).1) ∧
    (y :: (PremSplit (u.set k true) b).2).Perm (PremSplit u b).2
  | [], _, _, _, _, hu, _ => by simp at hu
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | c :: us, z :: zs, 0, y, h, hu, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hu hb
    subst hu hb
    simp [PremSplit]
  | c :: us, z :: zs, k + 1, y, h, hu, hb => by
    have ih := PremSplit_set us zs k y (by simpa using h) (by simpa using hu) (by simpa using hb)
    cases c
    · simp only [List.set_cons_succ, PremSplit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      exact (List.Perm.swap z y _).trans (ih.2.cons z)
    · simp only [List.set_cons_succ, PremSplit, ↓reduceIte]
      exact ⟨(ih.1.cons z).trans (List.Perm.swap y z _), ih.2⟩


theorem PremPermFind_spec (a b : Slice (Usize × I64)) (i : Usize) (x : Usize × I64)
    (hx : a.val[i.val]? = some x) (used : alloc.vec.Vec Bool)
    (hl : used.val.length = b.val.length) :
    plan.premises.permutation_loop1_loop0 a b used i false 0#usize ⦃ r =>
      r.1.val.length = b.val.length ∧
      (r.2 = true → ∃ k : Nat, used.val[k]? = some false ∧ b.val[k]? = some x ∧
        r.1.val = used.val.set k true) ∧
      (r.2 = false → r.1 = used ∧ ∀ k : Nat, used.val[k]? = some false → b.val[k]? ≠ some x) ⦄ := by
  unfold plan.premises.permutation_loop1_loop0 plan.premises.permutation_loop1_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Bool × Usize) => b.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ b.val.length ∧ q.1.val.length = b.val.length ∧
      (q.2.1 = true → ∃ k : Nat, k < q.2.2.val ∧ used.val[k]? = some false ∧
        b.val[k]? = some x ∧ q.1.val = used.val.set k true) ∧
      (q.2.1 = false → q.1 = used ∧ ∀ k : Nat, k < q.2.2.val → used.val[k]? = some false →
        b.val[k]? ≠ some x))
  · rintro ⟨u, found, k⟩ ⟨hk, hul, hf1, hf0⟩
    simp only at hk hul hf1 hf0 ⊢
    by_cases hf : found = true
    · simp only [hf, ↓reduceIte, spec_ok]
      obtain ⟨j, _, h2, h3, h4⟩ := hf1 hf
      exact ⟨hul, fun _ => ⟨j, h2, h3, h4⟩, fun h => absurd h (by simp)⟩
    · have hff : found = false := Bool.eq_false_iff.mpr hf
      subst hff
      obtain ⟨hu0, hno⟩ := hf0 rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < Slice.len b
      · have hs : k.val < b.val.length := hlt
        simp only [hlt, ↓reduceIte]
        have hks : k.val < u.val.length := by omega
        subst hu0
        step as ⟨b1, hb1⟩
        have hbk : b.val[k.val]? = some b.val[k.val] := List.getElem?_eq_getElem hs
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte]
          step as ⟨k', hk'⟩
          refine ⟨by scalar_tac, hul, fun h => by simp at h, fun _ => ?_, by scalar_tac⟩
          intro j hj hjf
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hk' ▸ hj) with hlt' | heq
          · exact hno j hlt' hjf
          · subst heq
            rw [List.getElem?_eq_getElem hks, ← hb1] at hjf
            simp [hb1t] at hjf
        · have hb1f : b1 = false := Bool.eq_false_iff.mpr hb1t
          simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
          have his : i.val < a.val.length := (PremIndex_of_getElem? hx).1
          have his' : i.val < a.length := his
          have hs' : k.val < b.length := hs
          step with Slice.index_usize_spec b k hs' as ⟨p, hp⟩
          obtain ⟨i2, i3⟩ := p
          step with Slice.index_usize_spec a i his' as ⟨q, hq⟩
          obtain ⟨i4, i5⟩ := q
          have hxq : x = (i4, i5) := by
            have := (Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem his)))
            rw [this, hq]
          have hks' : k.val < u.length := hks
          have hk1 : k.val + 1 ≤ Usize.max := by have := b.property; omega
          have hbl : b.length = b.val.length := rfl
          have hbk' : b.val[k.val]? = some (i2, i3) := by rw [hp, List.getElem?_eq_getElem hs]
          have huf : u.val[k.val]? = some false := by
            rw [List.getElem?_eq_getElem hks, ← hb1, hb1f]
          have hnomatch : ¬ (i2 = i4 ∧ i3 = i5) → ∀ j : Nat, j < k.val + 1 → u.val[j]? = some false →
              b.val[j]? ≠ some x := by
            intro hne j hj hjf
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
            · exact hno j hlt' hjf
            · subst heq
              intro hh
              rw [hbk'] at hh
              have := Option.some.inj hh
              rw [hxq] at this
              simp only [Prod.mk.injEq] at this
              exact hne this
          by_cases e1 : i2 = i4
          · by_cases e2 : i3 = i5
            · simp [e1, e2]
              obtain ⟨xy, hxy1, hxy2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec u k hks')
              obtain ⟨x0, back⟩ := xy
              rw [hxy1]
              simp only [Std.bind_ok]
              refine spec_bind (Pₘ := fun r => r = (back true, true)) ((spec_ok _).mpr rfl) ?_
              rintro ⟨used1, found1⟩ hr
              simp only [Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              step as ⟨k', hk'⟩
              have hset : (back true).val = u.val.set k.val true := by
                rw [hxy2.2]; simp [alloc.vec.Vec.set_val_eq]
              refine ⟨by omega, ?_, fun _ => ⟨k.val, by omega, huf, ?_, hset⟩,
                fun h => absurd h (by decide), by omega⟩
              · rw [hset]; simp [hul]
              · rw [hbk', hxq, e1, e2]
            · simp [e1, e2]
              step as ⟨k', hk'⟩
              refine ⟨by omega, hul, fun h => absurd h Bool.false_ne_true, fun _ j hj hjf => ?_, by omega⟩
              exact hnomatch (fun h => e2 h.2) j (by omega) hjf
          · simp [e1]
            step as ⟨k', hk'⟩
            refine ⟨by omega, hul, fun h => absurd h Bool.false_ne_true, fun _ j hj hjf => ?_, by omega⟩
            exact hnomatch (fun h => e1 h.1) j (by omega) hjf
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : k.val = b.val.length := by
          have : ¬ k.val < b.val.length := hlt
          omega
        refine ⟨hul, fun h => absurd h Bool.false_ne_true, fun _ => ⟨hu0, fun j hjf => ?_⟩⟩
        exact hno j (by have := (PremIndex_of_getElem? hjf).1; omega) (hu0 ▸ hjf)
  · exact ⟨by simp, hl, fun h => absurd h Bool.false_ne_true, fun _ => ⟨rfl, fun j hj => by simp at hj⟩⟩


theorem PremSplit_mem2 {α : Type} : ∀ (u : List Bool) (b : List α) (y : α),
    u.length = b.length → y ∈ (PremSplit u b).2 → ∃ k : Nat, u[k]? = some false ∧ b[k]? = some y
  | [], [], y, _, h => by simp [PremSplit] at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | c :: us, z :: zs, y, h, hy => by
    have ih := PremSplit_mem2 us zs y (by simpa using h)
    cases c
    · simp only [PremSplit, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨k, hk1, hk2⟩ := ih hy
        exact ⟨k + 1, by simpa using hk1, by simpa using hk2⟩
    · simp only [PremSplit, ↓reduceIte] at hy
      obtain ⟨k, hk1, hk2⟩ := ih hy
      exact ⟨k + 1, by simpa using hk1, by simpa using hk2⟩

theorem PremPermNew_spec (b : Slice (Usize × I64)) :
    plan.premises.permutation_loop0 b (alloc.vec.Vec.new Bool) 0#usize ⦃ r =>
      r.val = List.replicate b.val.length false ⦄ := by
  unfold plan.premises.permutation_loop0 plan.premises.permutation_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Usize) => b.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ b.val.length ∧ q.1.val = List.replicate q.2.val false)
  · rintro ⟨u, j⟩ ⟨hj, h⟩
    simp only at hj h ⊢
    by_cases hlt : j < Slice.len b
    · have hs : j.val < b.val.length := hlt
      simp only [hlt, ↓reduceIte]
      have hlen : u.val.length < Usize.max := by
        rw [h]; simp; have := b.property; omega
      step as ⟨u1, hu1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hu1, h, hj1, List.replicate_succ']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = b.val.length := by
        have : ¬ j.val < b.val.length := hlt
        omega
      rw [h, this]
  · simp


theorem PremPermutation_spec (a b : Slice (Usize × I64)) :
    plan.premises.permutation a b ⦃ r => r = true ↔ a.val.Perm b.val ⦄ := by
  unfold plan.premises.permutation
  have hn : ∀ n : Usize, n.val = a.val.length → n = Slice.len a := by
    intro n hn; exact UScalar.eq_of_val_eq (by simpa [Slice.len] using hn)
  step with PremPermNew_spec b as ⟨used0, hused0⟩
  unfold plan.premises.permutation_loop1 plan.premises.permutation_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × alloc.vec.Vec Bool × Usize) => a.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ a.val.length ∧ q.2.1.val.length = b.val.length ∧
      (q.1 = false → ¬ a.val.Perm b.val) ∧
      (q.1 = true → a.val.length = b.val.length ∧
        (PremSplit q.2.1.val b.val).1.Perm (a.val.take q.2.2.val)))
  · rintro ⟨ok1, used, i⟩ ⟨hi, hul, hf, ht⟩
    simp only at hi hul hf ht ⊢
    by_cases hok : ok1 = true
    · simp only [hok, ↓reduceIte]
      obtain ⟨hlen, hperm⟩ := ht hok
      by_cases hlt : i < Slice.len a
      · have hs : i.val < a.val.length := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x, a.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hs⟩
        step with PremPermFind_spec a b i x hx used hul as ⟨used1, found, hul1, hfound1, hfound0⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, hul1, ?_, ?_, by omega⟩
        · intro hff
          obtain ⟨hu1, hno⟩ := hfound0 hff
          subst hu1
          intro hP
          have h1 := PremSplit_perm used1 b.val hul1
          have h2 : (PremSplit used1 b.val).2.Perm (a.val.drop i.val) := by
            have h3 : (a.val.take i.val ++ (PremSplit used1 b.val).2).Perm
                (a.val.take i.val ++ a.val.drop i.val) := by
              rw [List.take_append_drop]
              exact ((hperm.append_right _).symm.trans h1.symm).trans hP.symm |>.symm.symm
            exact (List.perm_append_left_iff _).mp h3
          have hmem : x ∈ a.val.drop i.val := by
            have : a.val.drop i.val = x :: a.val.drop (i.val + 1) := by
              rw [List.drop_eq_getElem_cons hs]
              have := Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem hs))
              rw [this]
            rw [this]; exact List.mem_cons_self
          obtain ⟨k, hk1, hk2⟩ := PremSplit_mem2 used1 b.val x hul (h2.symm.mem_iff.mp hmem)
          exact hno k hk1 hk2
        · intro hft
          obtain ⟨k, hk1, hk2, hk3⟩ := hfound1 hft
          refine ⟨hlen, ?_⟩
          rw [hk3, hi2]
          have h := (PremSplit_set used.val b.val k x hul hk1 hk2).1
          have htake : a.val.take (i.val + 1) = a.val.take i.val ++ [x] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hs] 
            have := Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem hs))
            simp [this]
          rw [htake]
          exact (h.trans (hperm.cons x)).trans (List.perm_append_singleton x _).symm
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hia : i.val = a.val.length := by
          have : ¬ i.val < a.val.length := hlt
          omega
        constructor
        · intro _
          have hp := hperm
          rw [hia, List.take_length] at hp
          have h1 := PremSplit_perm used b.val hul
          have h2 : (PremSplit used b.val).2.length = 0 := by
            have := h1.length_eq
            simp only [List.length_append] at this
            have := hp.length_eq
            omega
          have h3 : (PremSplit used b.val).2 = [] := List.length_eq_zero_iff.mp h2
          rw [h3, List.append_nil] at h1
          exact (hp.symm.trans h1.symm).symm.symm
        · intro _; trivial
    · have hokf : ok1 = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd h (hf hokf)
  · simp only
    have hlenab : a.len = b.len ↔ a.val.length = b.val.length := by
      constructor
      · intro h; have := congrArg UScalar.val h; simpa [Slice.len] using this
      · intro h; exact UScalar.eq_of_val_eq (by simpa [Slice.len] using h)
    refine ⟨by simp, by rw [hused0]; simp, ?_, ?_⟩
    · intro h hP
      have h2 : ¬ a.len = b.len := by simpa using h
      exact h2 (hlenab.mpr hP.length_eq)
    · intro h
      have h2 : a.len = b.len := by simpa using h
      refine ⟨hlenab.mp h2, ?_⟩
      rw [hused0, PremSplit_replicate]
      simp

end Lemma.Link
