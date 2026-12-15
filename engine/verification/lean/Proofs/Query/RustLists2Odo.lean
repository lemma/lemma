module

public import Proofs.Query.RustLists1Base

/-! Part C8 of goal 5 (proof plan 2.5): the odometer of `keyed_values` of `astep/lists.rs`.

`advance(pick, lens)` steps a mixed-radix counter whose digit `i` runs below `lens[i]`, digit `0`
the least significant. Its value is `odoRank pick lens`. Over a valid pick (every digit below its
length) `advance` gives `true` and a valid pick of value one more, or `false` exactly when the value
was the last, `lens.prod - 1` (`advance_spec`). Valid picks of one value are equal (`odoRank_inj`)
and every valid pick has a value below `lens.prod` (`odoRank_lt`), so a loop that starts at the
zero pick and runs while `advance` gives `true` meets every valid pick once (`odo_visit_succ`,
`odo_visit_all`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

/-! ## The value of a pick -/

/-- The value of a pick with digit lengths `l`, digit `0` the least significant. -/
def odoRank : List Nat → List Nat → Nat
  | p :: ps, l :: ls => p + l * odoRank ps ls
  | _, _ => 0

theorem odoRank_replicate_zero : ∀ (i : Nat) (l : List Nat), odoRank (List.replicate i 0) l = 0
  | 0, _ => by simp [odoRank]
  | i + 1, [] => by simp [List.replicate_succ, odoRank]
  | i + 1, _ :: l => by
    simp only [List.replicate_succ, odoRank, Nat.zero_add]
    rw [odoRank_replicate_zero i l, Nat.mul_zero]

theorem odoRank_append : ∀ (a b l : List Nat), a.length ≤ l.length →
    odoRank (a ++ b) l = odoRank a (l.take a.length) +
      (l.take a.length).prod * odoRank b (l.drop a.length)
  | [], b, l, _ => by simp [odoRank]
  | _ :: a, b, [], h => by simp at h
  | x :: a, b, y :: l, h => by
    simp only [List.cons_append, odoRank, List.length_cons, List.take_succ_cons,
      List.prod_cons, List.drop_succ_cons]
    rw [odoRank_append a b l (by simpa using h)]
    ring

/-- A pick whose every digit is its last: the value is the last, `l.prod - 1`. -/
theorem odoRank_full : ∀ {p l : List Nat}, List.Forall₂ (fun a b => a + 1 = b) p l →
    odoRank p l + 1 = l.prod
  | _, _, .nil => by simp [odoRank]
  | x :: p, y :: l, .cons h hr => by
    simp only [odoRank, List.prod_cons]
    rw [← odoRank_full hr, ← h]
    ring

/-- A valid pick has a value below the product of the lengths. -/
theorem odoRank_lt : ∀ {p l : List Nat}, List.Forall₂ (· < ·) p l → odoRank p l < l.prod
  | _, _, .nil => by simp [odoRank]
  | x :: p, y :: l, .cons h hr => by
    simp only [odoRank, List.prod_cons]
    have h1 := odoRank_lt hr
    have h2 : y * (odoRank p l + 1) ≤ y * l.prod := Nat.mul_le_mul_left y h1
    nlinarith

/-- Valid picks of one value are equal. -/
theorem odoRank_inj : ∀ {p q l : List Nat}, List.Forall₂ (· < ·) p l → List.Forall₂ (· < ·) q l →
    odoRank p l = odoRank q l → p = q
  | _, _, _, .nil, .nil, _ => rfl
  | x :: p, x' :: q, y :: l, .cons h hr, .cons h' hr', he => by
    simp only [odoRank] at he
    have hm : (x + y * odoRank p l) % y = (x' + y * odoRank q l) % y := by rw [he]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt h'] at hm
    subst hm
    have hy : 0 < y := by omega
    have : odoRank p l = odoRank q l := by
      have := Nat.add_left_cancel he
      exact Nat.eq_of_mul_eq_mul_left hy this
    rw [odoRank_inj hr hr' this]

theorem f2_lt_replicate : ∀ {a b : List Nat}, List.Forall₂ (· < ·) a b →
    List.Forall₂ (· < ·) (List.replicate a.length 0) b
  | _, _, .nil => .nil
  | _, _, .cons h hr => by
    rw [List.length_cons, List.replicate_succ]
    exact .cons (by omega) (f2_lt_replicate hr)

/-- The zero pick is valid when every length is positive. -/
theorem f2_zero_valid : ∀ {l : List Nat}, (∀ x ∈ l, 0 < x) →
    List.Forall₂ (· < ·) (List.replicate l.length 0) l
  | [], _ => .nil
  | x :: l, h => by
    rw [List.length_cons, List.replicate_succ]
    exact .cons (h x List.mem_cons_self) (f2_zero_valid fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem odoRank_zero (l : List Nat) : odoRank (List.replicate l.length 0) l = 0 :=
  odoRank_replicate_zero _ l

/-! ## Visiting the picks in order -/

/-- The valid picks of value below `n`. -/
def OdoBelow (l : List Nat) (n : Nat) (q : List Nat) : Prop :=
  List.Forall₂ (· < ·) q l ∧ odoRank q l < n

theorem odo_visit_zero (l : List Nat) (q : List Nat) : ¬ OdoBelow l 0 q := fun h => by
  have := h.2
  omega

/-- One more value: the picks below the value of `p`, and `p`. -/
theorem odo_visit_succ {l p : List Nat} (hp : List.Forall₂ (· < ·) p l) (q : List Nat) :
    OdoBelow l (odoRank p l + 1) q ↔ OdoBelow l (odoRank p l) q ∨ q = p := by
  constructor
  · rintro ⟨hq, hr⟩
    by_cases h : odoRank q l < odoRank p l
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr (odoRank_inj hq hp (by omega))
  · rintro (⟨hq, hr⟩ | rfl)
    · exact ⟨hq, by omega⟩
    · exact ⟨hp, by omega⟩

/-- Below the product of the lengths: every valid pick. -/
theorem odo_visit_all {l : List Nat} (q : List Nat) :
    OdoBelow l l.prod q ↔ List.Forall₂ (· < ·) q l :=
  ⟨fun h => h.1, fun h => ⟨h, odoRank_lt h⟩⟩

/-! ## `advance` -/

theorem set_rep_cons {α : Type} (z : α) (i : Nat) (d x : α) (rest : List α) :
    (List.replicate i z ++ d :: rest).set i x = List.replicate i z ++ x :: rest := by
  rw [List.set_append_right _ _ (by simp)]
  simp

theorem rep_snoc_append {α : Type} (z : α) (i : Nat) (rest : List α) :
    List.replicate i z ++ z :: rest = List.replicate (i + 1) z ++ rest := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

/-- The value one more: the first `i` digits were last and become zero, digit `i` grows. -/
theorem odoRank_carry {P L : List Nat} (hv : List.Forall₂ (· < ·) P L) {i : Nat}
    (hi : i < P.length) (hfull : List.Forall₂ (fun a b => a + 1 = b) (P.take i) (L.take i)) :
    odoRank (List.replicate i 0 ++ (P[i] + 1) :: P.drop (i + 1)) L = odoRank P L + 1 := by
  have hlen : P.length = L.length := hv.length_eq
  have hiL : i < L.length := by omega
  have h1 := odoRank_append (P.take i) (P.drop i) L (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h1
  have h2 := odoRank_append (List.replicate i 0) ((P[i] + 1) :: P.drop (i + 1)) L (by simp; omega)
  rw [List.length_replicate, odoRank_replicate_zero, Nat.zero_add] at h2
  have h3 := odoRank_full hfull
  rw [h1, h2, List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hiL]
  simp only [odoRank]
  rw [← h3]
  ring

theorem advance_spec (pick lens : Slice Usize)
    (hv : List.Forall₂ (· < ·) (pick.val.map (·.val)) (lens.val.map (·.val))) :
    eval.query.astep.lists.advance pick lens ⦃ r =>
      r.2.val.length = pick.val.length ∧
      (r.1 = true → List.Forall₂ (· < ·) (r.2.val.map (·.val)) (lens.val.map (·.val)) ∧
        odoRank (r.2.val.map (·.val)) (lens.val.map (·.val)) =
          odoRank (pick.val.map (·.val)) (lens.val.map (·.val)) + 1) ∧
      (r.1 = false → odoRank (pick.val.map (·.val)) (lens.val.map (·.val)) + 1 =
        (lens.val.map (·.val)).prod) ⦄ := by
  unfold eval.query.astep.lists.advance eval.query.astep.lists.advance_loop
  set P := pick.val.map (·.val) with hP
  set L := lens.val.map (·.val) with hL
  have hlen : P.length = L.length := hv.length_eq
  have hPl : P.length = pick.val.length := by simp [hP]
  have hLl : L.length = lens.val.length := by simp [hL]
  apply loop.spec_decr_nat
    (measure := fun x : Slice Usize × Usize => pick.val.length - x.2.val)
    (inv := fun x => x.2.val ≤ pick.val.length ∧
      x.1.val.map (·.val) = List.replicate x.2.val 0 ++ P.drop x.2.val ∧
      List.Forall₂ (fun a b => a + 1 = b) (P.take x.2.val) (L.take x.2.val))
  · rintro ⟨pk, i⟩ ⟨hi, hpk, hfull⟩
    simp only at hi hpk hfull ⊢
    have hpkl : pk.val.length = pick.val.length := by
      have := congrArg List.length hpk
      simp only [List.length_map, List.length_append, List.length_replicate,
        List.length_drop] at this
      omega
    unfold eval.query.astep.lists.advance_loop.body
    by_cases hlt : i < Slice.len pk
    · have hlt' : i.val < pick.val.length := by scalar_tac
      have hiP : i.val < P.length := by omega
      have hiL : i.val < L.length := by omega
      have hpki : (pk.val[i.val]'(by omega)).val = P[i.val] := by
        have := congrArg (·[i.val]?) hpk
        simp only [List.getElem?_map] at this
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hiP,
          List.getElem?_eq_getElem (by omega)] at this
        simpa using this
      have hlensi : (lens.val[i.val]'(by omega)).val = L[i.val] := by simp [hL]
      have hPi : P[i.val] < L[i.val] := by
        have := List.Forall₂.get hv hiP hiL
        simpa using this
      simp only [hlt, ↓reduceIte]
      step as ⟨i2, hi2⟩
      have hmax : P[i.val] + 1 ≤ Usize.max := by
        have hle : (lens.val[i.val]'(by omega)).val ≤ Usize.max := by scalar_tac
        omega
      have hi2v : i2.val = P[i.val] := by rw [hi2]; exact hpki
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = L[i.val] := by rw [hi4]; exact hlensi
      by_cases hlt2 : i3 < i4
      · simp only [hlt2, ↓reduceIte]
        step as ⟨i5, hi5⟩
        step with Slice.update_spec pk i i5 (by scalar_tac) as ⟨pk1, hpk1⟩
        have hval : pk1.val.map (·.val) =
            List.replicate i.val 0 ++ (P[i.val] + 1) :: P.drop (i.val + 1) := by
          rw [hpk1, Slice.set_val_eq, List.map_set, hpk, List.drop_eq_getElem_cons hiP, set_rep_cons]
          rw [hi5, hi2v]
        refine ⟨by simp [hpk1, Slice.set_val_eq, hpkl], fun _ => ⟨?_, ?_⟩, fun h => absurd h (by simp)⟩
        · rw [hval]
          have hL' : L = L.take i.val ++ L[i.val] :: L.drop (i.val + 1) := by
            rw [← List.drop_eq_getElem_cons hiL, List.take_append_drop]
          rw [hL']
          refine List.rel_append ?_ (.cons ?_ (List.forall₂_drop _ hv))
          · have hf := f2_lt_replicate (List.forall₂_take i.val hv)
            rwa [List.length_take, Nat.min_eq_left (by omega)] at hf
          · have : i3.val < i4.val := hlt2
            omega
        · rw [hval]
          exact odoRank_carry hv hiP hfull
      · simp only [hlt2, ↓reduceIte]
        step with Slice.update_spec pk i 0#usize (by scalar_tac) as ⟨pk1, hpk1⟩
        step as ⟨i5, hi5⟩
        have hlast : P[i.val] + 1 = L[i.val] := by
          have : ¬ i3.val < i4.val := hlt2
          omega
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hpk1, Slice.set_val_eq, List.map_set, hpk, List.drop_eq_getElem_cons hiP, set_rep_cons,
            hi5]
          exact rep_snoc_append 0 i.val _
        · rw [hi5, List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hiP,
            List.getElem?_eq_getElem hiL]
          exact List.rel_append hfull (.cons hlast .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : i.val = pick.val.length := by scalar_tac
      refine ⟨by omega, fun h => absurd h (by simp), fun _ => ?_⟩
      rw [hin, ← hPl, List.take_length, hlen, List.take_length] at hfull
      exact odoRank_full hfull
  · exact ⟨by simp, by simp [hP], by simp⟩

end Lemma.Link.QueryLists
