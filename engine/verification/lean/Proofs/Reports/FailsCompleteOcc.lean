module

public import Proofs.Reports.FailsCompleteWalk

/-! `FailsComplete`: the occurrences of an expression are the ends of the walks of `Expr.AnnStep`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Expr.children_step {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Bool} (h : c ∈ Expr.children b a e) :
    ∃ i, Expr.AnnStep b (e, a) i c.2.2 (c.1, c.2.1) := by
  have hz := Expr.children_part h
  unfold Expr.children at h
  split at h
  · rename_i hb
    split at h
    · rename_i l body al ab hp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · refine ⟨0, ?_, ?_, ?_⟩
        · simp [hp]
        · simp [hq]
        · simp
      · refine ⟨1, ?_, ?_, ?_⟩
        · simp [hp]
        · simp [hq]
        · simp [hb, hq]
    · rename_i hne
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      rw [List.getElem?_zip_eq_some] at hi
      refine ⟨i, hi.1, hi.2, ?_⟩
      have hnl : ¬ ((e.bodyOp?).isSome ∧ i = 1 ∧ a.parts.length = 2) := by
        rintro ⟨-, -, hl⟩
        obtain ⟨l, body, hl'⟩ : ∃ l body, e.parts = [l, body] := by
          obtain ⟨⟨l, body⟩, hh⟩ : ∃ lb, e.bodyOp? = some lb := by
            revert hb; cases e.bodyOp? <;> simp
          exact ⟨_, _, Lemma.Ir.Expr.parts_of_bodyOp hh⟩
        obtain ⟨al, ab, hq'⟩ : ∃ al ab, a.parts = [al, ab] := by
          match hh : a.parts, hl with
          | [x, y], _ => exact ⟨x, y, rfl⟩
        exact hne l body al ab hl' hq'
      simp only [hnl, ↓reduceIte]
  · rename_i hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    rw [List.getElem?_zip_eq_some] at hi
    refine ⟨i, hi.1, hi.2, ?_⟩
    have hnl : ¬ ((e.bodyOp?).isSome ∧ i = 1 ∧ a.parts.length = 2) := by
      rintro ⟨h1, -, -⟩
      rw [hb] at h1
      simp at h1
    simp only [hnl, ↓reduceIte]

theorem Expr.children_of_step {b b' : Bool} {a : Ann} {e p : Expr} {pa : Ann} {i : Nat}
    (h : Expr.AnnStep b (e, a) i b' (p, pa)) :
    (p, pa, b') ∈ Expr.children b a e := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hzip : (p, pa) ∈ e.parts.zip a.parts :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩⟩
  cases hb : e.bodyOp? with
  | none =>
    simp only [hb, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte] at h3
    subst h3
    unfold Expr.children
    rw [hb]
    exact List.mem_map.mpr ⟨(p, pa), hzip, rfl⟩
  | some lb =>
    obtain ⟨l, bd⟩ := lb
    have hp := Lemma.Ir.Expr.parts_of_bodyOp hb
    by_cases ha : ∃ al ab, a.parts = [al, ab]
    · obtain ⟨al, ab, hq⟩ := ha
      rw [hp] at h1
      rw [hq] at h2
      unfold Expr.children
      rw [hb]
      simp only [hp, hq]
      match i, h1, h2 with
      | 0, h1, h2 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2
        simp only [hb, hq, Option.isSome_some, true_and, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.zero_ne_one, false_and, ↓reduceIte] at h3
        subst h3
        simp
      | 1, h1, h2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2
        simp only [hb, hq, Option.isSome_some, true_and, List.length_cons, List.length_nil,
          Nat.reduceAdd, ↓reduceIte] at h3
        subst h3
        simp
      | i + 2, h1, _ => simp at h1
    · have hnl : ¬ ((e.bodyOp?).isSome ∧ i = 1 ∧ a.parts.length = 2) := by
        rintro ⟨-, -, hl⟩
        apply ha
        match hh : a.parts, hl with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      simp only [hnl, ↓reduceIte] at h3
      subst h3
      unfold Expr.children
      simp only [hb]
      split
      · rename_i _ _ al ab _ hq'
        exact absurd ⟨al, ab, hq'⟩ ha
      · exact List.mem_map.mpr ⟨(p, pa), hzip, rfl⟩

theorem Expr.occFuel_walk : ∀ (fuel : Nat) (b0 : Bool) (a : Ann) (e : Expr)
    (o : Expr × Bool × Ann), o ∈ Expr.occFuel fuel b0 a e →
    ∃ ns b x xa, Walk Expr.AnnStep ns b0 (e, a) b (x, xa) ∧ o.1 = x ∧ o.2.1 = b ∧ o.2.2 = xa
  | 0, b0, a, e, o, h => by simp [Expr.occFuel] at h
  | k + 1, b0, a, e, o, h => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], b0, e, a, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · obtain ⟨c, hc, ho⟩ := List.mem_flatMap.mp h
      obtain ⟨ns, b, x, xa, hw, h1, h2, h3⟩ := Expr.occFuel_walk k _ _ _ o ho
      obtain ⟨i, hi⟩ := Expr.children_step hc
      exact ⟨i :: ns, b, x, xa, ⟨c.2.2, (c.1, c.2.1), hi, hw⟩, h1, h2, h3⟩

theorem Expr.walk_occFuel : ∀ (ns : List Nat) (fuel : Nat) (b0 : Bool) (a : Ann) (e : Expr)
    (b : Bool) (x : Expr) (xa : Ann), Walk Expr.AnnStep ns b0 (e, a) b (x, xa) → ns.length < fuel →
    (x, b, xa) ∈ Expr.occFuel fuel b0 a e
  | [], fuel, b0, a, e, b, x, xa, hw, hl => by
    obtain ⟨rfl, h⟩ := hw
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    rw [Expr.occFuel_succ]; exact List.mem_cons_self
  | i :: ns, fuel, b0, a, e, b, x, xa, hw, hl => by
    obtain ⟨b1, ⟨p, pa⟩, hs, hw'⟩ := hw
    have hc := Expr.children_of_step hs
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    have hm := Expr.walk_occFuel ns k b1 pa p b x xa hw' (by simp at hl; omega)
    rw [Expr.occFuel_succ]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(p, pa, b1), hc, hm⟩)

theorem Expr.walk_length_le : ∀ (ns : List Nat) (b0 : Bool) (e : Expr) (a : Ann) (b : Bool)
    (x : Expr) (xa : Ann), Walk Expr.AnnStep ns b0 (e, a) b (x, xa) →
    ns.length ≤ SizeOf.sizeOf e
  | [], _, e, _, _, _, _, _ => Nat.zero_le _
  | i :: ns, b0, e, a, b, x, xa, hw => by
    obtain ⟨b1, ⟨p, pa⟩, hs, hw'⟩ := hw
    have := Expr.walk_length_le ns b1 p pa b x xa hw'
    have := Lemma.Ir.Primary.sizeOf_getElem? hs.1
    simp only [List.length_cons] at *
    omega

/-- The occurrences of an expression are the ends of its walks. -/
theorem Expr.occ_walk {a : Ann} {e : Expr} {o : Expr × Bool × Ann}
    (h : o ∈ Expr.occ a e) :
    ∃ ns b x xa, Walk Expr.AnnStep ns false (e, a) b (x, xa) ∧ o.1 = x ∧ o.2.1 = b ∧
      o.2.2 = xa :=
  Expr.occFuel_walk _ _ _ _ _ h

theorem Expr.walk_occ {a : Ann} {e : Expr} {ns : List Nat} {b : Bool} {x : Expr}
    {xa : Ann} (h : Walk Expr.AnnStep ns false (e, a) b (x, xa)) :
    (x, b, xa) ∈ Expr.occ a e :=
  Expr.walk_occFuel ns _ false a e b x xa h (Nat.lt_succ_of_le (Expr.walk_length_le _ _ _ _ _ _ _ h))

end Lemma.Ir
