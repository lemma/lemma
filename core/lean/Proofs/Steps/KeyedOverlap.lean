module
public import Specification.Ir.Rules

/-! Two ranges of scalars have a scalar in common when the greater start is below the lesser end
(`Ir.Conflict`), and a conflict of keys is a conflict at every part. -/

@[expose] public section

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_lt_of_isLE_of_lt {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] {a b c : α}
    (hab : (cmp a b).isLE) (hbc : cmp b c = .lt) : cmp a c = .lt := by
  by_contra hac
  have hca : (cmp c a).isLE := by
    cases hh : cmp a c with
    | lt => exact absurd hh hac
    | eq => exact Ordering.isLE_of_eq_eq (Std.OrientedCmp.eq_symm hh)
    | gt => exact Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_gt hh)
  have hcb : (cmp c b).isLE := Std.TransCmp.isLE_trans hca hab
  exact Std.OrientedCmp.not_lt_of_isLE hcb hbc

theorem kd_lt_of_lt_of_isLE {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] {a b c : α}
    (hab : cmp a b = .lt) (hbc : (cmp b c).isLE) : cmp a c = .lt := by
  by_contra hac
  have hca : (cmp c a).isLE := by
    cases hh : cmp a c with
    | lt => exact absurd hh hac
    | eq => exact Ordering.isLE_of_eq_eq (Std.OrientedCmp.eq_symm hh)
    | gt => exact Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_gt hh)
  have hba : (cmp b a).isLE := Std.TransCmp.isLE_trans hbc hca
  exact Std.OrientedCmp.not_lt_of_isLE hba hab

theorem kd_overlap {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] (l1 h1 l2 h2 : α) :
    (∃ x, (cmp l1 x).isLE ∧ cmp x h1 = .lt ∧ (cmp l2 x).isLE ∧ cmp x h2 = .lt) ↔
    cmp (if (cmp l1 l2).isLE then l2 else l1) (if (cmp h1 h2).isLE then h1 else h2) = .lt := by
  constructor
  · rintro ⟨x, a1, b1, a2, b2⟩
    have hs : (cmp (if (cmp l1 l2).isLE then l2 else l1) x).isLE := by
      split_ifs
      · exact a2
      · exact a1
    have he : cmp x (if (cmp h1 h2).isLE then h1 else h2) = .lt := by
      split_ifs
      · exact b1
      · exact b2
    exact kd_lt_of_isLE_of_lt hs he
  · intro hlt
    refine ⟨if (cmp l1 l2).isLE then l2 else l1, ?_, ?_, ?_, ?_⟩
    · split_ifs with h
      · exact h
      · exact Std.ReflCmp.isLE_rfl
    · have he : (cmp (if (cmp h1 h2).isLE then h1 else h2) h1).isLE := by
        split_ifs with h
        · exact Std.ReflCmp.isLE_rfl
        · exact Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_not_isLE h)
      exact kd_lt_of_lt_of_isLE hlt he
    · split_ifs with h
      · exact Std.ReflCmp.isLE_rfl
      · exact Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_not_isLE h)
    · have he : (cmp (if (cmp h1 h2).isLE then h1 else h2) h2).isLE := by
        split_ifs with h
        · exact h
        · exact Std.ReflCmp.isLE_rfl
      exact kd_lt_of_lt_of_isLE hlt he

/-- `a` is below `b` or equal to it, both of one kind. -/
def ScLE (a b : Sc) : Prop := Sc.cmp a b = some .lt ∨ Sc.cmp a b = some .eq

/-- Some scalar is in both ranges. -/
def OverlapSc (l1 h1 l2 h2 : Sc) : Prop :=
  ∃ x : Sc, ScLE l1 x ∧ Sc.cmp x h1 = some .lt ∧ ScLE l2 x ∧ Sc.cmp x h2 = some .lt

open Classical in
/-- The four ends are of one kind and the greater start is below the lesser end. -/
def OverlapRhs (l1 h1 l2 h2 : Sc) : Prop :=
  (Sc.cmp l1 h1).isSome ∧ (Sc.cmp l1 l2).isSome ∧ (Sc.cmp l1 h2).isSome ∧
    Sc.cmp (if ScLE l1 l2 then l2 else l1) (if ScLE h1 h2 then h1 else h2) = some .lt

theorem kd_overlap_gen {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] (inj : α → Sc)
    (hc : ∀ a b, Sc.cmp (inj a) (inj b) = some (cmp a b))
    (hs : ∀ a x, (Sc.cmp (inj a) x).isSome → ∃ c, x = inj c) (l1 h1 l2 h2 : α) :
    OverlapSc (inj l1) (inj h1) (inj l2) (inj h2) ↔
      OverlapRhs (inj l1) (inj h1) (inj l2) (inj h2) := by
  have hle : ∀ a b, ScLE (inj a) (inj b) ↔ (cmp a b).isLE := by
    intro a b
    simp only [ScLE, hc, Option.some.injEq]
    cases cmp a b <;> simp
  have hite : ∀ (p : Prop) [Decidable p] (a b : α), inj (if p then a else b) =
      if p then inj a else inj b := by
    intro p _ a b; split_ifs <;> rfl
  have hov := kd_overlap (cmp := cmp) l1 h1 l2 h2
  unfold OverlapRhs OverlapSc
  classical
  have e1 : (if ScLE (inj l1) (inj l2) then inj l2 else inj l1) =
      inj (if (cmp l1 l2).isLE then l2 else l1) := by
    rw [hite]; simp only [hle]
  have e2 : (if ScLE (inj h1) (inj h2) then inj h1 else inj h2) =
      inj (if (cmp h1 h2).isLE then h1 else h2) := by
    rw [hite]; simp only [hle]
  rw [e1, e2, hc]
  simp only [hc, Option.isSome_some, true_and, Option.some.injEq]
  constructor
  · rintro ⟨x, a1, b1, a2, b2⟩
    obtain ⟨c, rfl⟩ := hs l1 x (by rcases a1 with h | h <;> simp [h])
    simp only [ScLE, hc, Option.some.injEq] at a1 a2 b1 b2
    refine hov.mp ⟨c, ?_, b1, ?_, b2⟩
    · rcases a1 with h | h <;> simp [h]
    · rcases a2 with h | h <;> simp [h]
  · intro h
    obtain ⟨x0, hx0, hx1, hx2, hx3⟩ := hov.mpr h
    refine ⟨inj x0, (hle _ _).mpr hx0, ?_, (hle _ _).mpr hx2, ?_⟩
    · rw [hc, hx1]
    · rw [hc, hx3]

theorem kd_overlap_bool (a b c d : Bool) :
    OverlapSc (.bool a) (.bool b) (.bool c) (.bool d) ↔
      OverlapRhs (.bool a) (.bool b) (.bool c) (.bool d) :=
  kd_overlap_gen (cmp := compare) Sc.bool (fun _ _ => rfl)
    (fun a x h => by cases x <;> simp_all [Sc.cmp]) a b c d

theorem kd_overlap_num (a b c d : ℚ) :
    OverlapSc (.num a) (.num b) (.num c) (.num d) ↔
      OverlapRhs (.num a) (.num b) (.num c) (.num d) :=
  kd_overlap_gen (cmp := compare) Sc.num (fun _ _ => rfl)
    (fun a x h => by cases x <;> simp_all [Sc.cmp]) a b c d

theorem kd_overlap_ratio (a b c d : ℚ) :
    OverlapSc (.ratio a) (.ratio b) (.ratio c) (.ratio d) ↔
      OverlapRhs (.ratio a) (.ratio b) (.ratio c) (.ratio d) :=
  kd_overlap_gen (cmp := compare) Sc.ratio (fun _ _ => rfl)
    (fun a x h => by cases x <;> simp_all [Sc.cmp]) a b c d

theorem kd_overlap_text (a b c d : List Nat) :
    OverlapSc (.text a) (.text b) (.text c) (.text d) ↔
      OverlapRhs (.text a) (.text b) (.text c) (.text d) :=
  kd_overlap_gen (cmp := compare) Sc.text (fun _ _ => rfl)
    (fun a x h => by cases x <;> simp_all [Sc.cmp]) a b c d

theorem kd_overlap_sc (l1 h1 l2 h2 : Sc) : OverlapSc l1 h1 l2 h2 ↔ OverlapRhs l1 h1 l2 h2 := by
  cases l1 <;> cases h1 <;> cases l2 <;> cases h2
  all_goals first
    | exact kd_overlap_bool _ _ _ _
    | exact kd_overlap_num _ _ _ _
    | exact kd_overlap_ratio _ _ _ _
    | exact kd_overlap_text _ _ _ _
    | (constructor
       · rintro ⟨x, h1, h2, h3, h4⟩
         cases x <;> simp_all [ScLE, Sc.cmp]
       · intro h
         simp_all [OverlapRhs, Sc.cmp])

/-! ### Conflicts of keys, part by part -/

/-- Some scalar matches both parts. -/
def PartsConflict (x y : Value) : Prop := ∃ s : Sc, Ir.partMatches x s ∧ Ir.partMatches y s

theorem kd_conflict_iff {a b : List Value} :
    Conflict a b ↔ List.Forall₂ PartsConflict a b := by
  constructor
  · rintro ⟨vs, h1, h2⟩
    induction h1 generalizing b with
    | nil => cases h2; exact .nil
    | cons hx hr ih =>
      cases h2 with
      | cons hy hr2 =>
        exact .cons ⟨_, hx, hy⟩ (ih hr2)
  · intro h
    induction h with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons hxy hr ih =>
      obtain ⟨s, hx, hy⟩ := hxy
      obtain ⟨vs, h1, h2⟩ := ih
      exact ⟨s :: vs, .cons hx h1, .cons hy h2⟩

end Lemma.Proofs
