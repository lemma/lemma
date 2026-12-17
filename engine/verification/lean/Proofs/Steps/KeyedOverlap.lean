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

/-- The kind of a scalar: scalars of one kind are ordered, of two kinds not. -/
def scKind : Sc → Nat
  | .bool _ => 0
  | .num _ | .radical _ => 1
  | .ratio _ => 2
  | .text _ => 3

theorem kd_sc_cmp_isSome {a b : Sc} : (Sc.cmp a b).isSome ↔ scKind a = scKind b := by
  cases a <;> cases b <;> simp [Sc.cmp, scKind]

theorem kd_sc_cmp_self (a : Sc) : Sc.cmp a a = some .eq := by
  cases a <;> simp [Sc.cmp]

theorem num_cmp_real (x y : ℚ) :
    compare x y = compare (x : ℝ) (y : ℝ) := by
  cases h : compare x y <;> symm
  · exact compare_lt_iff_lt.mpr (by exact_mod_cast compare_lt_iff_lt.mp h)
  · exact compare_eq_iff_eq.mpr (by exact_mod_cast compare_eq_iff_eq.mp h)
  · exact compare_gt_iff_gt.mpr (by exact_mod_cast compare_gt_iff_gt.mp h)

/-- Comparison observes the exact real number, independent of how its roots are stored. -/
inductive ScalarKey where
  | boolean (b : Bool)
  | number (n : ℝ)
  | ratio (q : ℚ)
  | text (s : List Nat)

noncomputable def scalarKey : Sc → ScalarKey
  | .bool b => .boolean b
  | .num q => .number q
  | .radical x => .number x.value
  | .ratio q => .ratio q
  | .text s => .text s

noncomputable def ScalarKey.cmp : ScalarKey → ScalarKey → Option Ordering
  | .boolean x, .boolean y => some (compare x y)
  | .number x, .number y => some (compare x y)
  | .ratio x, .ratio y => some (compare x y)
  | .text x, .text y => some (compare x y)
  | _, _ => none

theorem scalarKey_cmp (a b : Sc) : (scalarKey a).cmp (scalarKey b) = a.cmp b := by
  cases a <;> cases b <;> simp only [scalarKey, ScalarKey.cmp, Sc.cmp, num_cmp_real]

theorem kd_sc_cmp_eq {a b : Sc} : Sc.cmp a b = some .eq ↔ scalarKey a = scalarKey b := by
  rw [← scalarKey_cmp]
  cases scalarKey a <;> cases scalarKey b <;> simp [ScalarKey.cmp]

theorem kd_range_congr {a b : Value} {x y : Sc} (h : x.cmp y = some .eq) :
    partMatches (.range a b) x ↔ partMatches (.range a b) y := by
  simp only [partMatches, ← scalarKey_cmp, kd_sc_cmp_eq.mp h]

/-- The order of scalars of one kind as `compare` of a type with a transitive order. -/
theorem kd_sc_cases (a b c : Sc) (P : Option Ordering → Option Ordering → Option Ordering → Prop)
    (hgen : ∀ {α : Type} (cmp : α → α → Ordering) [Std.TransCmp cmp] (x y z : α),
      P (some (cmp x y)) (some (cmp y z)) (some (cmp x z)))
    (hnone : ∀ o1 o2 o3, (o1 = none ∨ o2 = none) → P o1 o2 o3) :
    P (Sc.cmp a b) (Sc.cmp b c) (Sc.cmp a c) := by
  cases a <;> cases b <;> cases c <;> simp only [num_cmp_real, Sc.cmp]
  all_goals first
    | exact hgen compare _ _ _
    | exact hnone _ _ _ (Or.inl rfl)
    | exact hnone _ _ _ (Or.inr rfl)

theorem kd_sc_le_lt {a b c : Sc} (h1 : ScLE a b) (h2 : Sc.cmp b c = some .lt) :
    Sc.cmp a c = some .lt := by
  revert h1 h2
  unfold ScLE
  apply kd_sc_cases a b c (fun o1 o2 o3 => (o1 = some .lt ∨ o1 = some .eq) → o2 = some .lt →
    o3 = some .lt)
  · intro α cmp _ x y z h1 h2
    simp only [Option.some.injEq] at h1 h2 ⊢
    exact kd_lt_of_isLE_of_lt (by rcases h1 with h | h <;> simp [h]) h2
  · intro o1 o2 o3 h h1 h2
    rcases h with rfl | rfl <;> simp_all

theorem kd_sc_lt_le {a b c : Sc} (h1 : Sc.cmp a b = some .lt) (h2 : ScLE b c) :
    Sc.cmp a c = some .lt := by
  revert h1 h2
  unfold ScLE
  apply kd_sc_cases a b c (fun o1 o2 o3 => o1 = some .lt → (o2 = some .lt ∨ o2 = some .eq) →
    o3 = some .lt)
  · intro α cmp _ x y z h1 h2
    simp only [Option.some.injEq] at h1 h2 ⊢
    exact kd_lt_of_lt_of_isLE h1 (by rcases h2 with h | h <;> simp [h])
  · intro o1 o2 o3 h h1 h2
    rcases h with rfl | rfl <;> simp_all

theorem kd_sc_le_trans {a b c : Sc} (h1 : ScLE a b) (h2 : ScLE b c) : ScLE a c := by
  revert h1 h2
  unfold ScLE
  apply kd_sc_cases a b c (fun o1 o2 o3 => (o1 = some .lt ∨ o1 = some .eq) →
    (o2 = some .lt ∨ o2 = some .eq) → (o3 = some .lt ∨ o3 = some .eq))
  · intro α cmp _ x y z h1 h2
    simp only [Option.some.injEq] at h1 h2 ⊢
    have h3 : (cmp x z).isLE := Std.TransCmp.isLE_trans
      (by rcases h1 with h | h
          · exact Ordering.isLE_of_eq_lt h
          · exact Ordering.isLE_of_eq_eq h)
      (by rcases h2 with h | h
          · exact Ordering.isLE_of_eq_lt h
          · exact Ordering.isLE_of_eq_eq h)
    cases hh : cmp x z <;> simp_all
  · intro o1 o2 o3 h h1 h2
    rcases h with rfl | rfl <;> simp_all

/-- Two scalars of one kind: the first is below or equal to the second, or above it. -/
theorem kd_sc_le_or_gt {a b : Sc} (h : scKind a = scKind b) :
    ScLE a b ∨ Sc.cmp b a = some .lt := by
  unfold ScLE
  cases a <;> cases b <;> simp only [scKind] at h <;> simp only [Sc.cmp, Option.some.injEq]
  all_goals first
    | omega
    | (apply Or.imp_right (fun h => Std.OrientedCmp.lt_of_gt h)
       exact (fun t : Ordering => show (t = .lt ∨ t = .eq) ∨ t = .gt by cases t <;> simp) _)

theorem kd_sc_not_le_of_lt {a b : Sc} (h : Sc.cmp b a = some .lt) : ¬ ScLE a b := by
  intro hab
  have hh := kd_sc_le_lt hab h
  rw [kd_sc_cmp_self] at hh
  contradiction

private theorem same_kind_le {x y : Sc} (h : ScLE x y) : scKind x = scKind y := by
  apply kd_sc_cmp_isSome.mp
  rcases h with h | h <;> simp [h]

private theorem same_kind_lt {x y : Sc} (h : x.cmp y = some .lt) : scKind x = scKind y :=
  same_kind_le (.inl h)

theorem kd_overlap_sc (l1 h1 l2 h2 : Sc) : OverlapSc l1 h1 l2 h2 ↔ OverlapRhs l1 h1 l2 h2 := by
  classical
  constructor
  · rintro ⟨x,a,b,c,d⟩
    refine ⟨kd_sc_cmp_isSome.mpr ((same_kind_le a).trans (same_kind_lt b)),
      kd_sc_cmp_isSome.mpr ((same_kind_le a).trans (same_kind_le c).symm),
      kd_sc_cmp_isSome.mpr ((same_kind_le a).trans (same_kind_lt d)), ?_⟩
    exact kd_sc_le_lt (b := x) (by split <;> assumption) (by split <;> assumption)
  · rintro ⟨p,q,r,h⟩
    have starts := kd_sc_le_or_gt (kd_sc_cmp_isSome.mp q)
    have ends := kd_sc_le_or_gt ((kd_sc_cmp_isSome.mp p).symm.trans (kd_sc_cmp_isSome.mp r))
    have refl (x : Sc) : ScLE x x := .inr (kd_sc_cmp_self x)
    refine ⟨if ScLE l1 l2 then l2 else l1, ?_, kd_sc_lt_le h ?_, ?_, kd_sc_lt_le h ?_⟩
    · split <;> first | assumption | apply refl
    · split
      · apply refl
      · exact .inl (ends.resolve_left (by assumption))
    · split
      · apply refl
      · exact .inl (starts.resolve_left (by assumption))
    · split <;> first | assumption | apply refl

/-! ### Conflicts of keys, part by part -/

theorem kd_partMatches_plain {v : Value} (hr : ∀ x y, v ≠ .range x y) (t : Sc) :
    Ir.partMatches v t ↔ ∃ x, scOf v = some x ∧ x.cmp t = some .eq := by
  cases v with
  | range x y => exact absurd rfl (hr x y)
  | _ => rfl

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
