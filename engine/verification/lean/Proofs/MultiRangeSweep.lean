module
public import Proofs.Steps.KeyedSweep

/-! Sweeping by the first interval and checking all other range coordinates. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution Lemma.Link.Merge

/-- Parts that conflict start at scalars of one kind. -/
theorem kd_conflict_kind {x y : Value} {a b : Sc} (hx : kdStart (kdShapeOf x) = some a)
    (hy : kdStart (kdShapeOf y) = some b) (h : PartsConflict x y) : scKind a = scKind b := by
  obtain ⟨s, h1, h2⟩ := h
  have hk : ∀ {v : Value} {c : Sc}, kdStart (kdShapeOf v) = some c → Ir.partMatches v s →
      scKind c = scKind s := by
    intro v c hv hm
    rw [kd_partMatches_shape] at hm
    cases hs : kdShapeOf v with
    | never => rw [hs] at hv; cases hv
    | point t =>
      rw [hs] at hv hm
      simp only [kdStart, Option.some.injEq] at hv
      subst hv hm; rfl
    | span l h =>
      rw [hs] at hv hm
      simp only [kdStart, Option.some.injEq] at hv
      subst hv
      exact kd_scLE_kind hm.1
  rw [hk hx h1, hk hy h2]

theorem kd_before_start {x : Value} {a b : Sc} (hx : kdStart (kdShapeOf x) = some a)
    (le : ScLE b a) : ¬ kdEndsBefore (kdShapeOf x) b := by
  intro before
  have self := kd_endsBefore_mono hx (kd_scLE_kind le).symm before le
  cases hs : kdShapeOf x with
  | never => rw [hs] at hx; cases hx
  | point t =>
    rw [hs] at hx self
    simp only [kdStart, Option.some.injEq] at hx
    subst t
    exact kd_sc_lt_not_eq self rfl
  | span lo hi =>
    rw [hs] at hx self
    simp only [kdStart, Option.some.injEq] at hx
    subst lo
    exact self (kd_sc_gt_of_lt (kd_shape_span hs).1)

/-- The two checked end comparisons decide intersection for any ordered
pair of nonempty coordinates, including points and half-open spans. -/
theorem kd_intersection {x y : Value} {a b : Sc} (hx : kdStart (kdShapeOf x) = some a)
    (hy : kdStart (kdShapeOf y) = some b) :
    PartsConflict x y ↔ scKind a = scKind b ∧ ¬ kdEndsBefore (kdShapeOf x) b ∧
      ¬ kdEndsBefore (kdShapeOf y) a := by
  by_cases kind : scKind a = scKind b
  · rw [and_iff_right kind]
    by_cases gt : Sc.cmp a b = some .gt
    · have lt := kd_sc_lt_of_gt gt
      rw [and_iff_right (kd_before_start hx (.inl lt)),
        ← kd_sweep_conflict hy hx kind.symm (by rw [lt]; simp)]
      exact ⟨kd_pc_symm, kd_pc_symm⟩
    · rw [and_iff_left (kd_before_start hy (kd_sc_le_of_not_gt kind gt))]
      exact kd_sweep_conflict hx hy kind gt
  · exact ⟨fun h => False.elim (kind (kd_conflict_kind hx hy h)), fun h => False.elim (kind h.1)⟩

/-- The two nested loops mark both rows of each intersecting pair. -/
def kdPair (ms ord : List Nat) (C : Nat → Nat → Prop) (i j x : Nat) : Prop :=
  C (kdRow ms ord i) (kdRow ms ord j) ∧ (x = kdRow ms ord i ∨ x = kdRow ms ord j)

def kdFollowing (ms ord : List Nat) (C : Nat → Nat → Prop) (i n x : Nat) : Prop :=
  ∃ j, i < j ∧ j < n ∧ kdPair ms ord C i j x

def kdPairs (ms ord : List Nat) (C : Nat → Nat → Prop) (n x : Nat) : Prop :=
  ∃ i < n, kdFollowing ms ord C i ord.length x

section
variable {ms ord : List Nat} {g : Nat → Value} {st : Nat → Sc} {K : Nat}
  {C : Nat → Nat → Prop} {i j : Nat}

theorem kd_following_step (lt : i < j) (x : Nat) :
    kdFollowing ms ord C i (j + 1) x ↔ kdFollowing ms ord C i j x ∨ kdPair ms ord C i j x := by
  constructor
  · rintro ⟨k, a, b, pair⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp b with h | rfl
    · exact .inl ⟨k,a,h,pair⟩
    · exact .inr pair
  · rintro (⟨k,a,b,pair⟩ | pair)
    · exact ⟨k,a,by omega,pair⟩
    · exact ⟨j,lt,by omega,pair⟩

/-- Once a start is too late, every subsequent start is too late. -/
theorem kd_following_stop (H : SweepHyp ms ord g st K) (bound : j < ord.length)
    (ended : kdEndsBefore (kdShapeOf (g (kdRow ms ord i))) (st (kdRow ms ord j)))
    (first : ∀ a ∈ ms, ∀ b ∈ ms, a ≠ b → C a b → PartsConflict (g a) (g b)) (x : Nat) :
    kdFollowing ms ord C i ord.length x ↔ kdFollowing ms ord C i j x := by
  constructor
  · rintro ⟨k,a,b,pair⟩
    refine ⟨k,a,?_,pair⟩
    by_contra h
    have bi : i < ord.length := by omega
    have h1 := H.start _ (kd_row_mem H bi)
    have h2 := H.start _ (kd_row_mem H bound)
    have stop := kd_endsBefore_mono h1.1 (h1.2.trans h2.2.symm) ended
      (kd_sweep_le H (by omega : j ≤ k) b)
    exact (kd_sweep_conf H a.le b).mp (first _ (kd_row_mem H bi) _ (kd_row_mem H b)
      (fun eq => a.ne (kd_row_inj H bi b eq)) pair.1) stop
  · rintro ⟨k,a,b,pair⟩
    exact ⟨k,a,by omega,pair⟩

theorem kd_pairs_done (H : SweepHyp ms ord g st K) (len : ord.length = ms.length)
    (symm : ∀ a ∈ ms, ∀ b ∈ ms, a ≠ b → C a b → C b a) (x : Nat) :
    kdPairs ms ord C ord.length x ↔ x ∈ ms ∧ ∃ y ∈ ms, y ≠ x ∧ C x y := by
  constructor
  · rintro ⟨i,hi,j,lt,hj,conflict,hx⟩
    have left := kd_row_mem H hi
    have right := kd_row_mem H hj
    have ne := fun eq => lt.ne (kd_row_inj H hi hj eq)
    rcases hx with rfl | rfl
    · exact ⟨left,_,right,Ne.symm ne,conflict⟩
    · exact ⟨right,_,left,ne,symm _ left _ right ne conflict⟩
  · rintro ⟨hx,y,hy,ne,conflict⟩
    obtain ⟨i,hi,rfl⟩ := kd_row_onto H len hx
    obtain ⟨j,hj,rfl⟩ := kd_row_onto H len hy
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ⟨i,hi,j,lt,hj,conflict,.inl rfl⟩
    · exact False.elim (ne rfl)
    · exact ⟨j,hj,i,gt,hi,symm _ hx _ hy (Ne.symm ne) conflict,.inr rfl⟩
end

end Lemma.Proofs
