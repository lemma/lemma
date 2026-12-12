module
public import Proofs.Room.Q25Args

/-! `Room.mc` by the tables of `member_counts`: the environment of a member of the rank `R` and the
layer `L` with `n` rows left reads `lowF n R L` (the members of a lower rank with `N + 1` rows left,
those of the rank `R` and a lower layer with `n`), `rowF n R` (those of a rank not above `R` with
`n - 1`) and the arguments of `finF R` (the members of a lower rank with `N + 1`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- The environment of the members of `d` with the tables `Lo`, `Ro`, `Ar` and no operand. -/
def levelEnv (Lo Ro Ar : Nat → Nat → Cnt) (d : Nat) : Env :=
  { d := d, ops := [], low := Lo, row := Ro, arg := Ar }

/-- The count of the first member of the label `l` of `d` in the environment of the tables. -/
noncomputable def levelF (Lo Ro Ar : Nat → Nat → Cnt) (d l : Nat) : Cnt :=
  match (P.definitions[d]?).bind (·.member l) with
  | some m => cnt P A N (levelEnv Lo Ro Ar d) m.expr (A.member d l)
  | none => Cnt.zero

/-- The members of a rank below `R` with `N + 1` rows left. -/
noncomputable def finF (R : Nat) (dd l : Nat) : Cnt :=
  if (A.member dd l).rank < R then mc P A N (N + 1) dd l else Cnt.zero

/-- The members of a rank below `R` with `N + 1` rows left, and of the rank `R` and a layer below
`L` with `n`. -/
noncomputable def lowF (n R L : Nat) (dd l : Nat) : Cnt :=
  if (A.member dd l).rank < R then mc P A N (N + 1) dd l
  else if (A.member dd l).rank = R ∧ (A.member dd l).layer < L then mc P A N n dd l
  else Cnt.zero

/-- The members of a rank not above `R` with `n - 1` rows left, none at `n = 0`. -/
noncomputable def rowF (n R : Nat) (dd l : Nat) : Cnt :=
  if 0 < n ∧ (A.member dd l).rank ≤ R then mc P A N (n - 1) dd l else Cnt.zero

/-- The members of a rank not above `R` with `n` rows left. -/
noncomputable def curF (n R : Nat) (dd l : Nat) : Cnt :=
  if (A.member dd l).rank ≤ R then mc P A N n dd l else Cnt.zero

theorem mc_level (n d l : Nat) :
    mc P A N n d l = levelF P A N (lowF P A N n (A.member d l).rank (A.member d l).layer)
      (rowF P A N n (A.member d l).rank) (argCnt P A N (finF P A N (A.member d l).rank)) d l := by
  rw [mc]
  unfold levelF levelEnv
  rcases hm : (P.definitions[d]?).bind (·.member l) with _ | m
  · rfl
  · simp only
    congr 1
    congr 1
    · funext dd l'
      unfold lowF Ann.Below
      split_ifs <;> first | rfl | omega

theorem mc_none (n d l : Nat) (h : (P.definitions[d]?).bind (·.member l) = none) :
    mc P A N n d l = Cnt.zero := by
  rw [mc]
  simp only [h]

theorem mc_proj (n dd l : Nat) :
    ((P.definitions[dd]?).bind (·.member l)).isSome ∨ mc P A N n dd l = Cnt.zero := by
  cases h : (P.definitions[dd]?).bind (·.member l) with
  | some m => exact Or.inl rfl
  | none => exact Or.inr (mc_none P A N n dd l h)

/-- A count of these tables is zero where the program has no member. -/
def ZeroOff (F : Nat → Nat → Cnt) : Prop :=
  ∀ dd l, ((P.definitions[dd]?).bind (·.member l)).isSome ∨ F dd l = Cnt.zero

theorem finF_zero (R : Nat) : ZeroOff P (finF P A N R) := by
  intro dd l
  by_cases hs : ((P.definitions[dd]?).bind (·.member l)).isSome
  · exact Or.inl hs
  · right
    have hn := Option.not_isSome_iff_eq_none.mp hs
    unfold finF; split_ifs <;> simp [mc_none P A N _ dd l hn]

theorem lowF_zero (n R L : Nat) : ZeroOff P (lowF P A N n R L) := by
  intro dd l
  by_cases hs : ((P.definitions[dd]?).bind (·.member l)).isSome
  · exact Or.inl hs
  · right
    have hn := Option.not_isSome_iff_eq_none.mp hs
    unfold lowF; split_ifs <;> simp [mc_none P A N _ dd l hn]

theorem rowF_zero (n R : Nat) : ZeroOff P (rowF P A N n R) := by
  intro dd l
  by_cases hs : ((P.definitions[dd]?).bind (·.member l)).isSome
  · exact Or.inl hs
  · right
    have hn := Option.not_isSome_iff_eq_none.mp hs
    unfold rowF; split_ifs <;> simp [mc_none P A N _ dd l hn]

theorem curF_zero (n R : Nat) : ZeroOff P (curF P A N n R) := by
  intro dd l
  by_cases hs : ((P.definitions[dd]?).bind (·.member l)).isSome
  · exact Or.inl hs
  · right
    have hn := Option.not_isSome_iff_eq_none.mp hs
    unfold curF; split_ifs <;> simp [mc_none P A N _ dd l hn]

end Lemma.Link.RoomQ
