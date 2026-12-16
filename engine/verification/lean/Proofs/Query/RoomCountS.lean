module
public import Proofs.Query.RoomLedger

/-! The room of the measure: the planner's acceptance
(`Program.queryRoom ≤ roomCap`, in bytes) bounds the static bound `S` of the ledger
(`RoomLedger.S`) far below `Usize.max`.

Each term of `S` is an entry of `queryRoom` divided by its byte weight: the heap `Hcells = H0 + Hq`
(`V * bCell`), the renamer's memo `Hren` (`Hren * bKeyEntry`), the place table `Pid`
(`Pid * bRecord`), the roots met and reached `Sw` (`Sw * bClassEdge`). So
`S ≤ 2^61 / 96 + 2^61 / 32 + 2^61 / 448 + 2 + 2 * (2^61 / 24) < 2^61 / 4`, and
`4 * S + 2 ≤ 2^61 = roomCap`, which every room of the ledger specs (`S + 1`, `4 * S + 2`) asks
below `Usize.max = 2^64 - 1`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger

/-- A member of a list of numbers is at most their greatest. -/
theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, .head _ => by simp
  | y :: l, .tail _ h => by
    simp only [List.foldr_cons]
    exact le_trans (le_foldr_max h) (le_max_right y _)

section Static

variable (P : Program) (A : Annotations) (N : Nat)

/-- The ledger's heap is the planner's: `Hcells = H0 + Hq`. -/
theorem Hcells_eq : Hcells P A N = H0 P A N + Hq P A N := by
  unfold Hcells routeRoom Bren Kq Hq factors
  ring

/-- **The entries of `queryRoom` that bound the terms of `S`**, each times its byte weight. -/
theorem queryRoom_terms_for (cells base : Nat) :
    (base + Hq P A N cells) * bCell ≤ P.queryRoom A N cells base ∧
    Hren P A N * bKeyEntry ≤ P.queryRoom A N cells base ∧
    Pid P A N cells * bRecord ≤ P.queryRoom A N cells base ∧
    Sw P A N * bClassEdge ≤ P.queryRoom A N cells base := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold Program.queryRoom; apply le_foldr_max; simp)

theorem queryRoom_terms :
    Hcells P A N * bCell ≤ P.queryRoom A N ∧ Hren P A N * bKeyEntry ≤ P.queryRoom A N ∧
      Pid P A N * bRecord ≤ P.queryRoom A N ∧ Sw P A N * bClassEdge ≤ P.queryRoom A N := by
  rw [Hcells_eq]
  exact queryRoom_terms_for P A N reqCap (H0 P A N)

theorem load_within_room {cells base cap : Nat} (minimum : 32 ≤ cap)
    (admit : P.queryRoom A N cells base ≤ cap) :
    4 * S P A N (base + Hq P A N cells) cells + 2 ≤ cap := by
  obtain ⟨h1, h2, h3, h4⟩ := queryRoom_terms_for P A N cells base
  unfold S
  unfold bCell bKeyEntry bRecord bClassEdge at *
  omega

variable {P A N}

/-- **The static bound of the ledger fits a quarter of the room cap**: `4 * S + 2 ≤ roomCap`, from
the planner's acceptance. -/
theorem four_S_le_roomCap (h : P.queryRoom A N ≤ roomCap) : 4 * S P A N + 2 ≤ roomCap := by
  rw [S, Hcells_eq]
  exact load_within_room P A N (by decide) h

/-- `S < 2^61`. -/
theorem S_lt (h : P.queryRoom A N ≤ roomCap) : S P A N < 2 ^ 61 := by
  have := four_S_le_roomCap h
  unfold roomCap at this
  omega

/-- **The rooms of the ledger specs** (`S + 1 ≤ Usize.max` and `4 * S + 2 ≤ Usize.max`, the latter
of `materialize` and `recall`), from the planner's acceptance on a 64-bit platform. -/
theorem S_rooms (h64 : Aeneas.Std.Usize.max = 2 ^ 64 - 1) (h : P.queryRoom A N ≤ roomCap) :
    S P A N + 1 ≤ Aeneas.Std.Usize.max ∧ 4 * S P A N + 2 ≤ Aeneas.Std.Usize.max := by
  have := four_S_le_roomCap h
  unfold roomCap at this
  rw [h64]
  omega

end Static

/-- **The rooms of the ledger specs from a plan**: a program that planning accepts (`Planned`), with
representable data (`Usize.max = 2^64 - 1`, `usizeMax_of`), has `S + 1` and `4 * S + 2` below
`Usize.max` at the rows of its limits. -/
theorem S_rooms_of_planned {P : Program} {A : Annotations} {L : Limits} (hp : Planned P A L)
    (h64 : Aeneas.Std.Usize.max = 2 ^ 64 - 1) :
    S P A L.rows + 1 ≤ Aeneas.Std.Usize.max ∧ 4 * S P A L.rows + 2 ≤ Aeneas.Std.Usize.max :=
  S_rooms h64 hp.hroom

end Lemma.Link.RoomCount
