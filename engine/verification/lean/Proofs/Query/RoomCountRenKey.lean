module
public import Proofs.Query.RoomCountRenRoot

/-! Layer 9 of the room (route B), REN, item 2: **finding (lc-run-16): the keys a swap renames are
not at most `Kq` long.**

The ledger charges the renamer `Bren = 1 + 3 * Kq` cells per entry of its memo (`LedgerInv.cells`),
and the swap premise `SwapCover` (RoomLedgerCanon) asks `ObjCover .. (Kq ..)`, that is
`PathsLe heap i Kq`: every key a renamed object reaches has at most `Kq = Kd (rhoMax)` parts. `Kd`
counts two parts per row and one application per definition between rows, but the instance of an
`apply` is at the path of its frame, the application, and **the positions of the binders of the
frame** (`Step.apply`, `steps.rs` `step_apply`). A place under `k` nested list operators has `k`
binders, and nothing bounds `k` by the definitions or the rows. So a key below a root can be longer
than `Kq` by about the depth of the nested bodies, and one `Renamer::cell` of an instance value at
such a key makes about `k` path cells for three memo entries.

Resolved in rp-run-4: `Kq` is now `Kb (bmax) (rhoMax)`, which counts one position per binder of the
frame after each application (`Room.Kb`, `Room.bmax`), and the planner's `Hq` charges the renamer
`1 + 3 * Kq` per entry. The theorems below keep the finding for the bound it was about, the parts
of the key of a site `Kd (rhoMax)` (the former `Kq`; `Bren` was `1 + 3 * Kd (rhoMax)`).

Lean-checked here: the length of the path `Step.apply` gives (`apply_path_length`); `Kq ≤ Kd N`
(`kq_le_kd`), so `Kq ≤ 8` for a program of three definitions and one row (`kq_three_one`); the key
of an `apply` under `6` or more binders of a frame below a root of two parts is longer than that
(`apply_key_gt_kq`); and for `k ≥ 73` binders the cells of the swapped path alone exceed three
entries' charge (`three_entries_lt`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger

/-- **The path of the instance of an `apply`** (`Step.apply`): the path of the frame, the
application and one position per binder of the frame. -/
theorem apply_path_length (Φ : Frame) (n : Nat) :
    (Φ.instance.path ++ [Segment.application n] ++ Φ.positions.map Segment.position).length =
      Φ.instance.path.length + 1 + Φ.bound.length := by
  simp [Frame.positions]
  omega

/-- The rows of a definition are at most `N`. -/
theorem rho_le_N (P : Program) (A : Annotations) (N dd : Nat) : rho P A N dd ≤ N := by
  unfold rho
  exact Nat.min_le_left _ _

theorem foldr_max_le {l : List Nat} {N : Nat} (h : ∀ x ∈ l, x ≤ N) : l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **`Kd (rhoMax)` (the former `Kq`) is at most `Kd N`.** -/
theorem kq_le_kd (P : Program) (A : Annotations) (N : Nat) : Kd P (rhoMax P A N) ≤ Kd P N := by
  unfold rhoMax
  refine kd_mono P (foldr_max_le fun x hx => ?_)
  obtain ⟨dd, -, rfl⟩ := List.mem_map.mp hx
  exact rho_le_N P A N dd

/-- **A program of three definitions with one row has `Kd (rhoMax) ≤ 8`.** -/
theorem kq_three_one (P : Program) (A : Annotations) (h3 : P.definitions.length = 3) :
    Kd P (rhoMax P A 1) ≤ 8 := by
  have := kq_le_kd P A 1
  have h8 : Kd P 1 = 8 := by
    unfold Kd
    rw [h3]
  omega

/-- **The key of an `apply` under `k ≥ 6` binders of a frame at a root `[label l, position 0]` of a
program of three definitions with one row is longer than `Kq`**, so `PathsLe heap i (Kq ..)` fails
at every cell that reaches it. -/
theorem apply_key_gt_kq (P : Program) (A : Annotations) (h3 : P.definitions.length = 3)
    (Φ : Frame) (l n : Nat) (hp : Φ.instance.path = [Segment.label l, Segment.position 0])
    (hk : 6 ≤ Φ.bound.length) :
    Kd P (rhoMax P A 1) < (Φ.instance.path ++ [Segment.application n] ++ Φ.positions.map Segment.position).length := by
  rw [apply_path_length, hp]
  have := kq_three_one P A h3
  simp only [List.length_cons, List.length_nil]
  omega

/-- **Three memo entries do not pay the swapped path of a key under `k ≥ 73` binders**: the
`Renamer::cell` of an instance value `Inst(I)` with `I` at `[label a, position 0, application n]`
and `k` positions, below the root `[label a, position 0]`, swapped for the root
`[label b, position 0]` whose region holds no such key yet, adds the memo entries of the value cell,
the instance cell and the path cell (3), and the cells of the path image after `[label b, position 0]`
(`k + 1`), the image instance and the image value (`k + 3` in all), while the ledger allows
`3 * Bren ≤ 75` (program of three definitions, one row). -/
theorem three_entries_lt (P : Program) (A : Annotations) (h3 : P.definitions.length = 3)
    (k : Nat) (hk : 73 ≤ k) : 3 * (1 + 3 * Kd P (rhoMax P A 1)) < k + 3 := by
  have := kq_three_one P A h3
  omega

end Lemma.Link.RoomCount
