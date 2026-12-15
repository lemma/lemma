module

public import Proofs.Query.QueryAStepAdd

/-! sl-run-6: **coverage of `drAS` by `Occ.cells`** for the rules whose charge is now local.

- `unique`/`index` (decision C): `drAS = Ck π`; with `Ck π ≤ keyedOcc o` for the occurrence `o` of
  `π` (`keyedLocal_le_occ` gives `keyedLocal ≤ keyedOcc o` from `KeyedLocalCount`), `drAS π ≤
  Occ.cells o` (`cover_keyed`, from `keyedOcc_le_cells`).
- `and`/`or`: `cover_junction` (sl-run-4).
- One leaf of a search (item 3 of decision B): the fixed charge of a step, `16 + shapeCost`, is
  within the planner's `s0` of the occurrence when the frame has at most as many positions as the
  occurrence has list operators around it (`step_fixed_le_s0`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Ir Lemma.Link.QueryLists

/-- **The planner's cells of an occurrence of `unique l`/`index l`** with a frame at least cover
the local count of `keyed` at the occurrence: the reads of the witnesses (`3 (5 + ops) rdC`, with
`rdC = F + (1 + κ) L`) pay `(3 + κ) L + 2`, the frames of the key places (`keyFrames = F ei κ`) pay
`κ ei`. -/
theorem keyedOcc_le_cells (P : Program) (A : Annotations) (N : Nat) (o : Room.Occ) (l : Expr)
    (hoe : o.e = .unique l ∨ o.e = .index l) (hF : 1 ≤ o.F) :
    keyedOcc P A N o ≤ Room.Occ.cells P A N false o := by
  have hrd : o.rdC P A N false = o.F * 1 + (1 + Room.κ P) * o.L false := by
    unfold Room.Occ.rdC
    rcases hoe with h | h <;> simp [h, Room.rd0, Room.rd1]
  have hkf : o.keyFrames P A N = o.F * ((o.kidW P A N 0).ei * Room.κ P) := by
    unfold Room.Occ.keyFrames
    rcases hoe with h | h <;> simp [h]
  have hW : 15 * o.rdC P A N false ≤
      3 * (5 + o.W.ops.length) * (o.rdC P A N false + o.sa * o.rdW P A N) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have hL : (3 + Room.κ P) * o.L false ≤ 3 * ((1 + Room.κ P) * o.L false) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hE : Room.κ P * (o.kidW P A N 0).ei ≤ o.F * ((o.kidW P A N 0).ei * Room.κ P) := by
    rw [Nat.mul_comm (Room.κ P)]
    exact Nat.le_mul_of_pos_left _ hF
  have h16 : 16 ≤ (16 + o.W.ops.length) * o.F := by
    have := Nat.mul_le_mul (show 16 ≤ 16 + o.W.ops.length by omega) hF
    omega
  unfold keyedOcc
  unfold Room.Occ.cells
  rw [hkf]
  omega

/-- **Coverage at `unique`/`index`**: with the keyed charge `Ck π` within the local count of the
occurrence `o` of `π` (`keyedOcc`), `drAS π` is within the planner's cells of `o`. -/
theorem cover_keyed (w : World) (A : Annotations) (N : Nat) (Cr Cost Dx Ck : Place → Nat)
    (Φ : Ir.Frame) (o : Room.Occ) (x l : Expr) (hx : x = .unique l ∨ x = .index l) (he : o.e = x)
    (hF : 1 ≤ o.F) (hCk : Ck ⟨Φ, x⟩ ≤ keyedOcc w.ctx.prog A N o) :
    drAS w Cr Cost Dx Ck ⟨Φ, x⟩ ≤ Room.Occ.cells w.ctx.prog A N false o := by
  have hc := keyedOcc_le_cells w.ctx.prog A N o l (he ▸ hx) hF
  have hd : drAS w Cr Cost Dx Ck ⟨Φ, x⟩ = Ck ⟨Φ, x⟩ := by
    rcases hx with rfl | rfl <;> rfl
  omega

/-- **The fixed charge of one step is within `s0`**: `16 + shapeCost π` at a place of an
occurrence of `e` in the environment `W`, when the frame of the place has at most `|W.ops|`
positions (the binders of the list operators around the occurrence). -/
theorem step_fixed_le_s0 (W : Room.Env) (π : Place)
    (hpos : π.frame.positions.length ≤ W.ops.length) :
    16 + shapeCost π ≤ Room.s0 W π.expr := by
  obtain ⟨Φ, e⟩ := π
  unfold shapeCost Room.s0
  cases e <;> simp only [Room.shape] at hpos ⊢ <;> omega

/-- The two ways a given pays for search. A bound argument or missing request can
visit one root in addition to its leaves, and the fallback can extend the read union
by one. A supplied search is a chain over distinct demands. -/
inductive GivenCount (w : World) (A : Annotations) (N : Nat) (Cr : Place → Nat) (π : Place)
    (o : Room.Occ) (cap : Nat := Room.Λ w.ctx.prog A N true o.C o.e o.a) : Prop where
  | leaves (nodes : asT w π .pass ≤ cap + 1)
      (demands : asDem w π ≤ o.rdC w.ctx.prog A N false + 1)
      (reads : Cr π ≤ o.rdC w.ctx.prog A N false + 1)
  | chain (nodes : asT w π .pass ≤ asDem w π + 1)
      (demands : asDem w π ≤ o.rdC w.ctx.prog A N false)
      (reads : Cr π ≤ o.rdC w.ctx.prog A N false)

/-- The flat seven-cell step and witness cost give twelve cells per node. The
per-place term pays for the extra root and the two read estimates can each include
one fallback alongside the unit-walk cover. Supplied heap objects have their own charge. -/
theorem cover_given_with_root (w : World) (A : Annotations) (N : Nat) (Cr Cost Dx Ck : Place → Nat)
    (Φ : Ir.Frame) (o : Room.Occ) (l : Nat) (fb : Option Expr) (hF : 1 ≤ o.F) (hCost : Cost ⟨Φ, .given l fb⟩ ≤ 7)
    (hT : asT w ⟨Φ, .given l fb⟩ .pass ≤ Room.Λ w.ctx.prog A N true o.C o.e o.a + 1)
    (hreads : asDem w ⟨Φ, .given l fb⟩ + Cr ⟨Φ, .given l fb⟩ ≤ 2 * o.rdC w.ctx.prog A N false + 2) :
    drAS w Cr Cost Dx Ck ⟨Φ, .given l fb⟩ ≤ Room.Occ.cells w.ctx.prog A N false o := by
  have hd : drAS w Cr Cost Dx Ck ⟨Φ, .given l fb⟩ = asT w ⟨Φ, .given l fb⟩ .pass *
      (Cost ⟨Φ, .given l fb⟩ + 5) + Cr ⟨Φ, .given l fb⟩ + asDem w ⟨Φ, .given l fb⟩ := rfl
  set Λc := Room.Λ w.ctx.prog A N true o.C o.e o.a with hΛ
  set rdc := o.rdC w.ctx.prog A N false with hrdc
  have hTC : asT w ⟨Φ, .given l fb⟩ .pass * (Cost ⟨Φ, .given l fb⟩ + 5) ≤ (Λc + 1) * 12 :=
    Nat.mul_le_mul hT (by omega)
  have hs0 : 28 ≤ Room.s0 o.W o.e := by
    unfold Room.s0; omega
  have hFs : 28 ≤ o.F * Room.s0 o.W o.e := by
    have := Nat.mul_le_mul hF hs0; omega
  have h1 : Λc * 28 ≤ Λc * (o.F * Room.s0 o.W o.e + 4 * o.rcC w.ctx.prog A N false +
      4 * o.R false) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 15 * rdc ≤ 3 * (5 + o.W.ops.length) * (rdc + o.sa * o.rdW w.ctx.prog A N) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have hroot : 16 ≤ (16 + o.W.ops.length) * o.F := by
    have := Nat.mul_le_mul (show 16 ≤ 16 + o.W.ops.length by omega) hF
    omega
  unfold Room.Occ.cells
  rw [hd]
  rw [← hΛ, ← hrdc]
  omega

/-- The per-component bounds imply the aggregate occurrence budget. -/
theorem cover_given (w : World) (A : Annotations) (N : Nat) (Cr Cost Dx Ck : Place → Nat)
    (Φ : Ir.Frame) (o : Room.Occ) (l : Nat) (fb : Option Expr) (hF : 1 ≤ o.F) (hCost : Cost ⟨Φ, .given l fb⟩ ≤ 7)
    (hG : GivenCount w A N Cr ⟨Φ, .given l fb⟩ o) :
    drAS w Cr Cost Dx Ck ⟨Φ, .given l fb⟩ ≤ Room.Occ.cells w.ctx.prog A N false o := by
  cases hG with
  | leaves hT hD hCr =>
    exact cover_given_with_root w A N Cr Cost Dx Ck Φ o l fb hF hCost hT (by omega)
  | chain hT hD hCr =>
    have hTC := Nat.mul_le_mul hT (show Cost ⟨Φ, .given l fb⟩ + 5 ≤ 12 by omega)
    have hunit : 15 * o.rdC w.ctx.prog A N false ≤
        3 * (5 + o.W.ops.length) * (o.rdC w.ctx.prog A N false + o.sa * o.rdW w.ctx.prog A N) :=
      Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    have hroot := Nat.mul_le_mul (show 16 ≤ 16 + o.W.ops.length by omega) hF
    change asT w ⟨Φ, .given l fb⟩ .pass * (Cost ⟨Φ, .given l fb⟩ + 5) +
      Cr ⟨Φ, .given l fb⟩ + asDem w ⟨Φ, .given l fb⟩ ≤ _
    unfold Room.Occ.cells
    omega

end Lemma.Link.QueryAStep
