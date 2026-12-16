module
public import Proofs.Plan.MeasuresDimReach

/-! `Program.dimFuel` at a measure, and the shapes of the lists of `dim_wide`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem dimFuel_none (P : Program) (k m : Nat) (h : P.measures[m]? = none) : P.dimFuel k m = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [Program.dimFuel, h]

theorem dimFuel_own (P : Program) (k m : Nat) (h : P.measures[m]? = some .own) :
    P.dimFuel (k + 1) m = Finsupp.single m 1 := by
  simp [Program.dimFuel, h]

theorem dimFuel_derived (P : Program) (k m : Nat) (fs : List (Nat × Int))
    (h : P.measures[m]? = some (.derived fs)) :
    P.dimFuel (k + 1) m = (fs.map fun f => f.2 • P.dimFuel k f.1).sum := by
  simp [Program.dimFuel, h]

theorem list_sum_apply {α : Type} (l : List α) (g : α → Dimension) (m : Nat) :
    ((l.map g).sum : Dimension) m = (l.map fun a => g a m).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- The sum of the first `j` terms of a derived measure of fuel `k + 1`, at the measure `m`. -/
noncomputable def dsum (P : Program) (k : Nat) (fs : List (Nat × Int)) (j : Nat) (m : Nat) : Int :=
  ((fs.take j).map fun f => f.2 * P.dimFuel k f.1 m).sum

theorem dsum_full (P : Program) (k m : Nat) (fs : List (Nat × Int)) (x : Nat)
    (h : P.measures[x]? = some (.derived fs)) :
    P.dimFuel (k + 1) x m = dsum P k fs fs.length m := by
  rw [dimFuel_derived P k x fs h, list_sum_apply]
  simp [dsum]

theorem dsum_succ (P : Program) (k : Nat) (fs : List (Nat × Int)) (j : Nat) (y : Nat × Int)
    (hy : fs[j]? = some y) (m : Nat) :
    dsum P k fs (j + 1) m = dsum P k fs j m + y.2 * P.dimFuel k y.1 m := by
  unfold dsum
  rw [List.take_add_one, hy]
  simp

theorem WDimOk.mono {n B B' : Nat} {l : List (Usize × plan.measures.Wide)} (h : WDimOk n B l)
    (hb : B ≤ B') : WDimOk n B' l :=
  ⟨h.1, fun p hp => by
    obtain ⟨a, b, c, d⟩ := h.2 p hp
    exact ⟨a, b, c, d.trans hb⟩⟩

theorem small_of_le {B e : Nat} (h : B ≤ 2 ^ e) (he : e < 32 * wideLimbs) : Small B := by
  have h2 : 2 ^ e < 2 ^ (32 * wideLimbs) := pow_lt_pow_right₀ (by decide) he
  exact Nat.lt_of_le_of_lt h h2

/-- The lists of the dimensions of the measures `ids` with fuel `k`. -/
def CurOk (P : Program) (n k : Nat) (ids : List Usize)
    (cur : List (alloc.vec.Vec (Usize × plan.measures.Wide))) : Prop :=
  cur.length = ids.length ∧ ∀ (i : Nat) (x : Usize) (v : alloc.vec.Vec (Usize × plan.measures.Wide)),
    ids[i]? = some x → cur[i]? = some v →
      WDimOk n (2 ^ (63 * k)) v.val ∧ ∀ m, wval v.val m = P.dimFuel k x.val m

end Lemma.Link.Meas
