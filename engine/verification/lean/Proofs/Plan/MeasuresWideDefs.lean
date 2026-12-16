module
public import Proofs.Plan.MeasuresBase

/-! What a `Wide` and a list of them (`WideDim`) stand for
(`engine/src/core/plan/measures.rs`). A `Wide` is a sign and a natural number of any size; a `WideDim` is a
list of a measure and its exponent, sorted by measure, with no exponent zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

/-- The whole number that a `Wide` stands for (its sign is ignored when the magnitude is zero). -/
def wint (w : plan.measures.Wide) : Int :=
  if w.negative then -(Natural.value w.magnitude : Int) else (Natural.value w.magnitude : Int)

/-- The exponent of a measure in a list of measures and exponents (the sum of the entries of the
measure: a sorted list has at most one). -/
def wval (l : List (Usize × plan.measures.Wide)) (m : Nat) : Int :=
  ((l.filter fun p => p.1.val == m).map fun p => wint p.2).sum

/-- The factor expansion can gain up to 63 bits per measure. A narrow
target admits at most `largest` measures. -/
def wideLimbs : Nat := if System.Platform.numBits = 64 then 2 ^ 34 else 2 ^ 22

def Small (B : Nat) : Prop := B < 2 ^ (32 * wideLimbs)

theorem wideLimbs_bounds : 2 ^ 22 ≤ wideLimbs ∧ wideLimbs ≤ 2 ^ 34 ∧
    32 * wideLimbs + 64 < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [wideLimbs, Usize.max, Usize.numBits, UScalarTy.numBits, h]

/-- Space for a merge of two dimensions and all of their exponent limbs. -/
def DimRoom (n : Nat) : Prop := 2 * n < Usize.max ∧ 63 * n + 96 < 32 * wideLimbs

theorem DimRoom.of_small {n : Nat} (h : n ≤ Ir.largest) : DimRoom n := by
  have word : 2 ^ 30 ≤ Usize.max := by scalar_tac
  have := wideLimbs_bounds.1
  unfold Ir.largest at h
  constructor <;> omega

theorem DimRoom.of_wide {n : Nat} (hp : Ir.Platform64) (h : n < Ir.nameLimit) : DimRoom n := by
  have bits : System.Platform.numBits = 64 := hp
  unfold Ir.nameLimit at h
  simp [DimRoom, wideLimbs, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  omega

/-- A well formed `WideDim` of measures below `n`: the measures strictly increase, every exponent has
well formed limbs, is not zero, and has magnitude at most `B`. -/
def WDimOk (n B : Nat) (l : List (Usize × plan.measures.Wide)) : Prop :=
  (l.map (·.1.val)).Pairwise (· < ·) ∧
    ∀ p ∈ l, p.1.val < n ∧ Natural.Wf p.2.magnitude ∧ wint p.2 ≠ 0 ∧ (wint p.2).natAbs ≤ B

end Lemma.Link.Meas
