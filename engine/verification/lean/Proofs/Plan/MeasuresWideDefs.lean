module
public import Proofs.Plan.MeasuresBase

/-! Package PM: what a `Wide` and a list of them (`WideDim`) stand for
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

/-- A bound on the magnitude of a whole number that keeps its limbs far below `Usize.max`. -/
def Small (B : Nat) : Prop := B < 2 ^ (2 ^ 39)

/-- A well formed `WideDim` of measures below `n`: the measures strictly increase, every exponent has
well formed limbs, is not zero, and has magnitude at most `B`. -/
def WDimOk (n B : Nat) (l : List (Usize × plan.measures.Wide)) : Prop :=
  (l.map (·.1.val)).Pairwise (· < ·) ∧
    ∀ p ∈ l, p.1.val < n ∧ Natural.Wf p.2.magnitude ∧ wint p.2 ≠ 0 ∧ (wint p.2).natAbs ≤ B

end Lemma.Link.Meas
