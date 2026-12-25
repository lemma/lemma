module
public import Proofs.Query.StableAcceptance
public import Proofs.Query.StableWideCost

/-! The previous widening allowance covers viability, including at a pending root.
The earlier separate-world estimate is retained for comparison. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QueryContract Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

/-- What the rounds of `World::ensure` add together in the world `w`: for each place the three steps that
compute its record, for each path of the request that it meets its rows, and for each place that a rule
asks for a run of the rule. -/
noncomputable def roundsCost (c : Ctx) (w : World) (S : Start) : Nat :=
  previousRounds (capsOf c w S) c.prog.mostParts c.requestPaths c.valueCost (w.places c.ann S) (w.runs c.ann S)
    (w.width c.ann S) (w.cost c.ann S) (w.asks c.ann S)

/-- The widening traversal, parameterized by the pending call. -/
noncomputable def traversalCost (c : Ctx) (π : Place) (pending : Nat) (rounds : Nat := roundsCost c (c.widening c.ann) π.frame.start) : Nat :=
  let w := c.widening c.ann
  let S := π.frame.start
  let P := w.places c.ann S
  let U := c.prog.unitWork c.ann
  let D := c.prog.definitions.length
  let E := c.prog.memberCount + c.prog.applicationCount c.ann
  1 + rounds + P * (1 + walkAdds (capsOf c w S) U) + c.prog.memberCount * readsAdds (capsOf c w S) U +
    pending + closeAdds P +
    (P + D + 3 * E * (D + 1) + E + 2 + c.valueCost + U)

/-- The two ordinary closures, before selecting viable pending roots. -/
noncomputable def wideningCost (c : Ctx) (π : Place) : Nat :=
  traversalCost c π (closeAdds ((c.widening c.ann).places c.ann π.frame.start))

noncomputable def acceptingPendingCost (c : Ctx) (π : Place) (P : Nat) : Nat :=
  1 + if MayBePresent (c.widening c.ann) π then selectionCharge c π P + P * 2 else 0

/-- The pending call uses only its initial ID when the root cannot be pending. -/
noncomputable def acceptingQueryCost (c : Ctx) (π : Place) : Nat :=
  traversalCost c π (acceptingPendingCost c π ((c.widening c.ann).places c.ann π.frame.start))

theorem queryCost_settled {c : Ctx} {π : Place}
    (h : ¬ MayBePresent (c.widening c.ann) π) :
    acceptingQueryCost c π + (c.widening c.ann).places c.ann π.frame.start * 2 = wideningCost c π := by
  simp only [acceptingQueryCost,wideningCost,traversalCost,acceptingPendingCost,ite_eq_right h,closeAdds]
  omega

/-- The two worlds have independent place counts. Each has one initial
way, and only the smaller reserve can be used in both phases. -/
noncomputable def sharedReserve (c : Ctx) (π : Place) : Nat :=
  selectionReserve c π ((c.widening c.ann).places c.ann π.frame.start)

theorem sharedReserve_lt (c : Ctx) (π : Place) : sharedReserve c π < requiredCost c π := by
  have one : 1 ≤ requiredEnsureCost c π.frame.start := by
    unfold requiredEnsureCost weightedEnsureLen RetryMode.ensure ensureLen
    exact le_min (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have paid := Nat.mul_le_mul_left ((c.possible c.ann).places c.ann π.frame.start) one
  rw [Nat.mul_one] at paid
  unfold sharedReserve selectionReserve requiredCost requiredAdds
  dsimp only
  omega

theorem queryCost_pending {c : Ctx} {π : Place}
    (h : MayBePresent (c.widening c.ann) π) :
    acceptingQueryCost c π + sharedReserve c π = wideningCost c π + requiredCost c π := by
  have lt := sharedReserve_lt c π
  unfold sharedReserve at lt ⊢
  simp only [acceptingQueryCost,wideningCost,traversalCost,acceptingPendingCost,ite_eq_left h,closeAdds,selectionCharge]
  omega

/-- Exactly when the two ordinary closure allowances suffice for this bound. -/
theorem queryCost_le_widening_iff (c : Ctx) (π : Place) :
    acceptingQueryCost c π ≤ wideningCost c π ↔ ¬ MayBePresent (c.widening c.ann) π := by
  constructor
  · intro le present
    have := sharedReserve_lt c π
    have eq := queryCost_pending present
    omega
  · intro settled
    exact Nat.le.intro (queryCost_settled settled)

/-- A pending root can share the two worlds' place and way allowances.
A settled root saves both visits charged for each pending place. -/
theorem query_room64_iff (c : Ctx) (π : Place) :
    64 * (totalWork c + acceptingQueryCost c π) < 2 ^ 64 ↔
      if MayBePresent (c.widening c.ann) π then
        64 * (totalWork c + wideningCost c π + requiredCost c π) <
          2 ^ 64 + 64 * sharedReserve c π
      else
        64 * (totalWork c + wideningCost c π) <
          2 ^ 64 + 64 * ((c.widening c.ann).places c.ann π.frame.start * 2) := by
  split
  · rename_i h
    have := queryCost_pending h
    omega
  · rename_i h
    rw [← queryCost_settled h]
    omega

/-- The initial id of a nonempty traversal costs at most one place. -/
def selectionCost (P i : Nat) := P + 3 * P * visitAllowance i

theorem viability_le_selection {P i : Nat} (one : 1 ≤ P) :
    viabilityAllowance P i ≤ selectionCost P i :=
  Nat.add_le_add_right one _

noncomputable def pendingCost (c : Ctx) (π : Place) (P i : Nat) : Nat :=
  1 + if MayBePresent (c.widening c.ann) π then selectionCost P i + P * 2 else 0

/-- Each retry pays for the lookup instances of its own consumer. -/
noncomputable def queryRound (c : Ctx) (S : Start) : Nat :=
  let w := c.widening c.ann
  let C := capsOf c w S
  let P := w.places c.ann S
  min (weightedRoundAdds w c.ann S C c.prog.mostParts c.requestPaths c.valueCost P
        (w.runs c.ann S) (w.width c.ann S) (w.cost c.ann S))
    (roundAdds C c.prog.mostParts c.requestPaths c.valueCost P (w.runs c.ann S)
      (w.width c.ann S) (w.cost c.ann S) (w.asks c.ann S))

theorem queryRound_countable {c : Ctx} {S : Start}
    (counted : Countable (c.widening c.ann) c.ann S) :
    let w := c.widening c.ann
    queryRound c S = weightedRoundAdds w c.ann S (capsOf c w S) c.prog.mostParts
      c.requestPaths c.valueCost (w.places c.ann S) (w.runs c.ann S)
      (w.width c.ann S) (w.cost c.ann S) := by
  refine min_eq_left ?_
  rw [weightedRound_excess (bounds counted) (capsOf_caps (c := c))]
  exact Nat.le_add_right _ _

noncomputable def queryCost (c : Ctx) (π : Place) : Nat :=
  let w := c.widening c.ann
  let S := π.frame.start
  let C := capsOf c w S
  let P := w.places c.ann S
  traversalCost c π (pendingCost c π P C.insts) (queryRound c S)

theorem queryCost_le_widening (c : Ctx) (π : Place) : queryCost c π ≤ wideningCost c π := by
  simp only [queryCost,queryRound,wideningCost,traversalCost,roundsCost,previousRounds_eq,
    closeAdds,pendingCost,selectionCost,visitAllowance]
  set i := (capsOf c (c.widening c.ann) π.frame.start).insts
  set P := (c.widening c.ann).places c.ann π.frame.start
  rw [show 2 * i + 3 = 2 * i + 2 + 1 from rfl, Nat.mul_add (3*P) (2 * i + 2) 1, Nat.mul_one]
  split <;> omega

/-- A widening traversal pays once for the retries of each made place.
A lookup limited to n instances saves the cost of the other instances
at every retry, even if all other places need their full allowance. -/
theorem queryCost_saving {c : Ctx} {π ρ : Place} {n : Nat}
    (counted : Countable (c.widening c.ann) c.ann π.frame.start)
    (made : MadeP (c.widening c.ann) c.ann π.frame.start ρ)
    (cap : askedInstances (c.widening c.ann) c.ann π.frame.start ρ ≤ n) :
    let w := c.widening c.ann
    let S := π.frame.start
    let C := capsOf c w S
    queryCost c π + (w.asked c.ann S ρ).ncard * ((C.insts - n) * (2 + 7 * C.len * C.keys)) ≤
      wideningCost c π := by
  have saving := weightedRound_saving (e := c.prog.mostParts) (q := c.requestPaths)
    (t := c.valueCost) (bounds counted) (capsOf_caps (c := c)) made cap
  simp only [queryCost,queryRound_countable counted,wideningCost,traversalCost,roundsCost,
    previousRounds_eq,closeAdds,pendingCost,selectionCost,visitAllowance]
  set i := (capsOf c (c.widening c.ann) π.frame.start).insts
  set P := (c.widening c.ann).places c.ann π.frame.start
  rw [show 2 * i + 3 = 2 * i + 2 + 1 from rfl, Nat.mul_add (3*P) (2 * i + 2) 1, Nat.mul_one]
  split <;> omega

theorem queryCost_le_accepting (c : Ctx) (π : Place) :
    queryCost c π ≤ acceptingQueryCost c π := by
  by_cases present : MayBePresent (c.widening c.ann) π
  · have := queryCost_pending present
    have := sharedReserve_lt c π
    have := queryCost_le_widening c π
    omega
  · simp only [queryCost,queryRound,acceptingQueryCost,traversalCost,roundsCost,previousRounds_eq,
      acceptingPendingCost,pendingCost,ite_eq_right present]
    omega

theorem query_room64_of_widening {c : Ctx} {π : Place}
    (room : 64 * (totalWork c + wideningCost c π) < 2 ^ 64) :
    64 * (totalWork c + queryCost c π) < 2 ^ 64 := by
  have := queryCost_le_widening c π
  omega

/-- Reducing the per-step charge also tightens the accepting solver's bound.
The previous bound remains sufficient. -/
noncomputable def previousRequiredCost (c : Ctx) (π : Place) : Nat :=
  let w := c.possible c.ann
  let S := π.frame.start
  let P := w.places c.ann S
  let C := capsOf (RequiredLoop.bare c) w S
  let rounds := previousRounds C c.prog.mostParts (RequiredLoop.bare c).requestPaths 0 P (w.runs c.ann S)
    (w.width c.ann S) (w.cost c.ann S) (w.asks c.ann S)
  1 + P * (1 + (1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) * rounds) +
    requiredAdds P (2 + 2 * c.prog.mostParts) (w.forms c.ann S)

theorem requiredCost_le_previous (c : Ctx) (π : Place) :
    requiredCost c π ≤ previousRequiredCost c π := by
  simp only [requiredCost,requiredEnsureCost,previousRequiredCost,previousRounds_eq]
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (le_trans (min_le_right _ _) ?_)) _) _
  unfold ensureLen
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  omega

/-- Even one rule using fewer instances reduces the accepting allowance
on every round of every ensure call. For a lookup, `askedInstances_lookup`
supplies the cap from just the matching rows and the other operands. -/
theorem requiredCost_saving {c : Ctx} {π ρ : Place} {n : Nat}
    (counted : Countable (c.possible c.ann) c.ann π.frame.start)
    (made : MadeP (c.possible c.ann) c.ann π.frame.start ρ)
    (cap : askedInstances (c.possible c.ann) c.ann π.frame.start ρ ≤ n) :
    let w := c.possible c.ann
    let S := π.frame.start
    let P := w.places c.ann S
    let C := capsOf (RequiredLoop.bare c) w S
    requiredCost c π + P * ((1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) *
      ((w.asked c.ann S ρ).ncard * ((C.insts - n) * (2 + 7 * C.len * C.keys)))) ≤
        previousRequiredCost c π := by
  simp only [requiredCost, requiredEnsureCost_countable counted, previousRequiredCost, previousRounds_eq]
  rw [Nat.add_right_comm _ (requiredAdds ..) _, Nat.add_assoc 1 (_ * weightedEnsureLen ..) _,
    ← Nat.mul_add]
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) _
  refine le_trans (weightedEnsure_saving (bounds counted) (capsOf_caps (c := RequiredLoop.bare c)) made cap) ?_
  unfold ensureLen
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  omega

end Lemma.Size
