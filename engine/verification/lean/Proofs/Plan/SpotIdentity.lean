module
public import Proofs.Plan.ReportsBounds
public import Mathlib.Data.List.Forall2

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

/-- Member index capacity cannot affect the order or representation of report locations. -/
theorem same_spots {xs ys : alloc.vec.Vec plan.reports.Spot} {spots : List Spot}
    (left : List.Forall₂ SpotRep xs.val spots) (right : List.Forall₂ SpotRep ys.val spots) :
    xs = ys := by
  apply alloc.vec.Vec.ext
  refine List.left_unique_forall₂' ?_ left right
  intro x y s hx hy
  cases s <;> cases x <;> cases y <;> simp only [SpotRep,NatRep] at hx hy <;>
    first | rfl | (congr 1 <;> scalar_tac)

end Lemma.Link
