module
public import Proofs.Query.RoomCountMustRoom
public import Proofs.Query.MustEntry

/-! Layer 9 of the room (route B), lc-run-21: **`MustCount` of the run of `must`** (MustEntry,
rd-run-23) from `must_stack_count`: the canonical places of the run (`MDc`) are canonical places of
the table of `must` (`KCanon`) for a class choice of the run, and the projections at the nodes of
the bound have at most the planner's concrete count of instances of their operands
(`MustExtraNodes`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.QueryTop Lemma.Link.QueryMust

variable {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **`MustCount` from the planner's counts**: `Σ_{π ∈ MDc} (1 + nd π) ≤ Dc + Cm * rrSum`. -/
theorem mustCount_of (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a)
    (hX : MustExtraNodes c A L ch e.place rec)
    (hsub : ∀ π ∈ MDc hS hT he, π ∈ KCanon .must (c.accepting A L) ch e.place rec) :
    MustCount hS hT he :=
  must_stack_count hS hT he hch hrep hX _ hsub

end Lemma.Link.RoomCount
