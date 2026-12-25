module
public import Proofs.QueryFiniteWorlds
public import Proofs.QueryFiniteDemand

/-! The reach, `open` and `known` of a place of an answer are finitely many patterns of
keys (`Key.Matches`), and the worlds it is followed in are finite from it (`QueryFiniteWorlds`). -/

@[expose] public section

namespace Lemma.Ir

namespace QueryFinite

variable {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}

theorem demand_pattern (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) : ∃ P : Finset Key, ∀ k, SourceDemand c A e.place k ↔ ∃ p ∈ P, Key.Matches p k :=
  QueryFiniteDemand.demand_pattern_of_reach hS hT he (reach_finite hS hT he)

end QueryFinite

end Lemma.Ir
