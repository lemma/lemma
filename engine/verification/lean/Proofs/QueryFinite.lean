module
public import Proofs.QueryFiniteWorlds
public import Proofs.QueryFiniteNeeded

/-! Part Fin: the reach, `needed` and `known` of a place of an answer are finitely many patterns of
keys (`Key.Matches`), and the worlds it is followed in are finite from it (`QueryFiniteWorlds`). -/

@[expose] public section

namespace Lemma.Ir

namespace QueryFinite

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

theorem needed_pattern (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : ∃ P : Finset Key, ∀ k, Needed c A L e.place k ↔ ∃ p ∈ P, Key.Matches p k :=
  QueryFiniteNeeded.needed_pattern_of_reach hS hT he (reach_finite hS hT he)

end QueryFinite

end Lemma.Ir
