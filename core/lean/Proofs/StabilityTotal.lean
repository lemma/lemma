module
public import Proofs.FramesSited
public import Proofs.PlacedLaw

/-! Theorem 7 for every place of the request (`StabilityTotal`): the answers of `total` for an
accepted request and for its extension, also at the places that evaluation does not reach. -/

@[expose] public section

namespace Lemma.Ir

/-- **Theorem 7, stability, for every place of the request** (`StabilityTotal`): under an extension of
the request by keys of members without a fallback, a place of the request that both answers have
keeps its value, and the final sources of its violation stay among those of the new one. -/
theorem stabilityTotal (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry) :
    StabilityTotal c c' A L es es' := by
  intro hS hS' hT hT' hExt
  exact stability_of_sited' c c' A L es es' (framesSited' hS hT.1 hT.placedIn) hS hS' hT.1
    hT.placedIn hT'.1 hExt

/-- **Theorem 7, exact stability, for every place of the request**: under an extension of the
request by keys of members without a fallback, a place of the request that both answers have and
whose first outcome is a value or a violation whose sources are all final has the same outcome in
the second answer. -/
theorem stabilityTotalExact (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry)
    (hS : Setup c A L) (hS' : Setup c' A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hT' : TotalLaw c' (c'.prog.bound A L.rows) es') (hExt : Extends c c') :
    ∀ e ∈ es, ∀ e' ∈ es', e.place = e'.place → e.outcome.AllFinal → e'.outcome = e.outcome :=
  stabilityExact_of_sited' c c' A L es es' (framesSited' hS hT.1 hT.placedIn) hS hS' hT.1
    hT.placedIn hT'.1 hExt

end Lemma.Ir
