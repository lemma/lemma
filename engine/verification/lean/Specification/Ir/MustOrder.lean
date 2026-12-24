module
public import Specification.Ir.InspectionScan

/-! **The keys of `must` at an inspection, as a list.** `RequiredKey` says which keys `must` gives.
At an inspection (`isVeto`, or its negation) this file says in which order: that of the scan of the
memo from the entry of the place down to the first entry. Every waiting entry that is a free `given`
without a fallback adds its key at the end, unless the list holds it (`InspectionScan.met`). -/

@[expose] public section

namespace Lemma.Ir

namespace InspectionScan

open Classical in
/-- The keys that the scan of an inspection has met after the entries `es`, the last entry first,
in the order in which it meets them: a waiting entry that is a leaf adds its key at the end, unless
the list holds it. The state of the scan after the entries is `run`. -/
noncomputable def met (P : Program) (π : Place) : List Entry → List Key
  | [] => []
  | e :: es =>
    if h : e.place ∈ (run P es π).waiting ∧ ∃ k, Leaf e.place k then
      if h.2.choose ∈ met P π es then met P π es else met P π es ++ [h.2.choose]
    else met P π es

end InspectionScan

end Lemma.Ir
