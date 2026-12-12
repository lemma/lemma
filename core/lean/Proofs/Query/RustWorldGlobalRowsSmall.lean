module
public import Proofs.Query.RustWorldRulesComputeR

/-! Part C9d of goal 5: the premise `RowsGivenSmall` of `compute` (C9b) holds:
`World::rows_given` keeps the heap small (`rows_given_spec_small`: it interns at most the key of
the member, `path_push_small`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir

/-- **`RowsGivenSmall` holds** for the expressions of a well formed program. -/
theorem rowsGivenSmall_holds {nodes : List ir.program.Node} (hwe : WfExprs nodes) (w : World) :
    RowsGivenSmall nodes w :=
  fun _ _ _ _ hn hca hw hreq hp hroom hcs =>
    spec_mono (rows_given_spec_small hwe hn hca hw hreq hp hroom) fun _ h => h.2.2 hcs

end Lemma.Link.QueryWorld
