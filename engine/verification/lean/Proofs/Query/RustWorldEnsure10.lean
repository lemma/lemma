module
public import Proofs.Query.RustWorldEnsure9
public import Proofs.Query.RustWorldRulesComputeSpec

/-! Part C9b of goal 5, run 16: **`World::ensure` of a place that the run of `query` or `must` asks
for**, with `compute` from `computeStep_R` (RustWorldRulesComputeSpec.lean): the theorems of
RustWorldEnsure9 without the premise `ComputeStep`, whose premises are now the world facts and the
specs of the parts that `compute` runs. The bound at every rank is `compRoom` of the places of
`D` (`QD`, `MD`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.Record
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {A : Annotations} {L : Limits} {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry} {nodes : List ir.program.Node} {ctx : eval.context.Ctx}

end Lemma.Link.QueryWorld
