module
public import Proofs.Query.RustWorldRulesPrem

/-! Part C9d of goal 5: the premise `RecallRSpec` of the rule functions (part C9b), from
`recall_walk`: `Stp` keeps the records of the finished places (`KeepsR`), and an `Ok` is the record
of the place, finished (`FinRec`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- **`RecallRSpec` holds**: `recall_walk`, with `StpR` from `Stp` (whose `keeps` is `KeepsR`). -/
theorem recallRSpec_holds {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) : RecallRSpec nodes w wid g := by
  intro W heap ps T p π hw h hp hroom
  refine spec_mono (recall_walk E hg hK hwe hw h hp hroom) ?_
  rintro q ⟨ps', hS, hmem, hl, hok, herr, -, -⟩
  refine ⟨ps', ⟨hS, hS.keeps.2.1⟩, hmem, hl, fun r hr => ?_, herr⟩
  obtain ⟨a, hra, -, hfin⟩ := hok r hr
  exact ⟨a, hra, hfin⟩

/-- **`RecallFSpec` holds**: `recall_walk`, which also gives that the only place `recall` finishes
is the place itself, and that it keeps the heap small. -/
theorem recallFSpec_holds {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) : RecallFSpec nodes w wid g := by
  intro W heap ps T p π hw h hp hroom
  refine spec_mono (recall_walk E hg hK hwe hw h hp hroom) ?_
  rintro q ⟨ps', hS, hmem, hl, hok, herr, hfin, hcs⟩
  refine ⟨ps', ⟨hS, hS.keeps.2.1⟩, hmem, hl, fun r hr => ?_, herr, hfin, hcs⟩
  obtain ⟨a, hra, -, hfr⟩ := hok r hr
  exact ⟨a, hra, hfr⟩

end Lemma.Link.QueryWorld
