module
public import Proofs.Veto.WideSchedule
public import Proofs.Query.WidePathsGraph

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs

namespace Lemma.Ir.WideSchedule

open Lemma.Link Lemma.Link.QueryContract Lemma.Link.HeapSpec
open Execution.Conditions ScalarSchedule PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {π : Place} {d : Region c} {guards : List Place}
  {ids : Indices}

theorem scan_cover (law : TotalLaw c es) (scan : Execution.Conditions.Selected d es ids)
    (mapped : Row (es.map Entry.place) ids.val guards) : Covers d es π {g | g ∈ guards} := by
  obtain ⟨v,log,rfl,recorded,auth,tracks⟩ := scan
  exact covers_terminal law (auth.schedule law recorded tracks mapped).2.2.1

/-- Each cut reads a single pattern of the original selected closure.
The trie spells the result of unrestricted guard selection. -/
theorem graph {ctx : eval.context.Ctx} {initial heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {root : eval.outcome.Place} {ps : List Place}
    {cl out : eval.query.machine.Closed} {cut : Key → Place → Bool → Bool}
    (input : QueryInputs ctx initial c memo es root π)
    (wf : WfHeap ctx.program.exprs.nodes.val heap)
    (closed : ClosedOver c ctx.request.values.val heap ps .Pending (CloseLoop.Visited c π) cl)
    (inside : d.active π) (scan : Execution.Conditions.Selected d es ids)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (correct : ∀ p, ∀ g ∈ π :: guards, ∀ b, cut p g b = true ↔
      SourceExclusion c (WideSplit c c.ann g (.decision b)) g (.decision b)
        (PathSource c c.ann p) π)
    (kind : out.closure = .Pending)
    (subset : ∀ g ∈ out.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ out.givens.val ↔ ((π :: guards).all fun guard =>
        !cut (path ++ [.label g.label.val]) guard false ||
        !cut (path ++ [.label g.label.val]) guard true) = true)) :
    eval.query.graph.needed_graph heap out ⦃ r => match r with
      | .Ok g => ∀ k, WidePaths c c.ann π Set.univ k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length out.givens.val.length ⦄ :=
  wide_paths_graph_spec Set.univ input wf closed kind subset (fun g hg path rep =>
    ((retained g hg path rep).trans (WidePaths.retain (correct _))).trans
      (pass input.total inside input.entry (scan_cover input.total scan mapped)))

end Lemma.Ir.WideSchedule
