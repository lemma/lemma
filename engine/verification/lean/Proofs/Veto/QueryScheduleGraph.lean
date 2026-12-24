module
public import Proofs.Veto.QueryScheduleScan

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs

namespace Lemma.Ir.QuerySchedule

open Lemma.Link Lemma.Link.QueryContract Lemma.Link.HeapSpec
open Execution.Conditions ScalarSchedule PatternWitness PatternWitness.Work

variable {c t : Ctx} {es ts : List Entry} {π : Place} {d : Region c} {guards : List Place}

/-- Apply the trie correspondence to a closure filtered by the scheduled
worklist. Duplicate places with the same path have one selection criterion. -/
theorem graph [DecidableEq Place] {ctx : eval.context.Ctx} {initial heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {root : eval.outcome.Place} {ps : List Place}
    {cl out : eval.query.machine.Closed} {facts : Facts}
    (input : QueryInputs ctx initial c memo es root π)
    (wf : WfHeap ctx.program.exprs.nodes.val heap)
    (closed : ClosedRep c ctx.request.values.val heap ps .Pending π cl)
    (inside : d.active π) (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards)
    (localFacts : ∀ p, LocalFacts d es c.ann (π :: guards) p facts)
    (kind : out.closure = .Pending)
    (subset : ∀ g ∈ out.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ out.givens.val ↔ select facts c.prog (es.map Entry.place) guards π
        (path ++ [.label g.label.val]) = true)) :
    eval.query.graph.needed_graph heap out ⦃ r => match r with
      | .Ok g => ∀ k, PathDemand c c.ann π Set.univ k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length out.givens.val.length ⦄ :=
  selected_graph_spec (PathActive c c.ann π Set.univ) input wf (visited := Pending (c.widening c.ann) π)
    (fun h => h) closed kind subset (fun g hg path rep => (retained g hg path rep).trans
      (select_complete input.setup input.total inside input.entry (localFacts _) cover))

/-- The later request need not have the same guards, or even run a scan.
Agreement on paths of the earlier graph and its known inputs preserves
the value or its absence. -/
theorem irrelevance {A : Annotations} {e f : Entry} {out : KeyGraph} {chosen : Set Place}
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (answer : ∀ k, PathDemand c A e.place chosen k ↔ out.Spells k)
    (agree : ∀ k, out.Spells k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? :=
  PathDemand.irrelevance (guards := chosen) setup valid law total hp hd ha entry other eq
    (fun k need => agree k (need.imp_left (answer k).mp))

end Lemma.Ir.QuerySchedule
