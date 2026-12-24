module
public import Proofs.Query.WidePathsShrink
public import Proofs.Query.SelectedGraph

@[expose] public section

namespace Lemma.Ir

/-- Each guard can retain a path using a different decision, and
different matching rows of the same original wildcard. -/
theorem WidePaths.retain {c : Ctx} {A : Annotations} {π : Place} {guards : List Place}
    {p : Key} {cut : Place → Bool → Bool}
    (correct : ∀ g ∈ π :: guards, ∀ b, cut g b = true ↔
      SourceExclusion c (WideSplit c A g (.decision b)) g (.decision b) (PathSource c A p) π) :
    ((π :: guards).all fun g => !cut g false || !cut g true) = true ↔
      WidePass c A π {g | g ∈ guards} (PathSource c A p) := by
  have mem : ∀ g, g ∈ insert π {g | g ∈ guards} ↔ g ∈ π :: guards := by simp
  simp only [List.all_eq_true,WidePass,mem]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro active
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.exists_bool,← correct g active,
    Bool.not_eq_true]

end Lemma.Ir

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec

/-- Filtering the selected pending givens suffices. The trie is built
directly on the retained patterns and needs no row enumeration. -/
theorem wide_paths_graph_spec (guards : Set Place) {ctx : eval.context.Ctx}
    {heap1 : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed}
    (hcl : ClosedOver c ctx.request.values.val heap ps .Pending (CloseLoop.Visited c π) cl)
    {selected : eval.query.machine.Closed} (kind : selected.closure = .Pending)
    (subset : ∀ g ∈ selected.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, ∀ path, PathRep heap g.instance.val path →
      (g ∈ selected.givens.val ↔ WidePass c c.ann π guards
        (PathSource c c.ann (path ++ [.label g.label.val])))) :
    eval.query.graph.needed_graph heap selected ⦃ r => match r with
      | .Ok g => ∀ k, WidePaths c c.ann π guards k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length selected.givens.val.length ⦄ :=
  selected_graph_spec (fun p => WidePass c c.ann π guards (PathSource c c.ann p))
    hin hwf CloseLoop.visited_pending hcl kind subset retained

end Lemma.Link.QueryContract
