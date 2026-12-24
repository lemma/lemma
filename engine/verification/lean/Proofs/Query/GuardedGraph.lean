module
public import Proofs.Query.LabelFree
public import Proofs.Query.SelectedGraph

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec

def keepField (c : Ctx) (π : Place) (guards : Set Place) (k : Key) : Prop :=
  ∀ l, k.getLast? = some (.label l) → LabelPass c c.ann π guards (l,k.tail.isEmpty)

theorem keepField_snoc {c : Ctx} {π : Place} {guards : Set Place} {p : Key} {l : Nat} :
    keepField c π guards (p ++ [.label l]) ↔ LabelPass c c.ann π guards (l,p.isEmpty) := by
  have same : (p ++ [Segment.label l]).tail.isEmpty = p.isEmpty := by cases p <;> simp
  simp [keepField,same]

theorem guarded_fields {c : Ctx} {π : Place} {guards : Set Place} {k : Key} :
    GuardedDemand c c.ann π guards k ↔
      ∃ Φ l, CloseLoop.Visited c π ⟨Φ,.given l none⟩ ∧ Φ.instance.argument l = none ∧
        Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k ∧
        keepField c π guards (Φ.keyOf l) := by
  rw [GuardedDemand,CloseLoop.selected_visited]
  constructor
  · rintro ⟨⟨Φ,l,visit,arg,hit,missing,sited⟩,keep⟩
    refine ⟨Φ,l,visit,arg,hit,missing,sited,keepField_snoc.mpr ?_⟩
    rw [Key.Matches.root_status hit]
    exact keep l (Key.Matches.last_label hit)
  · rintro ⟨Φ,l,visit,arg,hit,missing,sited,keep⟩
    refine ⟨⟨Φ,l,visit,arg,hit,missing,sited⟩,?_⟩
    intro j last
    rw [Key.Matches.last_label hit] at last
    cases last
    rw [← Key.Matches.root_status hit]
    exact keepField_snoc.mp keep

/-- Filtering the selected pending givens suffices. The trie is built
directly on the retained patterns and needs no row enumeration. -/
theorem guarded_graph_spec (guards : Set Place) {ctx : eval.context.Ctx}
    {heap1 : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed}
    (hcl : ClosedOver c ctx.request.values.val heap ps .Pending (CloseLoop.Visited c π) cl)
    {selected : eval.query.machine.Closed} (kind : selected.closure = .Pending)
    (subset : ∀ g ∈ selected.givens.val, g ∈ cl.givens.val)
    (retained : ∀ g ∈ cl.givens.val, g ∈ selected.givens.val ↔
      LabelPass c c.ann π guards (g.label.val,decide (g.instance.val = 0))) :
    eval.query.graph.needed_graph heap selected ⦃ r => match r with
      | .Ok g => ∀ k, GuardedDemand c c.ann π guards k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length selected.givens.val.length ⦄ := by
  simp only [guarded_fields]
  refine selected_graph_spec (keepField c π guards)
    hin hwf CloseLoop.visited_pending hcl kind subset ?_
  intro g mem path rep
  rw [retained g mem, keepField_snoc]
  have zero : PathRep heap 0 [] := .nil hwf.1
  have shape : decide (g.instance.val = 0) = path.isEmpty := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.isEmpty_iff]
    constructor
    · intro eq
      rw [eq] at rep
      exact given_pathRep_functional rep zero
    · intro eq
      subst path
      exact given_pathRep_inj hwf rep zero
  rw [shape]

end Lemma.Link.QueryContract
