module
public import Proofs.Heap.Mono
public import Specification.Link.Static

/-! An expression of an extended table of the program at an id of the table is the expression of the
table (`Ctx::new` adds the `sizeOf` nodes); the heap is kept by `Down` (`Proofs/Heap/Parts.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir

/-- An element of a list at an index of a prefix is the element of the prefix. -/
theorem getElem?_of_prefix {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} {x : α}
    (hi : l'[i]? = some x) (hl : i < l.length) : l[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hl] at hi
  exact hi

theorem exprRep_trunc {nodes nodes' : List ir.program.Node} (hext : nodes <+: nodes')
    (hw : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i) :
    ∀ i e, ExprRep nodes' i e → i < nodes.length → ExprRep nodes i e := by
  intro i e h
  refine ExprRep.rec (motive_1 := fun i e _ => i < nodes.length → ExprRep nodes i e)
        (motive_2 := fun a b _ => (∀ x ∈ a, x.expr.val < nodes.length) → ArgsRep nodes a b)
        (motive_3 := fun a b _ => (∀ x ∈ a, x.instance.val < nodes.length) → FactorsRep nodes a b)
        (motive_4 := fun a b _ => (∀ x ∈ a, x.condition.val < nodes.length ∧ x.value.val < nodes.length) → BranchesRep nodes a b)
        (motive_5 := fun a b _ => (∀ x ∈ a, x < nodes.length) → List.Forall₂ (ExprRep nodes) a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros

  all_goals first
    | (have hp := hw _ _ ‹nodes'[_]? = some _›
       have hl := getElem?_of_prefix hext ‹nodes'[_]? = some _› ‹_ < nodes.length›
       simp only [nodeParts, ids, List.mem_map, forall_exists_index, and_imp,
         forall_apply_eq_imp_iff₂, List.mem_flatMap, List.mem_cons, forall_eq_or_imp,
         List.not_mem_nil, IsEmpty.forall_iff, implies_true] at hp
       constructor
       all_goals first
       | assumption
       | (apply_assumption; first | omega | (intro x hx; first | (have := hp x hx; omega) |
           (exact ⟨by have := hp.2 _ x hx (Or.inl rfl); omega, by have := hp.2 _ x hx (Or.inr (Or.inl rfl)); omega⟩) |
           (simp only [ids, List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; first | (have := hp y hy; omega) | (have := hp.2 y hy; omega)))))
    | (constructor; done)
    | (have hb := ‹∀ x, x ∈ _ :: _ → _›
       constructor
       all_goals first
       | assumption
       | (apply_assumption; first | exact hb _ (by simp) | exact (hb _ (by simp)).1 | exact (hb _ (by simp)).2 | exact fun x hx => hb x (List.mem_cons_of_mem _ hx)))

theorem exprRep_nodes_iff {nodes nodes' : List ir.program.Node} (hext : nodes <+: nodes')
    (hw : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i) {i : Nat} {e : Expr}
    (hi : i < nodes.length) : ExprRep nodes' i e ↔ ExprRep nodes i e :=
  ⟨fun h => exprRep_trunc hext hw i e h hi, (exprRep_mono (NodesMono.of_prefix hext)).1 i e⟩

end Lemma.Link.HeapSpec
