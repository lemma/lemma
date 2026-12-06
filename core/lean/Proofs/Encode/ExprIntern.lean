module
public import Proofs.Encode.ExprInj
public import Proofs.Encode.New
public import Proofs.Heap.Nodes

/-! `Exprs::intern` of a node whose parts are earlier ids and whose number is valid keeps the table
well formed (`WfExprs`), and the id it gives stands for what the node stands for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The expression that a node stands for depends on the node and on its parts only. -/
theorem exprRep_swap (N : List ir.program.Node) {i j : Nat} (hij : N[j]? = N[i]?) :
    ∀ e, ExprRep N i e → ExprRep N j e := by
  intro e h
  cases h <;> (constructor <;> first | assumption | (rwa [hij]))

/-- A table that is well formed from its parts: the parts of a node are earlier, its numbers are valid
and no two nodes are equal. -/
theorem wfExprs_of_distinct {N : List ir.program.Node}
    (hp : ∀ (i : Nat) (n : ir.program.Node), N[i]? = some n → ∀ j ∈ nodeParts n, j < i)
    (hv : ∀ (i : Nat) (n : ir.program.Node), N[i]? = some n → NodeValid n)
    (hd : DistinctNodes N) : WfExprs N :=
  ⟨hp, fun i j e h1 h2 => exprRep_inj N hd i e h1 j h2, hv⟩

/-- The table with the node added at the end, as the table that `intern` makes. -/
theorem exprs_intern_wf (E : ir.program.Exprs) (node : ir.program.Node)
    (hw : WfExprs E.nodes.val) (hd : DistinctNodes E.nodes.val) (hn : NodeValid node)
    (hparts : ∀ j ∈ nodeParts node, j < E.nodes.val.length)
    (hx : ExprsIndexAgrees E) (hcap : E.nodes.val.length + 2 ≤ Usize.max) :
    ir.program.Exprs.intern E node ⦃ r =>
      InternSays E node r ∧ WfExprs r.2.nodes.val ∧ DistinctNodes r.2.nodes.val ∧
      r.1.val < r.2.nodes.val.length ∧ r.2.nodes.val[r.1.val]? = some node ∧
      ∀ e, ExprRep (E.nodes.val ++ [node]) E.nodes.val.length e → ExprRep r.2.nodes.val r.1.val e ⦄ := by
  have hE : ∀ n ∈ E.nodes.val, NodeValid n := fun n hn' => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn'
    exact hw.2.2 i n hi
  apply spec_mono (exprs_intern_spec E node hE hn hx (fun i j hi hj => hd i j node hi hj) hcap)
  intro r hr0
  have hr : InternSays E node r := hr0
  have hdist := InternSays.distinct hr hd
  refine ⟨hr, ?_, hdist, ?_, ?_, ?_⟩
  · apply wfExprs_of_distinct _ _ hdist
    · intro i n hi
      rcases hr.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hi; exact hw.1 i n hi
      · rw [h1] at hi
        by_cases hl : i < E.nodes.val.length
        · rw [List.getElem?_append_left hl] at hi; exact hw.1 i n hi
        · have : i = E.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1
            simp at this; omega
          subst this
          simp at hi; subst hi
          exact hparts
    · intro i n hi
      exact (InternSays.valid hr hE hn) n (List.mem_of_getElem? hi)
  · rcases hr.1 with ⟨h1, h2, -⟩ | ⟨h1, h2, _⟩
    · rw [h1]; exact (List.getElem?_eq_some_iff.mp h2).1
    · rw [h1]; simp [h2]
  · rcases hr.1 with ⟨h1, h2, -⟩ | ⟨h1, h2, _⟩
    · rw [h1]; exact h2
    · rw [h1, h2]; simp
  · intro e he
    rcases hr.1 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h1]
      have hL : (E.nodes.val ++ [node])[E.nodes.val.length]? = some node := by simp
      have hI : (E.nodes.val ++ [node])[r.1.val]? = some node := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        rw [List.getElem?_append_left this]; exact h2
      have hw' : ∀ (i : Nat) (n : ir.program.Node), (E.nodes.val ++ [node])[i]? = some n →
          ∀ j ∈ nodeParts n, j < i := by
        intro i n hi
        by_cases hl : i < E.nodes.val.length
        · rw [List.getElem?_append_left hl] at hi; exact hw.1 i n hi
        · have : i = E.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1
            simp at this; omega
          subst this
          simp at hi; subst hi
          exact hparts
      have hsw := exprRep_swap (E.nodes.val ++ [node]) (i := E.nodes.val.length) (j := r.1.val)
        (by rw [hI, hL]) e he
      exact HeapSpec.exprRep_trunc (List.prefix_append _ _) hw' _ e hsw
        ((List.getElem?_eq_some_iff.mp h2).1)
    · rw [h1, h2]; exact he

end Lemma.Link.Encode
