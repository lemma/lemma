module
public import Proofs.Heap.Mono
public import Specification.Link.Static

/-! The table of the program extended (`Ctx::new` adds the `sizeOf` nodes) keeps what the heap stands for. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir

theorem prefix_getElem? {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} {x : α}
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
       have hl := prefix_getElem? hext ‹nodes'[_]? = some _› ‹_ < nodes.length›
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

theorem heapRep_trunc {nodes nodes' : List ir.program.Node} {cells : List eval.heap.Cell}
    (hext : nodes <+: nodes') (hw : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i)
    (hr : ∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → CellInRange nodes.length c) :
    (∀ i v, ValueRep nodes' cells i v → ValueRep nodes cells i v) ∧
    (∀ i v, ThunkRep nodes' cells i v → ThunkRep nodes cells i v) ∧
    (∀ i v, InstanceRep nodes' cells i v → InstanceRep nodes cells i v) ∧
    (∀ i v, FrameRep nodes' cells i v → FrameRep nodes cells i v) := by
  refine ⟨fun i v h => ?_, fun i v h => ?_, fun i v h => ?_, fun i v h => ?_⟩
  · refine ValueRep.rec (motive_1 := fun i v _ => ValueRep nodes cells i v)
        (motive_2 := fun i v _ => ThunkRep nodes cells i v)
        (motive_3 := fun i v _ => InstanceRep nodes cells i v)
        (motive_4 := fun i v _ => FrameRep nodes cells i v)
        (motive_5 := fun a b _ => InstArgsRep nodes cells a b)
        (motive_6 := fun a b _ => (∀ x ∈ a, x.operator.val < nodes.length) → BindsRep nodes cells a b)
        (motive_7 := fun a b _ => RowsRep nodes cells a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cells) a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cells) a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> (first
        | (constructor; done)
        | (constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _›
                 (by have := hr _ _ ‹cells[_]? = some _›; simpa [CellInRange] using this)
             | (apply_assumption
                have := hr _ _ ‹cells[_]? = some _›
                simpa [CellInRange] using this)
             | (apply_assumption))
        | (have hb := ‹∀ x, x ∈ _ :: _ → _›
           constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _› (hb _ (by simp))
             | (apply_assumption; exact fun x hx => hb x (List.mem_cons_of_mem _ hx))))
  · refine ThunkRep.rec (motive_1 := fun i v _ => ValueRep nodes cells i v)
        (motive_2 := fun i v _ => ThunkRep nodes cells i v)
        (motive_3 := fun i v _ => InstanceRep nodes cells i v)
        (motive_4 := fun i v _ => FrameRep nodes cells i v)
        (motive_5 := fun a b _ => InstArgsRep nodes cells a b)
        (motive_6 := fun a b _ => (∀ x ∈ a, x.operator.val < nodes.length) → BindsRep nodes cells a b)
        (motive_7 := fun a b _ => RowsRep nodes cells a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cells) a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cells) a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> (first
        | (constructor; done)
        | (constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _›
                 (by have := hr _ _ ‹cells[_]? = some _›; simpa [CellInRange] using this)
             | (apply_assumption
                have := hr _ _ ‹cells[_]? = some _›
                simpa [CellInRange] using this)
             | (apply_assumption))
        | (have hb := ‹∀ x, x ∈ _ :: _ → _›
           constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _› (hb _ (by simp))
             | (apply_assumption; exact fun x hx => hb x (List.mem_cons_of_mem _ hx))))
  · refine InstanceRep.rec (motive_1 := fun i v _ => ValueRep nodes cells i v)
        (motive_2 := fun i v _ => ThunkRep nodes cells i v)
        (motive_3 := fun i v _ => InstanceRep nodes cells i v)
        (motive_4 := fun i v _ => FrameRep nodes cells i v)
        (motive_5 := fun a b _ => InstArgsRep nodes cells a b)
        (motive_6 := fun a b _ => (∀ x ∈ a, x.operator.val < nodes.length) → BindsRep nodes cells a b)
        (motive_7 := fun a b _ => RowsRep nodes cells a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cells) a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cells) a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> (first
        | (constructor; done)
        | (constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _›
                 (by have := hr _ _ ‹cells[_]? = some _›; simpa [CellInRange] using this)
             | (apply_assumption
                have := hr _ _ ‹cells[_]? = some _›
                simpa [CellInRange] using this)
             | (apply_assumption))
        | (have hb := ‹∀ x, x ∈ _ :: _ → _›
           constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _› (hb _ (by simp))
             | (apply_assumption; exact fun x hx => hb x (List.mem_cons_of_mem _ hx))))
  · refine FrameRep.rec (motive_1 := fun i v _ => ValueRep nodes cells i v)
        (motive_2 := fun i v _ => ThunkRep nodes cells i v)
        (motive_3 := fun i v _ => InstanceRep nodes cells i v)
        (motive_4 := fun i v _ => FrameRep nodes cells i v)
        (motive_5 := fun a b _ => InstArgsRep nodes cells a b)
        (motive_6 := fun a b _ => (∀ x ∈ a, x.operator.val < nodes.length) → BindsRep nodes cells a b)
        (motive_7 := fun a b _ => RowsRep nodes cells a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cells) a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cells) a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;> (first
        | (constructor; done)
        | (constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _›
                 (by have := hr _ _ ‹cells[_]? = some _›; simpa [CellInRange] using this)
             | (apply_assumption
                have := hr _ _ ‹cells[_]? = some _›
                simpa [CellInRange] using this)
             | (apply_assumption))
        | (have hb := ‹∀ x, x ∈ _ :: _ → _›
           constructor
           all_goals first
             | assumption
             | exact exprRep_trunc hext hw _ _ ‹ExprRep nodes' _ _› (hb _ (by simp))
             | (apply_assumption; exact fun x hx => hb x (List.mem_cons_of_mem _ hx))))

theorem enclosings_trunc {nodes nodes' : List ir.program.Node} (hext : nodes <+: nodes')
    (hw : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i) :
    ∀ (l : List eval.heap.Enclosing) (bl : List (Expr × Nat)),
      (∀ e ∈ l, e.operator.val < nodes.length) →
      List.Forall₂ (EnclosingRep nodes') l bl → List.Forall₂ (EnclosingRep nodes) l bl := by
  intro l bl hc hb
  induction hb with
  | nil => exact .nil
  | cons hab _ ih =>
    refine .cons ⟨?_, hab.2⟩ (ih fun e he => hc e (List.mem_cons_of_mem _ he))
    exact exprRep_trunc hext hw _ _ hab.1 (hc _ (List.mem_cons_self))

theorem subjectRep_nodes_iff {nodes nodes' : List ir.program.Node} {cells : List eval.heap.Cell}
    (hext : nodes <+: nodes') (hw : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i)
    (hr : ∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → CellInRange nodes.length c)
    {i : Nat} {s : Subject} : SubjectRep nodes' cells i s ↔ SubjectRep nodes cells i s := by
  constructor
  · intro h
    cases h with
    | mk h0 hp hm hb =>
      have hc := hr _ _ h0
      simp only [CellInRange] at hc
      exact .mk h0 hp hm (enclosings_trunc hext hw _ _ hc hb)
  · exact subjectRep_mono (NodesMono.of_prefix hext) (CellsMono.of_prefix (List.prefix_refl _))

theorem reqRep_trunc {nodes nodes' : List ir.program.Node} {cells : List eval.heap.Cell}
    (hv : ∀ i v, ValueRep nodes' cells i v → ValueRep nodes cells i v) {r : eval.heap.Req}
    {q : Requirement} (h : ReqRep nodes' cells r q) : ReqRep nodes cells r q := by
  have hvs : ∀ {a : List Nat} {b : List Value}, List.Forall₂ (ValueRep nodes' cells) a b →
      List.Forall₂ (ValueRep nodes cells) a b := fun h => h.imp fun _ _ h => hv _ _ h
  cases r <;> cases q <;> simp only [ReqRep] at h ⊢ <;>
    first
    | exact h
    | exact hv _ _ h
    | exact ⟨h.1, hvs h.2⟩
    | exact ⟨hvs h.1, hvs h.2⟩
    | exact hvs h

theorem sourceRep_nodes_iff {nodes nodes' : List ir.program.Node} {cells : List eval.heap.Cell}
    (hext : nodes <+: nodes') (hw : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i)
    (hr : ∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → CellInRange nodes.length c)
    {i : Nat} {s : Source} : SourceRep nodes' cells i s ↔ SourceRep nodes cells i s := by
  constructor
  · intro h
    cases h with
    | mk h0 hs hq =>
      exact .mk h0 ((subjectRep_nodes_iff hext hw hr).mp hs)
        (reqRep_trunc (heapRep_trunc hext hw hr).1 hq)
  · exact sourceRep_mono (NodesMono.of_prefix hext) (CellsMono.of_prefix (List.prefix_refl _))

/-- The table of the program extended: the heap is well formed for the extended table. -/
theorem wfHeap_extend_nodes {nodes nodes' : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) (hext : nodes <+: nodes') (hwe : WfExprs nodes') :
    WfHeap nodes' cells := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hw
  have hr : ∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → CellInRange nodes.length c := h10
  have hwp := hwe.1
  obtain ⟨hv, ht, hi, hf⟩ := heapRep_trunc hext hwp hr
  have hm := NodesMono.of_prefix hext
  have hcm : CellsMono cells cells := CellsMono.of_prefix (List.prefix_refl _)
  refine ⟨h0, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_⟩
  · intro i j v a b; exact h3 i j v (hv _ _ a) (hv _ _ b)
  · intro i j v a b; exact h4 i j v (ht _ _ a) (ht _ _ b)
  · intro i j v a b; exact h5 i j v (hi _ _ a) (hi _ _ b)
  · intro i j v a b; exact h6 i j v (hf _ _ a) (hf _ _ b)
  · intro i j v a b
    exact h7 i j v ((subjectRep_nodes_iff hext hwp hr).mp a) ((subjectRep_nodes_iff hext hwp hr).mp b)
  · intro i j v a b
    exact h8 i j v ((sourceRep_nodes_iff hext hwp hr).mp a) ((sourceRep_nodes_iff hext hwp hr).mp b)
  · intro i c hc
    have := h10 i c hc
    have hl : nodes.length ≤ nodes'.length := hext.length_le
    cases c <;> simp only [CellInRange] at this ⊢ <;> first | omega | (intro b hb; have := this b hb; omega)

end Lemma.Link.HeapSpec
