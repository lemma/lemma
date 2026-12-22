module
public import Proofs.Plan.OccParts

/-! The parts of the expression that a node stands for are the parts of the node, and the
list-operator form of the node is that of the expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem ArgsRep.parts {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    List.Forall₂ (ExprRep nodes) (args.map (·.expr.val)) (ars.map (·.2)) := by
  induction args generalizing ars with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with | cons hl he hr => exact .cons he (ih hr)

theorem FactorsRep.parts {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    List.Forall₂ (ExprRep nodes) (fs.map (·.instance.val)) (fl.map (·.1)) := by
  induction fs generalizing fl with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with | cons he hm hu hz hr => exact .cons he (ih hr)

theorem BranchesRep.parts {nodes : List ir.program.Node} {bs : List ir.program.Branch}
    {bl : List (Expr × Expr)} (h : BranchesRep nodes bs bl) :
    List.Forall₂ (ExprRep nodes) (bs.flatMap fun b => [b.condition.val, b.value.val])
      (bl.flatMap fun b => [b.1, b.2]) := by
  induction bs generalizing bl with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with | cons hc hv hr => exact .cons hc (.cons hv (ih hr))

/-- The parts of a node stand for the parts of the expression. -/
theorem ExprRep.parts_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    List.Forall₂ (ExprRep nodes) (nodeParts n) e.parts := by
  cases h with
  | boolean h' => rw [h'] at hn; cases hn; exact .nil
  | number h' => rw [h'] at hn; cases hn; exact .nil
  | text h' => rw [h'] at hn; cases hn; exact .nil
  | givenNone h' => rw [h'] at hn; cases hn; exact .nil
  | givenSome h' hl he => rw [h'] at hn; cases hn; exact .cons he .nil
  | self h' => rw [h'] at hn; cases hn; exact .nil
  | «name» h' => rw [h'] at hn; cases hn; exact .nil
  | binder h' => rw [h'] at hn; cases hn; exact .nil
  | project h' he => rw [h'] at hn; cases hn; exact .cons he .nil
  | apply h' hd hn' ha => rw [h'] at hn; cases hn; exact ha.parts
  | unit h' hf => rw [h'] at hn; cases hn; exact hf.parts
  | prim h' he => rw [h'] at hn; cases hn; exact he
  | range h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | lower h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | isVeto h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | upper h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | member h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | and h' he => rw [h'] at hn; cases hn; exact he
  | or h' he => rw [h'] at hn; cases hn; exact he
  | choose h' hd hb ht => rw [h'] at hn; cases hn; exact .cons hd hb.parts
  | violate h' hg he ht => rw [h'] at hn; cases hn; exact he
  | list h' he ht => rw [h'] at hn; cases hn; exact he
  | append h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | map h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | filter h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | sort h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | find h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | any h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | all h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | sum h' hx hy ht => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | product h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | top h' hx hy => rw [h'] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | first h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | last h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | unique h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | index h' hx => rw [h'] at hn; cases hn; exact .cons hx .nil
  | lookup h' hx he => rw [h'] at hn; cases hn; exact .cons hx he
  | sizeOf h' hm hu => rw [h'] at hn; cases hn; exact .nil

/-- The list-operator form of a node is that of the expression. -/
theorem ExprRep.body_op_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    ∃ o, plan.occurrences.body_op n = ok o ∧
      match o, e.bodyOp? with
      | none, none => True
      | some (a, b), some (x, y) => nodeParts n = [a.val, b.val] ∧ ExprRep nodes a.val x ∧
          ExprRep nodes b.val y
      | _, _ => False := by
  cases h with
  | boolean h' => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | number h' hv hq => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | text h' hp => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | givenNone h' hl => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | givenSome h' hl he => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | self h' => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | «name» h' hl => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | binder h' hl => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | project h' he hl hs ht => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | apply h' hd hn' ha => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | unit h' hf => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | prim h' he => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | range h' hx hy => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | lower h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | isVeto h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | upper h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | member h' hx hy => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | and h' he => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | or h' he => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | choose h' hd hb ht => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | violate h' hg he ht => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | list h' he ht => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | append h' hx hy => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | top h' hx hy => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | first h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | last h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | unique h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | index h' hx => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | lookup h' hx he => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | sizeOf h' hm hu => rw [h'] at hn; cases hn; exact ⟨none, by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?]⟩
  | @map _ a b x y h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @filter _ a b x y h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @sort _ a b x y _ h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @find _ a b x y h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @any _ a b x y h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @all _ a b x y h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @sum _ a b x y _ _ h' hx hy ht => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩
  | @product _ a b x y h' hx hy => rw [h'] at hn; cases hn; exact ⟨some (a, b), by simp [plan.occurrences.body_op], by simp [Expr.bodyOp?, nodeParts]; exact ⟨hx, hy⟩⟩

/-! ## The measure of a walk of the table

A walk that pops a node and pushes its parts ends because the parts are earlier nodes
(`WfExprs`): the weights `wt j` of the nodes that are left go down. -/

/-- The weight of a node of the table. -/
def wt (j : Nat) : Nat := (Usize.max + 2) ^ j

theorem wt_pos (j : Nat) : 0 < wt j := Nat.pow_pos (by omega)

/-- The weights of the parts of a node, at most `Usize.max` of them, all of earlier nodes, are less
than the weight of the node. -/
theorem wt_sum_lt (j : Nat) (ks : List Nat) (h : ∀ k ∈ ks, k < j) (hl : ks.length ≤ Usize.max) :
    (ks.map wt).sum < wt j := by
  cases ks with
  | nil => simpa using wt_pos j
  | cons k rest =>
    have hj : 1 ≤ j := by have := h k (by simp); omega
    have hle : ∀ x ∈ (k :: rest).map wt, x ≤ wt (j - 1) := by
      intro x hx
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
      have := h k' hk'
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h1 := List.sum_le_length_nsmul _ _ hle
    simp only [List.length_map, smul_eq_mul] at h1
    have h2 : wt j = (Usize.max + 2) * wt (j - 1) := by
      unfold wt
      rw [← pow_succ']
      congr 1
      omega
    have h3 := wt_pos (j - 1)
    have h4 : (k :: rest).length * wt (j - 1) ≤ Usize.max * wt (j - 1) := Nat.mul_le_mul_right _ hl
    rw [h2]
    nlinarith

end Lemma.Link
