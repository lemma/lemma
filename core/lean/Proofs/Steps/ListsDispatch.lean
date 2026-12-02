module
public import Proofs.Steps.ListsOperand

/-! Package S3: the rule of a place, for an expression of a list operator, is the rule of that
operator (`eval.steps.step` and `step_list_operator` dispatch on the node). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


section dispatch
variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
  {place : eval.outcome.Place}

theorem step_eq_list {es : alloc.vec.Vec Usize} {ty : ir.syntax.Elem}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.List es ty)) :
    eval.steps.step ctx heap memo place = eval.steps.step_list heap place (alloc.vec.Vec.deref es) := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_append {a b : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Append a b)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_append heap memo place a b := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_map {a b : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Map a b)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_map heap memo place a b := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_filter {l cond : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Filter l cond)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_elementwise ctx heap memo place l cond eval.steps_lists.Kind.Filter := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_find {l cond : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Find l cond)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_find ctx heap memo place l cond := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_any {l cond : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Any l cond)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_quantifier heap memo place l cond true := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_all {l cond : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.All l cond)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_quantifier heap memo place l cond false := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_sum {l body : Usize} {ty : ir.syntax.Elem}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Sum l body ty)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_elementwise ctx heap memo place l body (eval.steps_lists.Kind.Sum ty) := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_product {l body : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Product l body)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_elementwise ctx heap memo place l body eval.steps_lists.Kind.Product := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_top {l n : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Top l n)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_top ctx heap memo place l n := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_first {l : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.First l)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_end ctx heap memo place l true := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_last {l : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Last l)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_end ctx heap memo place l false := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]


theorem step_eq_sort {l key : Usize} {dir : ir.syntax.Direction}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Sort l key dir)) :
    eval.steps.step ctx heap memo place = eval.steps_lists.step_elementwise ctx heap memo place l key
      (eval.steps_lists.Kind.Sort (match dir with | .Asc => false | .Desc => true)) := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  cases dir <;> simp only [Std.bind_ok]

end dispatch

end Lemma.Link.Lists
