module

public import Proofs.Query.RustLists1EwSpec
public import Proofs.Query.RustLists1FindAll

/-! Part C7b of goal 5 (proof plan 2.5), run 5, item 4 started: the glue of `body_operator` of
`astep/lists.rs`.

- `bloop1_eq` .. `bloop34_eq`: the 34 copies of the loop over the lists (one per arm of the match
  on the node) are the loop of the first arm, by `rfl`.
- `over_list_ew`, `over_list_find`, `over_list_any`, `over_list_all`: `over_list` at a node of
  each operator is the rule of that operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.Lists

theorem bloop1_eq :
    eval.query.astep.lists.body_operator_loop1 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop1 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop2_eq :
    eval.query.astep.lists.body_operator_loop2 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop2 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop3_eq :
    eval.query.astep.lists.body_operator_loop3 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop3 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop4_eq :
    eval.query.astep.lists.body_operator_loop4 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop4 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop5_eq :
    eval.query.astep.lists.body_operator_loop5 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop5 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop6_eq :
    eval.query.astep.lists.body_operator_loop6 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop6 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop7_eq :
    eval.query.astep.lists.body_operator_loop7 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop7 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop8_eq :
    eval.query.astep.lists.body_operator_loop8 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop8 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop9_eq :
    eval.query.astep.lists.body_operator_loop9 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop9 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop10_eq :
    eval.query.astep.lists.body_operator_loop10 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop10 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop11_eq :
    eval.query.astep.lists.body_operator_loop11 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop11 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop12_eq :
    eval.query.astep.lists.body_operator_loop12 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop12 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop13_eq :
    eval.query.astep.lists.body_operator_loop13 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop13 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop14_eq :
    eval.query.astep.lists.body_operator_loop14 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop14 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop15_eq :
    eval.query.astep.lists.body_operator_loop15 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop15 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop16_eq :
    eval.query.astep.lists.body_operator_loop16 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop16 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop17_eq :
    eval.query.astep.lists.body_operator_loop17 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop17 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop18_eq :
    eval.query.astep.lists.body_operator_loop18 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop18 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop19_eq :
    eval.query.astep.lists.body_operator_loop19 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop19 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop20_eq :
    eval.query.astep.lists.body_operator_loop20 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop20 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop21_eq :
    eval.query.astep.lists.body_operator_loop21 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop21 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop22_eq :
    eval.query.astep.lists.body_operator_loop22 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop22 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop23_eq :
    eval.query.astep.lists.body_operator_loop23 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop23 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop24_eq :
    eval.query.astep.lists.body_operator_loop24 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop24 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop25_eq :
    eval.query.astep.lists.body_operator_loop25 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop25 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop26_eq :
    eval.query.astep.lists.body_operator_loop26 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop26 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop27_eq :
    eval.query.astep.lists.body_operator_loop27 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop27 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop28_eq :
    eval.query.astep.lists.body_operator_loop28 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop28 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop29_eq :
    eval.query.astep.lists.body_operator_loop29 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop29 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop30_eq :
    eval.query.astep.lists.body_operator_loop30 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop30 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop31_eq :
    eval.query.astep.lists.body_operator_loop31 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop31 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop32_eq :
    eval.query.astep.lists.body_operator_loop32 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop32 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop33_eq :
    eval.query.astep.lists.body_operator_loop33 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop33 eval.query.astep.lists.body_operator_loop0
  rfl

theorem bloop34_eq :
    eval.query.astep.lists.body_operator_loop34 = eval.query.astep.lists.body_operator_loop0 := by
  funext v v1 v2 v3 i a t r heap depths p a1 t1 r1 rr more g i1 i2 i3 i4 l lists need i5
  unfold eval.query.astep.lists.body_operator_loop34 eval.query.astep.lists.body_operator_loop0
  rfl

/-- `over_list` at `filter`, `sort`, `sum` or `product` is `elementwise` with the body. -/
theorem over_list_ew {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {«at» : eval.query.astep.lists.At} (v : Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {eI : Usize}
    (hnode : «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Filter lI eI) ∨
      (∃ d, «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Sort lI eI d)) ∨
      (∃ ty, «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Sum lI eI ty)) ∨
      «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Product lI eI)) :
    eval.query.astep.lists.over_list heap depths «at» v g more =
      eval.query.astep.lists.elementwise heap depths «at» v eI g more := by
  unfold eval.query.astep.lists.over_list
  rcases hnode with h | ⟨d, h⟩ | ⟨ty, h⟩ | h <;> rw [vec_index_ok _ _ _ h, bind_ok]

/-- `over_list` at `find` is `find` with the condition. -/
theorem over_list_find {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {«at» : eval.query.astep.lists.At} (v : Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {lI eI : Usize}
    (hnode : «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Find lI eI)) :
    eval.query.astep.lists.over_list heap depths «at» v g more = (do
      let (r, heap1, g1) ← eval.query.astep.lists.find heap «at» v eI g
      ok (r, heap1, depths, g1, more)) := by
  unfold eval.query.astep.lists.over_list
  rw [vec_index_ok _ _ _ hnode, bind_ok]

/-- `over_list` at `any` (`b = true`) or `all` (`b = false`) is the junction over the element
places, after the list. -/
theorem over_list_junction {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {«at» : eval.query.astep.lists.At} (v : Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {lI eI : Usize} (b : Bool)
    (hnode : «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? =
      some (if b then .Any lI eI else .All lI eI)) :
    eval.query.astep.lists.over_list heap depths «at» v g more = (do
      let ((_, ps), heap1) ← eval.query.astep.lists.element_places heap «at».place v eI
      let (r, heap2, g1) ← eval.query.astep.lists.junction heap1 «at».look (some «at».rho)
        (alloc.vec.Vec.deref ps) b g
      ok (r, heap2, depths, g1, more)) := by
  unfold eval.query.astep.lists.over_list
  cases b <;> rw [vec_index_ok _ _ _ hnode, bind_ok] <;> rfl

end Lemma.Link.QueryLists
