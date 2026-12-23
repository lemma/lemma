module
public import Proofs.Heap.Mono
public import Proofs.Heap.Same
public import Proofs.Heap.Slots
import all Aeneas.Data.Coinductive.ITreeWP.DWLP

/-! The functions that read the heap give what they gave on an extension of the heap: a result `ok`
on a heap is the result on every extension of it (`OkTo`). Loops keep it by fixpoint induction
(`okTo_loop`), with the partial correctness of a weakest precondition in which a failure is allowed
(`failFree`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Aeneas.Data.Coinductive

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-- Every result `ok` of `a` is the result of `b`. -/
structure OkTo {α : Type} (a b : Result α) : Prop where
  run : ∀ z, a = ok z → b = ok z

theorem OkTo.refl {α : Type} (a : Result α) : OkTo a a := ⟨fun _ h => h⟩

theorem OkTo.bind {α β : Type} {m m' : Result α} {k k' : α → Result β} (h1 : OkTo m m')
    (h2 : ∀ x, OkTo (k x) (k' x)) : OkTo (Std.bind m k) (Std.bind m' k') := by
  refine ⟨fun z hz => ?_⟩
  obtain ⟨x, hx, hk⟩ := (bind_eq_ok _ _ _).mp hz
  rw [h1.run x hx, bind_ok]
  exact (h2 x).run z hk

/-! ## Loops -/

/-- The weakest precondition in which a failure is allowed: its partial correctness says what a
result `ok` is. -/
def failFree : EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True

instance : EffectWP.Monotonic failFree where
  wp_monotonic := by intros; trivial

instance : EffectWP.Conjunctive failFree where
  wp_conj := by intros; trivial

unseal Result in
theorem dwlp_of_ok {α : Type} (m : Result α) (Q : α → Prop) (h : ∀ z, m = ok z → Q z) :
    DWLP failFree m (fun z _ => Q z) () := by
  cases m with
  | ret x => exact DWLP.ret_iff.mpr (h x rfl)
  | vis i k => exact DWLP.vis trivial
  | div => exact DWLP.div

unseal Result in
theorem ok_of_dwlp {α : Type} {m : Result α} {Q : α → Prop}
    (h : DWLP failFree m (fun z _ => Q z) ()) {z : α} (hz : m = ok z) : Q z := by
  subst hz
  exact DWLP.ret_iff.mp h

unseal Result in
/-- A loop whose body gives on `g` every result `ok` that it gives on `f` gives every result of
`loop f` on `loop g`. -/
theorem okTo_loop {α β : Type} {f g : α → Result (ControlFlow α β)}
    (h : ∀ x, OkTo (f x) (g x)) (x : α) : OkTo (loop f x) (loop g x) := by
  have key : ∀ x, DWLP failFree (loop f x) (fun z _ => loop g x = ok z) () := by
    refine loop.fixpoint_induct f
      (fun F => ∀ x, DWLP failFree (F x) (fun z _ => loop g x = ok z) ()) ?_ ?_
    · exact Lean.Order.admissible_pi_apply _ fun x =>
        DWLP.admissible failFree (fun z _ => loop g x = ok z) ()
    · intro F hF x
      refine DWLP.bind (Q₁ := fun r _ => g x = ok r) (dwlp_of_ok (f x) _ (h x).run) ?_
      rintro r ⟨⟩ hr
      cases r with
      | cont x' =>
        refine DWLP.mono (hF x') fun z _ hz => ?_
        rw [loop, hr, bind_ok]
        exact hz
      | done y =>
        refine DWLP.ret_iff.mpr ?_
        rw [loop, hr, bind_ok]
  exact ⟨fun z hz => ok_of_dwlp (key x) hz⟩

/-! ## What the functions read -/

section Reads

variable {h h' : eval.heap.Heap} (he : HeapExtends h h')
include he

theorem okTo_cell (i : Usize) :
    OkTo (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells i)
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h'.cells i) := by
  refine ⟨fun c hc => ?_⟩
  rw [alloc.vec.Vec.index_slice_index, vec_index_usize_eq_ok_iff] at hc ⊢
  exact Lemma.Link.QueryWays.pre_get he.cells hc

omit he in
theorem okTo_range {α : Type} {xs ys : alloc.vec.Vec (alloc.vec.Vec α)}
    (hx : ChunksExtend xs.val ys.val) (s : eval.heap.Span) :
    OkTo (eval.heap.range_of (alloc.vec.Vec.deref xs) s)
      (eval.heap.range_of (alloc.vec.Vec.deref ys) s) := by
  refine ⟨fun sl hs => ?_⟩
  obtain ⟨hin, hv⟩ := (range_of_eq_ok_iff xs s sl).mp hs
  refine (range_of_eq_ok_iff ys s sl).mpr ⟨spanIn_extend hx hin, ?_⟩
  rw [spanOf_extend hx hin, hv]

theorem okTo_words (s : eval.heap.Span) :
    OkTo (eval.heap.range_of (alloc.vec.Vec.deref h.words) s)
      (eval.heap.range_of (alloc.vec.Vec.deref h'.words) s) := okTo_range he.words s

theorem okTo_ids (s : eval.heap.Span) :
    OkTo (eval.heap.range_of (alloc.vec.Vec.deref h.ids) s)
      (eval.heap.range_of (alloc.vec.Vec.deref h'.ids) s) := okTo_range he.ids s

theorem okTo_rows (s : eval.heap.Span) :
    OkTo (eval.heap.range_of (alloc.vec.Vec.deref h.rows) s)
      (eval.heap.range_of (alloc.vec.Vec.deref h'.rows) s) := okTo_range he.rows s

theorem okTo_dims (s : eval.heap.Span) :
    OkTo (eval.heap.range_of (alloc.vec.Vec.deref h.dims) s)
      (eval.heap.range_of (alloc.vec.Vec.deref h'.dims) s) := okTo_range he.dims s

end Reads

-- Closes the goal by one of the lemmas given.
open Lean Elab Tactic in
elab "okto_leaf" " [" ts:term,* "]" : tactic => do
  for t in ts.getElems do
    try
      evalTactic (← `(tactic| (with_reducible apply $t; done)))
      return
    catch _ => pure ()
  throwError "okto_leaf: no lemma applies"

-- Splits a hypothesis that is a pair.
open Lean Elab Tactic Meta in
elab "okto_pair" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``Prod 2 then
      let gs ← (← getMainGoal).cases d.fvarId
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
  throwError "okto_pair: no pair"

/-- Walks two programs that differ in the heap only: a bind, a branch and a loop by their parts,
the rest by the lemmas given. -/
syntax "okto" " [" term,* "]" : tactic
macro_rules
  | `(tactic| okto [$ts,*]) => `(tactic| repeat' (first
      | with_reducible exact OkTo.refl _
      | with_reducible apply OkTo.bind
      | with_reducible apply okTo_loop
      | okto_leaf [$ts,*]
      | (intro)
      | (split)
      | (dsimp only)
      | (simp only [uncurry_apply_pair])
      | okto_pair))

/-! ## The functions that `keyed_index` reaches -/

section KeyedIndex
variable {hp hp' : eval.heap.Heap} (he : HeapExtends hp hp')
include he

theorem okTo_heap_Heap_words_of (s : eval.heap.Span) :
    OkTo (eval.heap.Heap.words_of hp s)
      (eval.heap.Heap.words_of hp' s) := by
  unfold eval.heap.Heap.words_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he]

theorem okTo_heap_number_view (x : eval.heap.Number) :
    OkTo (eval.heap.number_view hp x)
      (eval.heap.number_view hp' x) := by
  unfold eval.heap.number_view
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he]

theorem okTo_try_rational {M} (slot : plan.premises.TableBuffer M U32)
    (x : eval.heap.Number) (s : M) :
    OkTo (eval.heap.Heap.try_rational slot hp x s)
      (eval.heap.Heap.try_rational slot hp' x s) := by
  unfold eval.heap.Heap.try_rational
  okto [okTo_heap_number_view he]

theorem okTo_heap_Heap_rational (x : eval.heap.Number) :
    OkTo (eval.heap.Heap.rational hp x)
      (eval.heap.Heap.rational hp' x) := by
  unfold eval.heap.Heap.rational
  okto [okTo_try_rational he]

theorem okTo_try_num_of {M} (slot : plan.premises.TableBuffer M U32) (v : Usize) (s : M) :
    OkTo (eval.cells.try_num_of slot hp v s) (eval.cells.try_num_of slot hp' v s) := by
  unfold eval.cells.try_num_of
  okto [okTo_cell he, okTo_try_rational he]

theorem okTo_num_of (v : Usize) :
    OkTo (eval.cells.num_of hp v) (eval.cells.num_of hp' v) := by
  unfold eval.cells.num_of
  okto [okTo_try_num_of he]

theorem okTo_sizes_of (vs : Slice Usize) (count : Usize) :
    OkTo (eval.units.try_sizes_of
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer math.rationals.Rational)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) hp vs count ()) (eval.units.try_sizes_of
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer math.rationals.Rational)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) hp' vs count ()) := by
  unfold eval.units.try_sizes_of eval.units.try_sizes_of_loop
    eval.units.try_sizes_of_loop.body
  okto [okTo_try_num_of he]

theorem okTo_orders_number_of (value : Std.Usize) (ratio : Bool) :
    OkTo (eval.orders.number_of hp value ratio)
      (eval.orders.number_of hp' value ratio) := by
  unfold eval.orders.number_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_heap_Heap_rational he]

theorem okTo_try_op_cmp {M} (slot : plan.premises.TableBuffer M U32) (s : M) (a b : Usize) :
    OkTo (eval.orders.try_op_cmp slot s hp a b)
      (eval.orders.try_op_cmp slot s hp' a b) := by
  unfold eval.orders.try_op_cmp
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he,
    okTo_orders_number_of he, okTo_heap_Heap_words_of he, okTo_try_rational he]

theorem okTo_orders_op_cmp (a : Std.Usize) (b : Std.Usize) :
    OkTo (eval.orders.op_cmp hp a b)
      (eval.orders.op_cmp hp' a b) := by
  unfold eval.orders.op_cmp
  okto [okTo_try_op_cmp he]

theorem okTo_keyed_same_points_loop_body {M} (slot : plan.premises.TableBuffer M U32) (s : M)
    (a : Slice Std.Usize) (b : Slice Std.Usize) (ranges : Slice Std.Usize) (same : Bool) (r : Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.try_same_points_loop.body slot hp a b ranges s same r k)
      (eval.keyed.try_same_points_loop.body slot hp' a b ranges s same r k) := by
  unfold eval.keyed.try_same_points_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_try_op_cmp he]

theorem okTo_keyed_same_points_loop {M} (slot : plan.premises.TableBuffer M U32) (s : M)
    (a : Slice Std.Usize) (b : Slice Std.Usize) (ranges : Slice Std.Usize) (same : Bool) (r : Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.try_same_points_loop slot hp a b ranges s same r k)
      (eval.keyed.try_same_points_loop slot hp' a b ranges s same r k) := by
  unfold eval.keyed.try_same_points_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_same_points_loop_body he]

theorem okTo_keyed_same_points {M} (slot : plan.premises.TableBuffer M U32) (s : M)
    (a : Slice Std.Usize) (b : Slice Std.Usize) (ranges : Slice Std.Usize) :
    OkTo (eval.keyed.try_same_points slot hp a b ranges s)
      (eval.keyed.try_same_points slot hp' a b ranges s) := by
  unfold eval.keyed.try_same_points
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_same_points_loop he]

theorem okTo_keyed_group_of_loop_body {M} (slot : plan.premises.TableBuffer M U32)
    (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (groups : Slice (alloc.vec.Vec Std.Usize)) (next : Slice (Option Std.Usize))
    (key ranges : Slice Std.Usize) (s : M) (at0 : Option Std.Usize) :
    OkTo (eval.keyed.try_find_group_loop.body slot hp rows vs groups next key ranges at0 s)
      (eval.keyed.try_find_group_loop.body slot hp' rows vs groups next key ranges at0 s) := by
  unfold eval.keyed.try_find_group_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_same_points he]

theorem okTo_keyed_group_of_loop {M} (slot : plan.premises.TableBuffer M U32)
    (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (groups : Slice (alloc.vec.Vec Std.Usize)) (next : Slice (Option Std.Usize))
    (key ranges : Slice Std.Usize) (s : M) (at0 : Option Std.Usize) :
    OkTo (eval.keyed.try_find_group_loop slot at0 hp rows vs groups next key ranges s)
      (eval.keyed.try_find_group_loop slot at0 hp' rows vs groups next key ranges s) := by
  unfold eval.keyed.try_find_group_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_group_of_loop_body he]

theorem okTo_keyed_group_of {M} (table : eval.table.IndexBuffer M)
    (limbs : plan.premises.TableBuffer M U32)
    (groups : plan.typing.Slot M (alloc.vec.Vec Usize))
    (links : plan.typing.Slot M (Option Usize))
    (index : eval.keyed.KeyedIndex)
    (rows : Slice eval.heap.Row)
    (vs : Slice Usize)
    (key : (Usize × Usize × Usize))
    (probe : ((Slice Usize) × (Slice Usize)))
    (host : M) :
    OkTo (eval.keyed.group_of table limbs groups links hp index rows vs key probe host)
      (eval.keyed.group_of table limbs groups links hp' index rows vs key probe host) := by
  unfold eval.keyed.group_of eval.keyed.try_find_group
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_group_of_loop he]

theorem okTo_orders_mix_scalar (h : Std.Usize) (value : Std.Usize) :
    OkTo (eval.orders.mix_scalar hp h value)
      (eval.orders.mix_scalar hp' h value) := by
  unfold eval.orders.mix_scalar
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_heap_number_view he, okTo_heap_Heap_words_of he]

theorem okTo_keyed_hash_points_loop_body (key : Slice Std.Usize) (ranges : Slice Std.Usize) (h : Std.Usize) (r : Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.hash_points_loop.body hp key ranges h r k)
      (eval.keyed.hash_points_loop.body hp' key ranges h r k) := by
  unfold eval.keyed.hash_points_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_mix_scalar he]

theorem okTo_keyed_hash_points_loop (key : Slice Std.Usize) (ranges : Slice Std.Usize) (h : Std.Usize) (r : Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.hash_points_loop hp key ranges h r k)
      (eval.keyed.hash_points_loop hp' key ranges h r k) := by
  unfold eval.keyed.hash_points_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_hash_points_loop_body he]

theorem okTo_keyed_hash_points (key : Slice Std.Usize) (ranges : Slice Std.Usize) :
    OkTo (eval.keyed.hash_points hp key ranges)
      (eval.keyed.hash_points hp' key ranges) := by
  unfold eval.keyed.hash_points
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_hash_points_loop he]

theorem okTo_orders_sc_kind (value : Std.Usize) :
    OkTo (eval.orders.sc_kind hp value)
      (eval.orders.sc_kind hp' value) := by
  unfold eval.orders.sc_kind
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he]

theorem okTo_candidate_shape (part : Usize) :
    OkTo (eval.keyed.candidate_shape hp part) (eval.keyed.candidate_shape hp' part) := by
  unfold eval.keyed.candidate_shape
  okto [okTo_cell he, okTo_orders_sc_kind he]

theorem okTo_keyed_try_shape_of {M} (limbs : plan.premises.TableBuffer M U32)
    (part : Usize)
    (host : M) :
    OkTo (eval.keyed.try_shape_of limbs hp part host)
      (eval.keyed.try_shape_of limbs hp' part host) := by
  unfold eval.keyed.try_shape_of
  okto [okTo_candidate_shape he, okTo_try_op_cmp he]

theorem okTo_keyed_kind_and_start (part : Std.Usize) :
    OkTo (eval.keyed.kind_and_start hp part)
      (eval.keyed.kind_and_start hp' part) := by
  unfold eval.keyed.kind_and_start
  okto [okTo_candidate_shape he]

theorem okTo_keyed_group_tag (key : Slice Usize)
    (ranges : Slice Usize) (shapes : Slice (alloc.vec.Vec Usize)) :
    OkTo (eval.keyed.group_tag hp key ranges shapes)
      (eval.keyed.group_tag hp' key ranges shapes) := by
  unfold eval.keyed.group_tag
  okto [okTo_keyed_kind_and_start he, okTo_keyed_hash_points he]

theorem okTo_keyed_index_shapes_loop_body {M} (slots : plan.typing.Slot M Usize)
    (limbs : plan.premises.TableBuffer M U32)
    (key : Slice Usize)
    (host : M)
    (ranges : alloc.vec.Vec Usize)
    (k : Usize) :
    OkTo (eval.keyed.index_shapes_loop.body slots limbs hp key host ranges k)
      (eval.keyed.index_shapes_loop.body slots limbs hp' key host ranges k) := by
  unfold eval.keyed.index_shapes_loop.body
  okto [okTo_keyed_try_shape_of he]

theorem okTo_keyed_index_shapes_loop {M} (slots : plan.typing.Slot M Usize)
    (limbs : plan.premises.TableBuffer M U32)
    (key : Slice Usize)
    (host : M)
    (ranges : alloc.vec.Vec Usize)
    (k : Usize) :
    OkTo (eval.keyed.index_shapes_loop slots limbs hp key host ranges k)
      (eval.keyed.index_shapes_loop slots limbs hp' key host ranges k) := by
  unfold eval.keyed.index_shapes_loop
  okto [okTo_keyed_index_shapes_loop_body he]

theorem okTo_keyed_index_shapes {M} (slots : plan.typing.Slot M Usize)
    (limbs : plan.premises.TableBuffer M U32)
    (key : Slice Usize)
    (host : M) :
    OkTo (eval.keyed.index_shapes slots limbs hp key host)
      (eval.keyed.index_shapes slots limbs hp' key host) := by
  unfold eval.keyed.index_shapes
  okto [okTo_keyed_index_shapes_loop he]

theorem okTo_keyed_range_order_loop_body (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (members : Slice Std.Usize) (p : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (m : Std.Usize) :
    OkTo (eval.keyed.range_order_loop.body hp rows vs members p starts m)
      (eval.keyed.range_order_loop.body hp' rows vs members p starts m) := by
  unfold eval.keyed.range_order_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_kind_and_start he]

theorem okTo_keyed_range_order_loop (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (members : Slice Std.Usize) (p : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (m : Std.Usize) :
    OkTo (eval.keyed.range_order_loop hp rows vs members p starts m)
      (eval.keyed.range_order_loop hp' rows vs members p starts m) := by
  unfold eval.keyed.range_order_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_range_order_loop_body he]

theorem okTo_orders_goes_after {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (a : Std.Usize) (b : Std.Usize) (s : M) :
    OkTo (eval.orders.goes_after limbs hp descending a b s)
      (eval.orders.goes_after limbs hp' descending a b s) := by
  unfold eval.orders.goes_after eval.orders.try_op_cmp
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he,
    okTo_orders_number_of he, okTo_heap_Heap_words_of he, okTo_try_rational he]

theorem okTo_orders_merge_runs_loop_body {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (vs : Slice Std.Usize) (order : Slice Std.Usize) (mid : Std.Usize)
    (last : Std.Usize) (dst : alloc.vec.Vec Std.Usize) (s : M) (a : Std.Usize)
    (b : Std.Usize) :
    OkTo (eval.orders.merge_runs_loop.body limbs hp descending vs order mid last dst s a b)
      (eval.orders.merge_runs_loop.body limbs hp' descending vs order mid last dst s a b) := by
  unfold eval.orders.merge_runs_loop.body
  okto [okTo_orders_goes_after he]

theorem okTo_orders_merge_runs_loop {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (vs : Slice Std.Usize) (order : Slice Std.Usize) (dst : alloc.vec.Vec Std.Usize)
    (s : M) (a : Std.Usize) (mid : Std.Usize) (last : Std.Usize) (b : Std.Usize) :
    OkTo (eval.orders.merge_runs_loop limbs hp descending vs order dst s a mid last b)
      (eval.orders.merge_runs_loop limbs hp' descending vs order dst s a mid last b) := by
  unfold eval.orders.merge_runs_loop
  okto [okTo_orders_merge_runs_loop_body he]

theorem okTo_orders_merge_runs {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (vs : Slice Std.Usize) (order : Slice Std.Usize)
    (runs : Std.Usize × Std.Usize × Std.Usize) (dst : alloc.vec.Vec Std.Usize)
    (s : M) :
    OkTo (eval.orders.merge_runs limbs hp descending vs order runs dst s)
      (eval.orders.merge_runs limbs hp' descending vs order runs dst s) := by
  unfold eval.orders.merge_runs
  okto [okTo_orders_merge_runs_loop he]

theorem okTo_orders_merge_pass_loop_body {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (vs : Slice Std.Usize) (order : Slice Std.Usize) (width : Std.Usize)
    (n : Std.Usize) (dst : alloc.vec.Vec Std.Usize) (s : M) (start : Std.Usize) :
    OkTo (eval.orders.merge_pass_loop.body limbs hp descending vs order width n dst s start)
      (eval.orders.merge_pass_loop.body limbs hp' descending vs order width n dst s start) := by
  unfold eval.orders.merge_pass_loop.body
  okto [okTo_orders_merge_runs he]

theorem okTo_orders_merge_pass_loop {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (vs : Slice Std.Usize) (order : Slice Std.Usize) (width : Std.Usize)
    (dst : alloc.vec.Vec Std.Usize) (s : M) (n : Std.Usize) (start : Std.Usize) :
    OkTo (eval.orders.merge_pass_loop limbs hp descending vs order width dst s n start)
      (eval.orders.merge_pass_loop limbs hp' descending vs order width dst s n start) := by
  unfold eval.orders.merge_pass_loop
  okto [okTo_orders_merge_pass_loop_body he]

theorem okTo_orders_merge_pass {M} (limbs : plan.premises.TableBuffer M U32)
    (descending : Bool)
    (vs : Slice Std.Usize) (order : Slice Std.Usize) (width : Std.Usize)
    (dst : alloc.vec.Vec Std.Usize) (s : M) :
    OkTo (eval.orders.merge_pass limbs hp descending vs order width dst s)
      (eval.orders.merge_pass limbs hp' descending vs order width dst s) := by
  unfold eval.orders.merge_pass
  okto [okTo_orders_merge_pass_loop he]

theorem okTo_orders_try_sorted_positions_loop1_body {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (descending : Bool)
    (vs : Slice Std.Usize) (n : Std.Usize) (s : M) (order : alloc.vec.Vec Std.Usize)
    (width : Std.Usize) :
    OkTo (eval.orders.try_sorted_positions_loop1.body limbs slots hp descending vs n s order width)
      (eval.orders.try_sorted_positions_loop1.body limbs slots hp' descending vs n s order width) := by
  unfold eval.orders.try_sorted_positions_loop1.body
  okto [okTo_orders_merge_pass he]

theorem okTo_orders_try_sorted_positions_loop1 {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (descending : Bool)
    (vs : Slice Std.Usize) (s : M) (n : Std.Usize) (order : alloc.vec.Vec Std.Usize)
    (width : Std.Usize) :
    OkTo (eval.orders.try_sorted_positions_loop1 limbs slots hp descending vs s n order width)
      (eval.orders.try_sorted_positions_loop1 limbs slots hp' descending vs s n order width) := by
  unfold eval.orders.try_sorted_positions_loop1
  okto [okTo_orders_try_sorted_positions_loop1_body he]

theorem okTo_orders_try_sorted_positions {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (descending : Bool)
    (vs : Slice Std.Usize) (s : M) :
    OkTo (eval.orders.try_sorted_positions limbs slots hp descending vs s)
      (eval.orders.try_sorted_positions limbs slots hp' descending vs s) := by
  unfold eval.orders.try_sorted_positions
  okto [okTo_orders_try_sorted_positions_loop1 he]

theorem okTo_keyed_range_order {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize)
    (members : Slice Std.Usize) (p : Std.Usize) (s : M) :
    OkTo (eval.keyed.range_order limbs slots hp rows vs members p s)
      (eval.keyed.range_order limbs slots hp' rows vs members p s) := by
  unfold eval.keyed.range_order
  okto [okTo_keyed_range_order_loop he, okTo_orders_try_sorted_positions he]

theorem okTo_keyed_sort_groups_loop0_body {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize)
    (spans : alloc.vec.Vec (Option Std.Usize)) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (s : M) (g : Std.Usize) :
    OkTo (eval.keyed.sort_groups_loop0.body limbs slots hp rows vs spans v s g)
      (eval.keyed.sort_groups_loop0.body limbs slots hp' rows vs spans v s g) := by
  unfold eval.keyed.sort_groups_loop0.body
  okto [okTo_keyed_range_order he]

theorem okTo_keyed_sort_groups_loop0 {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize)
    (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (spans : alloc.vec.Vec (Option Std.Usize)) (s : M) (g : Std.Usize) :
    OkTo (eval.keyed.sort_groups_loop0 limbs slots hp rows vs v spans s g)
      (eval.keyed.sort_groups_loop0 limbs slots hp' rows vs v spans s g) := by
  unfold eval.keyed.sort_groups_loop0
  okto [okTo_keyed_sort_groups_loop0_body he]

theorem okTo_keyed_sort_groups {M} (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize)
    (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (spans : alloc.vec.Vec (Option Std.Usize)) (s : M) :
    OkTo (eval.keyed.sort_groups limbs slots hp rows vs v spans s)
      (eval.keyed.sort_groups limbs slots hp' rows vs v spans s) := by
  unfold eval.keyed.sort_groups
  okto [okTo_keyed_sort_groups_loop0 he]

theorem okTo_keyed_build_keyed_index_loop_body {M} (table : eval.table.IndexBuffer M)
    (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize)
    (groups : plan.typing.Slot M (alloc.vec.Vec Usize))
    (links : plan.typing.Slot M (Option Usize))
    (places : plan.typing.Slot M (Usize × Usize))
    (rows : Slice eval.heap.Row)
    (vs : Slice Usize)
    (host : M)
    (val : eval.table.KeyTable)
    (v : alloc.vec.Vec (alloc.vec.Vec Usize))
    (v1 : alloc.vec.Vec (Option Usize))
    (v2 : alloc.vec.Vec (Usize × Usize))
    (v3 : alloc.vec.Vec (alloc.vec.Vec Usize))
    (val1 : eval.table.KeyTable)
    (spans : alloc.vec.Vec (Option Usize))
    (i : Usize) :
    OkTo (eval.keyed.build_keyed_index_loop.body table limbs slots groups links places hp rows vs host val v v1 v2 v3 val1 spans i)
      (eval.keyed.build_keyed_index_loop.body table limbs slots groups links places hp' rows vs host val v v1 v2 v3 val1 spans i) := by
  unfold eval.keyed.build_keyed_index_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_group_of he, okTo_keyed_index_shapes he, okTo_keyed_group_tag he, okTo_keyed_sort_groups he]

theorem okTo_keyed_build_keyed_index_loop {M} (table : eval.table.IndexBuffer M)
    (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize)
    (groups : plan.typing.Slot M (alloc.vec.Vec Usize))
    (links : plan.typing.Slot M (Option Usize))
    (places : plan.typing.Slot M (Usize × Usize))
    (rows : Slice eval.heap.Row)
    (vs : Slice Usize)
    (host : M)
    (val : eval.table.KeyTable)
    (v : alloc.vec.Vec (alloc.vec.Vec Usize))
    (v1 : alloc.vec.Vec (Option Usize))
    (v2 : alloc.vec.Vec (Usize × Usize))
    (v3 : alloc.vec.Vec (alloc.vec.Vec Usize))
    (val1 : eval.table.KeyTable)
    (spans : alloc.vec.Vec (Option Usize))
    (i : Usize) :
    OkTo (eval.keyed.build_keyed_index_loop table limbs slots groups links places hp rows vs host val v v1 v2 v3 val1 spans i)
      (eval.keyed.build_keyed_index_loop table limbs slots groups links places hp' rows vs host val v v1 v2 v3 val1 spans i) := by
  unfold eval.keyed.build_keyed_index_loop
  okto [okTo_keyed_build_keyed_index_loop_body he]

theorem okTo_keyed_build_keyed_index {M} (table : eval.table.IndexBuffer M)
    (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize)
    (groups : plan.typing.Slot M (alloc.vec.Vec Usize))
    (links : plan.typing.Slot M (Option Usize))
    (places : plan.typing.Slot M (Usize × Usize))
    (rows : Slice eval.heap.Row)
    (vs : Slice Usize)
    (host : M) :
    OkTo (eval.keyed.build_keyed_index table limbs slots groups links places hp rows vs host)
      (eval.keyed.build_keyed_index table limbs slots groups links places hp' rows vs host) := by
  unfold eval.keyed.build_keyed_index
  okto [okTo_keyed_build_keyed_index_loop he]

theorem okTo_keyed_try_keyed_index {M} (table : eval.table.IndexBuffer M)
    (limbs : plan.premises.TableBuffer M U32)
    (slots : plan.premises.TableBuffer M Usize)
    (groups : plan.typing.Slot M (alloc.vec.Vec Usize))
    (links : plan.typing.Slot M (Option Usize))
    (places : plan.typing.Slot M (Usize × Usize))
    (rows : Slice eval.heap.Row)
    (vs : Slice Usize)
    (host : M) :
    OkTo (eval.keyed.try_keyed_index table limbs slots groups links places hp rows vs host)
      (eval.keyed.try_keyed_index table limbs slots groups links places hp' rows vs host) := by
  unfold eval.keyed.try_keyed_index
  okto [okTo_keyed_build_keyed_index he]

theorem okTo_keyed_keyed_index (rows : Slice eval.heap.Row)
    (vs : Slice Usize) :
    OkTo (eval.keyed.keyed_index hp rows vs)
      (eval.keyed.keyed_index hp' rows vs) := by
  unfold eval.keyed.keyed_index
  okto [okTo_keyed_try_keyed_index he]

end KeyedIndex

end Lemma.Link.HeapSpec
