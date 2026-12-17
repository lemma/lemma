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

theorem OkTo.trans {α : Type} {a b c : Result α} (h1 : OkTo a b) (h2 : OkTo b c) : OkTo a c :=
  ⟨fun z h => h2.run z (h1.run z h)⟩

theorem OkTo.bind {α β : Type} {m m' : Result α} {k k' : α → Result β} (h1 : OkTo m m')
    (h2 : ∀ x, OkTo (k x) (k' x)) : OkTo (Std.bind m k) (Std.bind m' k') := by
  refine ⟨fun z hz => ?_⟩
  obtain ⟨x, hx, hk⟩ := (bind_eq_ok _ _ _).mp hz
  rw [h1.run x hx, bind_ok]
  exact (h2 x).run z hk

theorem OkTo.bind_tc {α β : Type} {m m' : Result α} {k k' : α → Result β} (h1 : OkTo m m')
    (h2 : ∀ x, OkTo (k x) (k' x)) : OkTo (m >>= k) (m' >>= k') :=
  OkTo.bind h1 h2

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
  exact prefix_getElem? he.cells hc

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

theorem okTo_heap_Heap_rational (x : eval.heap.Number) :
    OkTo (eval.heap.Heap.rational hp x)
      (eval.heap.Heap.rational hp' x) := by
  unfold eval.heap.Heap.rational
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he]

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

theorem okTo_keyed_check_range_last_loop_body (key : Slice Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.check_range_last_loop.body hp key k)
      (eval.keyed.check_range_last_loop.body hp' key k) := by
  unfold eval.keyed.check_range_last_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he]

theorem okTo_keyed_check_range_last_loop (key : Slice Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.check_range_last_loop hp key k)
      (eval.keyed.check_range_last_loop hp' key k) := by
  unfold eval.keyed.check_range_last_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_check_range_last_loop_body he]

theorem okTo_keyed_check_range_last (key : Slice Std.Usize) :
    OkTo (eval.keyed.check_range_last hp key)
      (eval.keyed.check_range_last hp' key) := by
  unfold eval.keyed.check_range_last
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_check_range_last_loop he]

theorem okTo_orders_number_of (value : Std.Usize) (ratio : Bool) :
    OkTo (eval.orders.number_of hp value ratio)
      (eval.orders.number_of hp' value ratio) := by
  unfold eval.orders.number_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_heap_Heap_rational he]

theorem okTo_exact_number (i : Std.Usize) :
    OkTo (eval.exact.number hp i) (eval.exact.number hp' i) := by
  unfold eval.exact.number eval.cells.num_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_heap_Heap_rational he]

theorem okTo_exact_read (i : eval.exact.StoredQuadratic) :
    OkTo (eval.exact.read hp i) (eval.exact.read hp' i) := by
  unfold eval.exact.read
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_exact_number he]

theorem okTo_exact_read_pair (i : eval.exact.StoredPair) :
    OkTo (eval.exact.read_pair hp i) (eval.exact.read_pair hp' i) := by
  unfold eval.exact.read_pair
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_exact_number he, okTo_exact_read he]

theorem okTo_orders_sc_of (i : Std.Usize) :
    OkTo (eval.orders.sc_of hp i) (eval.orders.sc_of hp' i) := by
  unfold eval.orders.sc_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_exact_read he, okTo_exact_read_pair he, okTo_heap_Heap_rational he, okTo_heap_Heap_words_of he]

theorem okTo_orders_compare_symbolic (a b : Std.Usize) :
    OkTo (eval.orders.compare_symbolic hp a b) (eval.orders.compare_symbolic hp' a b) := by
  unfold eval.orders.compare_symbolic
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sc_of he]

theorem okTo_orders_compare_numbers (a b : Std.Usize) :
    OkTo (eval.orders.compare_numbers hp a b) (eval.orders.compare_numbers hp' a b) := by
  unfold eval.orders.compare_numbers
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_number_of he]

theorem okTo_orders_op_cmp (a : Std.Usize) (b : Std.Usize) :
    OkTo (eval.orders.op_cmp hp a b)
      (eval.orders.op_cmp hp' a b) := by
  unfold eval.orders.op_cmp
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_compare_numbers he, okTo_orders_compare_symbolic he, okTo_heap_Heap_words_of he]

theorem okTo_keyed_same_points_loop_body (a : Slice Std.Usize) (b : Slice Std.Usize) (ranges : Slice Std.Usize) (same : Bool) (r : Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.same_points_loop.body hp a b ranges same r k)
      (eval.keyed.same_points_loop.body hp' a b ranges same r k) := by
  unfold eval.keyed.same_points_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_op_cmp he]

theorem okTo_keyed_same_points_loop (a : Slice Std.Usize) (b : Slice Std.Usize) (ranges : Slice Std.Usize) (same : Bool) (r : Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.same_points_loop hp a b ranges same r k)
      (eval.keyed.same_points_loop hp' a b ranges same r k) := by
  unfold eval.keyed.same_points_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_same_points_loop_body he]

theorem okTo_keyed_same_points (a : Slice Std.Usize) (b : Slice Std.Usize) (ranges : Slice Std.Usize) :
    OkTo (eval.keyed.same_points hp a b ranges)
      (eval.keyed.same_points hp' a b ranges) := by
  unfold eval.keyed.same_points
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_same_points_loop he]

theorem okTo_keyed_group_of_loop_body (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : alloc.vec.Vec (Option Std.Usize)) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (row : Std.Usize) (ranges : Slice Std.Usize) («at» : Option Std.Usize) (found : Option Std.Usize) (looking : Bool) :
    OkTo (eval.keyed.group_of_loop.body hp v v1 rows vs row ranges «at» found looking)
      (eval.keyed.group_of_loop.body hp' v v1 rows vs row ranges «at» found looking) := by
  unfold eval.keyed.group_of_loop.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_same_points he]

theorem okTo_keyed_group_of_loop (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : alloc.vec.Vec (Option Std.Usize)) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (row : Std.Usize) (ranges : Slice Std.Usize) («at» : Option Std.Usize) (found : Option Std.Usize) (looking : Bool) :
    OkTo (eval.keyed.group_of_loop hp v v1 rows vs row ranges «at» found looking)
      (eval.keyed.group_of_loop hp' v v1 rows vs row ranges «at» found looking) := by
  unfold eval.keyed.group_of_loop
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_group_of_loop_body he]

theorem okTo_keyed_group_of (index : eval.keyed.KeyedIndex) (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (key : (Std.Usize × Std.Usize × Std.Usize)) (row : Std.Usize) (ranges : Slice Std.Usize) :
    OkTo (eval.keyed.group_of hp index rows vs key row ranges)
      (eval.keyed.group_of hp' index rows vs key row ranges) := by
  unfold eval.keyed.group_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_group_of_loop he]

theorem okTo_orders_mix_scalar (h : Std.Usize) (value : Std.Usize) :
    OkTo (eval.orders.mix_scalar hp h value)
      (eval.orders.mix_scalar hp' h value) := by
  unfold eval.orders.mix_scalar
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_heap_number_view he, okTo_heap_Heap_words_of he, okTo_exact_read he, okTo_exact_read_pair he]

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

theorem okTo_keyed_shape_of (part : Std.Usize) :
    OkTo (eval.keyed.shape_of hp part)
      (eval.keyed.shape_of hp' part) := by
  unfold eval.keyed.shape_of
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_op_cmp he, okTo_orders_sc_kind he]

theorem okTo_keyed_kind_and_start (part : Std.Usize) :
    OkTo (eval.keyed.kind_and_start hp part)
      (eval.keyed.kind_and_start hp' part) := by
  unfold eval.keyed.kind_and_start
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_shape_of he]

theorem okTo_keyed_keyed_index_loop0_loop0_body (key : Slice Std.Usize) (ok1 : Bool) (ranges : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop0_loop0.body hp key ok1 ranges k)
      (eval.keyed.keyed_index_loop0_loop0.body hp' key ok1 ranges k) := by
  unfold eval.keyed.keyed_index_loop0_loop0.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_shape_of he]

theorem okTo_keyed_keyed_index_loop0_loop0 (key : Slice Std.Usize) (ok1 : Bool) (ranges : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop0_loop0 hp key ok1 ranges k)
      (eval.keyed.keyed_index_loop0_loop0 hp' key ok1 ranges k) := by
  unfold eval.keyed.keyed_index_loop0_loop0
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_keyed_index_loop0_loop0_body he]

theorem okTo_keyed_keyed_index_loop0_body (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (kt : eval.table.KeyTable) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : alloc.vec.Vec (Option Std.Usize)) (v2 : alloc.vec.Vec (Std.Usize × Std.Usize)) (kt1 : eval.table.KeyTable) (spans : alloc.vec.Vec (Option Std.Usize)) (i : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop0.body hp rows vs kt v v1 v2 kt1 spans i)
      (eval.keyed.keyed_index_loop0.body hp' rows vs kt v v1 v2 kt1 spans i) := by
  unfold eval.keyed.keyed_index_loop0.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_kind_and_start he, okTo_keyed_group_of he, okTo_keyed_check_range_last he, okTo_keyed_keyed_index_loop0_loop0 he, okTo_keyed_hash_points he]

theorem okTo_keyed_keyed_index_loop0 (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (kt : eval.table.KeyTable) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : alloc.vec.Vec (Option Std.Usize)) (v2 : alloc.vec.Vec (Std.Usize × Std.Usize)) (kt1 : eval.table.KeyTable) (spans : alloc.vec.Vec (Option Std.Usize)) (i : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop0 hp rows vs kt v v1 v2 kt1 spans i)
      (eval.keyed.keyed_index_loop0 hp' rows vs kt v v1 v2 kt1 spans i) := by
  unfold eval.keyed.keyed_index_loop0
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_keyed_index_loop0_body he]

theorem okTo_keyed_keyed_index_loop1_loop0_body (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (p : Std.Usize) (members : alloc.vec.Vec Std.Usize) (starts : alloc.vec.Vec Std.Usize) (m : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop1_loop0.body hp rows vs p members starts m)
      (eval.keyed.keyed_index_loop1_loop0.body hp' rows vs p members starts m) := by
  unfold eval.keyed.keyed_index_loop1_loop0.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_kind_and_start he]

theorem okTo_keyed_keyed_index_loop1_loop0 (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (p : Std.Usize) (members : alloc.vec.Vec Std.Usize) (starts : alloc.vec.Vec Std.Usize) (m : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop1_loop0 hp rows vs p members starts m)
      (eval.keyed.keyed_index_loop1_loop0 hp' rows vs p members starts m) := by
  unfold eval.keyed.keyed_index_loop1_loop0
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_keyed_index_loop1_loop0_body he]

theorem okTo_orders_goes_after (descending : Bool) (a : Std.Usize) (b : Std.Usize) :
    OkTo (eval.orders.goes_after hp descending a b)
      (eval.orders.goes_after hp' descending a b) := by
  unfold eval.orders.goes_after
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_op_cmp he]

theorem okTo_orders_sorted_positions_loop1_loop0_loop0_body (descending : Bool) (vs : Slice Std.Usize) (order : alloc.vec.Vec Std.Usize) (mid : Std.Usize) («end» : Std.Usize) (merged : alloc.vec.Vec Std.Usize) (a : Std.Usize) (b : Std.Usize) :
    OkTo (eval.orders.sorted_positions_loop1_loop0_loop0.body hp descending vs order mid «end» merged a b)
      (eval.orders.sorted_positions_loop1_loop0_loop0.body hp' descending vs order mid «end» merged a b) := by
  unfold eval.orders.sorted_positions_loop1_loop0_loop0.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_goes_after he]

theorem okTo_orders_sorted_positions_loop1_loop0_loop0 (descending : Bool) (vs : Slice Std.Usize) (order : alloc.vec.Vec Std.Usize) (merged : alloc.vec.Vec Std.Usize) (mid : Std.Usize) («end» : Std.Usize) (a : Std.Usize) (b : Std.Usize) :
    OkTo (eval.orders.sorted_positions_loop1_loop0_loop0 hp descending vs order merged mid «end» a b)
      (eval.orders.sorted_positions_loop1_loop0_loop0 hp' descending vs order merged mid «end» a b) := by
  unfold eval.orders.sorted_positions_loop1_loop0_loop0
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sorted_positions_loop1_loop0_loop0_body he]

theorem okTo_orders_sorted_positions_loop1_loop0_body (descending : Bool) (vs : Slice Std.Usize) (n : Std.Usize) (order : alloc.vec.Vec Std.Usize) (width : Std.Usize) (merged : alloc.vec.Vec Std.Usize) (start : Std.Usize) :
    OkTo (eval.orders.sorted_positions_loop1_loop0.body hp descending vs n order width merged start)
      (eval.orders.sorted_positions_loop1_loop0.body hp' descending vs n order width merged start) := by
  unfold eval.orders.sorted_positions_loop1_loop0.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sorted_positions_loop1_loop0_loop0 he]

theorem okTo_orders_sorted_positions_loop1_loop0 (descending : Bool) (vs : Slice Std.Usize) (n : Std.Usize) (order : alloc.vec.Vec Std.Usize) (width : Std.Usize) (merged : alloc.vec.Vec Std.Usize) (start : Std.Usize) :
    OkTo (eval.orders.sorted_positions_loop1_loop0 hp descending vs n order width merged start)
      (eval.orders.sorted_positions_loop1_loop0 hp' descending vs n order width merged start) := by
  unfold eval.orders.sorted_positions_loop1_loop0
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sorted_positions_loop1_loop0_body he]

theorem okTo_orders_sorted_positions_loop1_body (descending : Bool) (vs : Slice Std.Usize) (n : Std.Usize) (order : alloc.vec.Vec Std.Usize) (width : Std.Usize) :
    OkTo (eval.orders.sorted_positions_loop1.body hp descending vs n order width)
      (eval.orders.sorted_positions_loop1.body hp' descending vs n order width) := by
  unfold eval.orders.sorted_positions_loop1.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sorted_positions_loop1_loop0 he]

theorem okTo_orders_sorted_positions_loop1 (descending : Bool) (vs : Slice Std.Usize) (n : Std.Usize) (order : alloc.vec.Vec Std.Usize) (width : Std.Usize) :
    OkTo (eval.orders.sorted_positions_loop1 hp descending vs n order width)
      (eval.orders.sorted_positions_loop1 hp' descending vs n order width) := by
  unfold eval.orders.sorted_positions_loop1
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sorted_positions_loop1_body he]

theorem okTo_orders_sorted_positions (descending : Bool) (vs : Slice Std.Usize) :
    OkTo (eval.orders.sorted_positions hp descending vs)
      (eval.orders.sorted_positions hp' descending vs) := by
  unfold eval.orders.sorted_positions
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_orders_sorted_positions_loop1 he]

theorem okTo_keyed_keyed_index_loop1_body (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (spans : alloc.vec.Vec (Option Std.Usize)) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (g : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop1.body hp rows vs spans v g)
      (eval.keyed.keyed_index_loop1.body hp' rows vs spans v g) := by
  unfold eval.keyed.keyed_index_loop1.body
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_keyed_index_loop1_loop0 he, okTo_orders_sorted_positions he]

theorem okTo_keyed_keyed_index_loop1 (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (spans : alloc.vec.Vec (Option Std.Usize)) (g : Std.Usize) :
    OkTo (eval.keyed.keyed_index_loop1 hp rows vs v spans g)
      (eval.keyed.keyed_index_loop1 hp' rows vs v spans g) := by
  unfold eval.keyed.keyed_index_loop1
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_keyed_index_loop1_body he]

theorem okTo_keyed_keyed_index (rows : Slice eval.heap.Row) (vs : Slice Std.Usize) :
    OkTo (eval.keyed.keyed_index hp rows vs)
      (eval.keyed.keyed_index hp' rows vs) := by
  unfold eval.keyed.keyed_index
  okto [okTo_cell he, okTo_words he, okTo_ids he, okTo_rows he, okTo_dims he, okTo_keyed_keyed_index_loop0 he, okTo_keyed_keyed_index_loop1 he]

end KeyedIndex

end Lemma.Link.HeapSpec
