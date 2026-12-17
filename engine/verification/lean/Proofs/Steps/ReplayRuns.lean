module
public import Proofs.Steps.ReplayReaders

/-! The functions that change the heap that `reads_elem` calls, below the given paths, as `Runs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

variable {nodes : List ir.program.Node}

/-! ## Composition with no condition on the first function -/

theorem runs_mbind_u {β γ : Type} [HasHeap γ]
    {g0 g1 : eval.heap.Heap → Result (β × eval.heap.Heap)} {Qg : β × eval.heap.Heap → Prop}
    {K0 K1 : β → eval.heap.Heap → Result γ} {G Q : γ → Prop}
    (hg : Runs nodes g0 g1 (fun _ => True) Qg) (hk : ∀ a, Runs nodes (K0 a) (K1 a) G Q) :
    Runs nodes (fun h => Std.bind (g0 h) (uncurry K0))
      (fun h => Std.bind (g1 h) (uncurry K1)) G Q :=
  runs_mbind (Pg := fun _ => True) hg hk (fun _ _ _ _ _ => trivial)

theorem runs_rbind_u {β γ : Type} [HasHeap γ] {g0 g1 : eval.heap.Heap → Result β}
    {Qg : β → Prop} {K0 K1 : β → eval.heap.Heap → Result γ} {G Q : γ → Prop}
    (hg : Reads nodes g0 g1 (fun _ => True) Qg) (hk : ∀ a, Qg a → Runs nodes (K0 a) (K1 a) G Q) :
    Runs nodes (fun h => Std.bind (g0 h) (fun a => K0 a h))
      (fun h => Std.bind (g1 h) (fun a => K1 a h)) G Q :=
  runs_rbind hg hk (fun _ _ _ _ _ _ => trivial)

/-- A leaf that returns the heap it was given. -/
theorem runs_pair {α : Type} (v : α) (G : α × eval.heap.Heap → Prop) :
    Runs nodes (fun h => ok (v, h)) (fun h => ok (v, h)) G (fun _ => True) :=
  runs_ok (fun h => (v, h)) (fun _ _ => ⟨rfl, rfl⟩) G _ (fun _ => trivial)

example (A : Type) (x : eval.heap.Heap × A) (h : eval.heap.Heap) :
    StateHeap.sset x h = (h, x.2) := rfl

/-- A loop whose state is a heap and a rest. -/
theorem runs_loop_h {A β : Type}
    {b0 b1 : eval.heap.Heap × A → Result (ControlFlow (eval.heap.Heap × A) (β × eval.heap.Heap))}
    (m : A → Nat) {G : β × eval.heap.Heap → Prop}
    (hb : ∀ a, Runs nodes (fun h => b0 (h, a)) (fun h => b1 (h, a))
      (DoneP G) (ContLt (fun x' => m x'.2) (m a))) (a : A) :
    Runs nodes (fun h => loop b0 (h, a)) (fun h => loop b1 (h, a)) G (fun _ => True) := by
  intro h0 r H
  refine runs_loop (σ := eval.heap.Heap × A) (fun x => m x.2) (fun _ => rfl) ?_ (h0, a) h0 r H
  rintro ⟨hx, ax⟩
  exact hb ax

/-- A loop whose state is a request, a heap and a rest. -/
theorem runs_loop_ch {A β : Type}
    {b0 b1 : eval.request.Request × eval.heap.Heap × A →
      Result (ControlFlow (eval.request.Request × eval.heap.Heap × A) (β × eval.heap.Heap))}
    (m : A → Nat) {G : β × eval.heap.Heap → Prop}
    (hb : ∀ c a, Runs nodes (fun h => b0 (c, h, a)) (fun h => b1 (c, h, a))
      (DoneP G) (ContLt (fun x' => m x'.2.2) (m a)))
    (c : eval.request.Request) (a : A) :
    Runs nodes (fun h => loop b0 (c, h, a)) (fun h => loop b1 (c, h, a)) G (fun _ => True) := by
  intro h0 r H
  refine runs_loop (σ := eval.request.Request × eval.heap.Heap × A) (fun x => m x.2.2) (fun _ => rfl)
    ?_ (c, h0, a) h0 r H
  rintro ⟨cx, hx, ax⟩
  exact hb cx ax

/-! ## Cells -/

theorem runs_make_instance (d p : Usize) (args : alloc.vec.Vec eval.heap.Arg)
    (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.make_instance h d p args)
      (fun h => eval.cells.make_instance h d p args) G (fun _ => True) := by
  unfold eval.cells.make_instance
  exact runs_intern _ G

theorem runs_make_frame (i : Usize) (o : Option Usize) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.make_frame h i o) (fun h => eval.cells.make_frame h i o) G
      (fun _ => True) := by
  unfold eval.cells.make_frame
  exact runs_intern _ G

theorem runs_value_bool (b : Bool) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.value_bool h b) (fun h => eval.cells.value_bool h b) G
      (fun _ => True) := by
  unfold eval.cells.value_bool
  exact runs_intern _ G

theorem runs_value_inst (i : Usize) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.value_inst h i) (fun h => eval.cells.value_inst h i) G
      (fun _ => True) := by
  unfold eval.cells.value_inst
  exact runs_intern _ G

theorem runs_value_num (q : math.rationals.Rational) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.value_num h q) (fun h => eval.cells.value_num h q) G
      (fun _ => True) := by
  unfold eval.cells.value_num
  exact runs_pbind (fun _ _ => runs_intern _ G)

theorem runs_store (x : math.quadratic.Quadratic) (G : eval.exact.StoredQuadratic × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.exact.store h x) (fun h => eval.exact.store h x) G (fun _ => True) := by
  unfold eval.exact.store
  exact runs_mbind_u (runs_value_num _ _) (fun _ =>
    runs_mbind_u (runs_value_num _ _) (fun _ =>
    runs_mbind_u (runs_value_num _ _) (fun _ => runs_pair _ G)))

theorem runs_store_pair (x : math.biquadratic.Biquadratic) (G : eval.exact.StoredPair × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.exact.store_pair h x) (fun h => eval.exact.store_pair h x) G (fun _ => True) := by
  unfold eval.exact.store_pair
  exact runs_mbind_u (runs_store _ _) (fun _ =>
    runs_mbind_u (runs_value_num _ _) (fun _ =>
    runs_mbind_u (runs_value_num _ _) (fun _ =>
    runs_mbind_u (runs_value_num _ _) (fun _ => runs_pair _ G))))

theorem runs_value_of_operand (op : primitives.Operand) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.value_of_operand h op)
      (fun h => eval.cells.value_of_operand h op) G (fun _ => True) := by
  unfold eval.cells.value_of_operand
  cases op.sc <;> dsimp only
  case Bool b => exact runs_value_bool b G
  case Num q =>
    refine runs_pbind (fun b hb => ?_)
    clear hb
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact runs_pbind (fun _ _ => runs_intern _ G)
    · exact runs_value_num q G
  case Ratio q => exact runs_pbind (fun _ _ => runs_intern _ G)
  case Text s => exact runs_intern _ G
  case Radical x => exact runs_mbind_u (runs_store x _) (fun _ => runs_intern _ G)
  case Pair x => exact runs_mbind_u (runs_store_pair x _) (fun _ => runs_intern _ G)

theorem runs_member_place' (i l e : Usize) (G : eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.member_place h i l e)
      (fun h => eval.cells.member_place h i l e) G (fun _ => True) := by
  unfold eval.cells.member_place
  exact runs_mbind_u (runs_make_frame _ _ _) (fun _ => runs_pair _ G)

/-! ## Outcomes -/

theorem runs_subject (ctx : eval.context.Ctx) (f : Usize) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.subject ctx h f) (fun h => eval.outcomes.subject ctx h f) G
      (fun _ => True) := by
  unfold eval.outcomes.subject
  exact runs_rbind_u (reads_frame_instance f _) (fun i _ =>
    runs_rbind_u (reads_instance_path i _) (fun p _ =>
    runs_rbind_u (reads_instance_definition i _) (fun d _ =>
    runs_rbind_u (reads_frame_owner f _) (fun o _ =>
    runs_pbind (fun m _ =>
    runs_rbind_u (reads_frame_enclosing f _) (fun en _ =>
    runs_intern _ G))))))

theorem runs_source (ctx : eval.context.Ctx) (f : Usize) (r : eval.heap.Requirement)
    (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.source ctx h f r) (fun h => eval.outcomes.source ctx h f r)
      G (fun _ => True) := by
  unfold eval.outcomes.source
  exact runs_mbind_u (runs_subject ctx f _) (fun _ => runs_pbind (fun _ _ => runs_intern _ G))

theorem runs_raise (ctx : eval.context.Ctx) (f : Usize) (r : eval.heap.Requirement)
    (G : eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.raise ctx h f r) (fun h => eval.outcomes.raise ctx h f r)
      G (fun _ => True) := by
  unfold eval.outcomes.raise
  exact runs_mbind_u (runs_source ctx f r _) (fun _ => runs_pbind (fun _ _ =>
    runs_mbind_u (runs_intern _ _) (fun _ => runs_pair _ G)))

theorem runs_cause_requirement (op : ir.syntax.Op) (vs : Slice Usize) (cause : primitives.Cause)
    (G : eval.heap.Requirement × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.cause_requirement h op vs cause)
      (fun h => eval.outcomes.cause_requirement h op vs cause) G (fun _ => True) := by
  unfold eval.outcomes.cause_requirement
  cases cause <;> dsimp only
  case StepNotPositive step =>
    exact runs_mbind_u (runs_value_of_operand step _) (fun _ => runs_pair _ G)
  case OutsideDomain => exact runs_pbind (fun _ _ => runs_pair _ G)
  case PrecisionNotEnough => exact runs_pbind (fun _ _ => runs_pair _ G)
  all_goals exact runs_pair _ G

theorem runs_apply_primitive (op : ir.syntax.Op) (vs : Slice Usize)
    (G : eval.outcomes.Primitive × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.apply_primitive h op vs)
      (fun h => eval.outcomes.apply_primitive h op vs) G (fun _ => True) := by
  unfold eval.outcomes.apply_primitive
  refine runs_rbind_u (reads_applied_to op vs _) (fun a _ => ?_)
  cases a <;> dsimp only
  case Done x => exact runs_mbind_u (runs_value_of_operand x _) (fun _ => runs_pair _ G)
  case Fault cause =>
    exact runs_mbind_u (runs_cause_requirement op vs cause _) (fun _ => runs_pair _ G)
  case Undefined => exact runs_pair _ G

theorem runs_prim_out (ctx : eval.context.Ctx) (f : Usize) (op : ir.syntax.Op) (vs : Slice Usize)
    (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.prim_out ctx h f op vs)
      (fun h => eval.outcomes.prim_out ctx h f op vs) G (fun _ => True) := by
  unfold eval.outcomes.prim_out
  refine runs_mbind_u (runs_apply_primitive op vs _) (fun p => ?_)
  cases p <;> dsimp only
  case Fails req => exact runs_mbind_u (runs_raise ctx f req _) (fun _ => runs_pair _ G)
  all_goals exact runs_pair _ G

/-! ## Orders, lists and units -/

theorem runs_ordered_range (a b : Usize) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.orders.ordered_range h a b)
      (fun h => eval.orders.ordered_range h a b) G (fun _ => True) := by
  unfold eval.orders.ordered_range
  refine runs_rbind_u (reads_op_cmp a b _) (fun o _ => ?_)
  cases o with
  | none => exact runs_intern _ G
  | some o1 =>
    dsimp only
    cases o1 <;> exact runs_intern _ G

theorem runs_range_out (vs : Slice Usize) (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.lists.range_out h vs) (fun h => eval.lists.range_out h vs) G
      (fun _ => True) := by
  unfold eval.lists.range_out
  by_cases hl : Slice.len vs = 2#usize
  · simp only [hl, ↓reduceIte]
    exact runs_pbind (fun _ _ => runs_pbind (fun _ _ =>
      runs_mbind_u (runs_ordered_range _ _ _) (fun _ => runs_pair _ G)))
  · simp only [hl, ↓reduceIte]
    exact runs_pair _ G

theorem runs_size_place (ctx : eval.context.Ctx) (nm : Usize × Usize) (o : eval.outcome.Outcome)
    (G : Option eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.units.size_place ctx h nm o)
      (fun h => eval.units.size_place ctx h nm o) G (fun _ => True) := by
  obtain ⟨i, i1⟩ := nm
  unfold eval.units.size_place
  cases o <;> dsimp only
  case Val v =>
    refine runs_rbind_u (reads_instance_of_value v _) (fun o1 _ => ?_)
    cases o1 with
    | none => exact runs_pair _ G
    | some j =>
      dsimp only
      exact runs_mbind_u (runs_make_frame _ _ _) (fun _ => runs_pbind (fun _ _ => runs_pair _ G))
  case Violation _ => exact runs_pair _ G

theorem runs_size_places (ctx : eval.context.Ctx) (names : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome)
    (G : alloc.vec.Vec eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.units.size_places ctx h names os)
      (fun h => eval.units.size_places ctx h names os) G (fun _ => True) := by
  unfold eval.units.size_places eval.units.size_places_loop
  refine runs_loop_h (fun a : alloc.vec.Vec eval.outcome.Place × Usize =>
    names.val.length + 0 - a.2.val) (fun a => ?_) _
  obtain ⟨places, i⟩ := a
  dsimp only
  unfold eval.units.size_places_loop.body
  by_cases hi : i < Slice.len names
  · simp only [hi, ↓reduceIte]
    by_cases hi2 : i < Slice.len os
    · simp only [hi2, ↓reduceIte]
      refine runs_pbind (fun p _ => runs_pbind (fun o _ =>
        runs_mbind_u (runs_size_place ctx p o _) (fun o1 => runs_pbind (fun _ _ =>
          runs_pbind (fun i3 hi3 => runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => ?_))))))
      exact slice_step_lt hi hi3
    · simp only [hi2, ↓reduceIte]
      exact runs_ok (fun h => ControlFlow.done (places, h)) (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
  · simp only [hi, ↓reduceIte]
    exact runs_ok (fun h => ControlFlow.done (places, h)) (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)

theorem runs_store_scale (x : primitives.Operand) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.units.store_scale h x)
      (fun h => eval.units.store_scale h x) G (fun _ => True) := by
  unfold eval.units.store_scale
  cases x.sc <;> dsimp only
  case Num => exact runs_pbind (fun _ _ => runs_intern _ G)
  all_goals exact runs_value_of_operand x G

theorem reads_scale_product (vs : Slice Usize) (exps : Slice I64)
    (n : Option math.rationals.Rational) (P : eval.units.Scale → Prop) :
    Reads nodes (fun h => eval.units.scale_product h vs exps n)
      (fun h => eval.units.scale_product h vs exps n) P (fun _ => True) := by
  apply reads_of
  intro h0 h r hx H
  have result : OkTo (eval.units.scale_product h0 vs exps n)
      (eval.units.scale_product h vs exps n) := by
    unfold eval.units.scale_product
    refine OkTo.bind (.refl _) (fun _ => OkTo.bind (.refl _) (fun _ => ?_))
    unfold eval.units.scale_product_loop
    refine okTo_loop (fun a => ?_) _
    rcases a with ⟨acc,i⟩
    unfold eval.units.scale_product_loop.body
    dsimp only
    split
    · exact OkTo.bind (.refl _) (fun j => OkTo.bind (okTo_orders_sc_of hx j) (fun _ => .refl _))
    · exact .refl _
  exact result.run _ H

theorem runs_exact_loop (ctx : eval.context.Ctx) (f : Usize) (exps : Slice I64)
    (dim : Slice (Usize × I64)) (vs : Slice Usize) (n : Option math.rationals.Rational)
    (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) (i : Usize) :
    Runs nodes (fun h => eval.units.exact_amount_loop ctx.program ctx.annotations ctx.tables
      ctx.request h f exps dim vs n i) (fun h => eval.units.exact_amount_loop ctx.program
      ctx.annotations ctx.tables ctx.request h f exps dim vs n i) G (fun _ => True) := by
  unfold eval.units.exact_amount_loop
  have eq := funext (fun h => loop.eq_1 (fun j => eval.units.exact_amount_loop.body
    ctx.program ctx.annotations ctx.tables ctx.request h f exps dim vs n j) i)
  rw [eq]
  by_cases hi : i < Slice.len vs
  · simp only [eval.units.exact_amount_loop.body, hi, ↓reduceIte, Std.bind_assoc]
    refine runs_pbind (fun j _ => runs_rbind_u (reads_cell j _) (fun cell _ => ?_))
    refine runs_pbind (fun b _ => ?_)
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    · refine runs_pbind (fun next inc => ?_)
      simp only [bind_ok]
      exact runs_exact_loop ctx f exps dim vs n G next
    · refine runs_rbind_u (reads_scale_product vs exps n _) (fun result _ => ?_)
      cases result <;> simp only [Std.bind_assoc, uncurry, bind_ok]
      · rename_i x
        exact runs_pbind (fun v _ => runs_mbind_u (runs_store_scale { x with dimension := v } _)
          (fun id => runs_pair (some (.Val id)) G))
      · rename_i op cause
        exact runs_mbind_u (runs_cause_requirement op vs cause _) (fun req =>
          runs_mbind_u (runs_raise ctx f req _) (fun o => runs_pair (some o) G))
  · simp only [eval.units.exact_amount_loop.body, hi, ↓reduceIte, bind_ok]
    exact runs_pair _ G
termination_by vs.val.length - i.val
decreasing_by exact slice_step_lt (k := 0) hi inc

theorem runs_supplied_out (ctx : eval.context.Ctx) (f : Usize) (n : math.rationals.Rational)
    (exps : Slice I64) (dim : Slice (Usize × I64)) (vs : Slice Usize)
    (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.units.supplied_out ctx h f n exps dim vs)
      (fun h => eval.units.supplied_out ctx h f n exps dim vs) G (fun _ => True) := by
  unfold eval.units.supplied_out
  refine runs_rbind_u (reads_sizes_of vs _ _) (fun o _ => ?_)
  cases o with
  | none =>
    unfold eval.units.exact_amount
    dsimp only
    split
    · exact runs_pair _ G
    · exact runs_exact_loop ctx f exps dim vs (some n) G _
  | some sizes =>
    dsimp only
    refine runs_pbind (fun p hp => ?_)
    clear hp
    cases p <;> dsimp only
    case Done p1 =>
      exact runs_pbind (fun _ _ => runs_pbind (fun _ _ => runs_pbind (fun _ _ =>
        runs_pbind (fun _ _ => runs_mbind_u (runs_intern _ _) (fun _ => runs_pair _ G)))))
    case Fails op =>
      exact runs_mbind_u (runs_raise ctx f _ _) (fun _ => runs_pair _ G)

/-! ## Given values -/

theorem runs_wrong (ctx : eval.context.Ctx) (s : eval.given.Sup)
    (G : eval.outcome.Stepped × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.given.wrong ctx h s) (fun h => eval.given.wrong ctx h s) G
      (fun _ => True) := by
  unfold eval.given.wrong
  exact runs_pbind (fun _ _ => runs_mbind_u (runs_raise ctx _ _ _) (fun _ => runs_pair _ G))

theorem runs_reads_ratio (ctx : eval.context.Ctx) (s : eval.given.Sup)
    (n : math.rationals.Rational) (u : eval.request.RatioUnit)
    (G : eval.outcome.Stepped × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.given.reads_ratio ctx h s n u)
      (fun h => eval.given.reads_ratio ctx h s n u) G (fun _ => True) := by
  unfold eval.given.reads_ratio
  refine runs_pbind (fun _ _ => runs_mbind_u (runs_value_num _ _) (fun number =>
    runs_pbind (fun _ _ => runs_mbind_u (runs_value_num _ _) (fun size =>
    runs_pbind (fun _ _ => runs_mbind_u (runs_prim_out ctx _ _ _ _) (fun o => ?_))))))
  cases o with
  | none => exact runs_fail _ _ _ _
  | some o1 =>
    dsimp only
    cases o1 with
    | Violation _ => exact runs_pair _ G
    | Val v1 =>
      dsimp only
      refine runs_rbind_u (reads_cell v1 _) (fun c _ => ?_)
      cases c <;> dsimp only
      case Num x =>
        exact runs_rbind_u (reads_rational x _) (fun _ _ => runs_pbind (fun _ _ =>
          runs_mbind_u (runs_intern _ _) (fun _ => runs_pair _ G)))
      all_goals exact runs_fail _ _ _ _

end Lemma.Link.Replay
