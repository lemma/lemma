module
public import Proofs.F1.PrimitiveCalls
public import Proofs.Steps.ReplayReaders
public import Proofs.F1.Units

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

/-! ## Cells -/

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

theorem runs_value_of_operand (op : primitives.Operand) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.value_of_operand h op)
      (fun h => eval.cells.value_of_operand h op) G (fun _ => True) := by
  simp only [primitive_value]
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

theorem runs_member_place' (i l e : Usize) (G : eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.cells.member_place h i l e)
      (fun h => eval.cells.member_place h i l e) G (fun _ => True) := by
  unfold eval.cells.member_place
  exact runs_mbind_u (runs_make_frame _ _ _) (fun _ => runs_pair _ G)

/-! ## Outcomes -/

theorem runs_subject (ctx : eval.context.Ctx) (f : Usize) (G : Usize × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.subject ctx h f) (fun h => eval.outcomes.subject ctx h f) G
      (fun _ => True) := by
  simp only [eval.outcomes.subject,eval.outcomes.subject_owner,Std.bind_assoc]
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
  simp only [primitive_requirement]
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
  simp only [primitive_call]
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
  exact runs_pbind (fun _ _ => by
    simp only [uncurry]
    exact runs_intern _ G)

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

private def sizeReplay (ctx : eval.context.Ctx) (names : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome) (pl : alloc.vec.Vec eval.outcome.Place) (i : Usize)
    (h : eval.heap.Heap) : Result (alloc.vec.Vec eval.outcome.Place × eval.heap.Heap) :=
  Std.bind (eval.units.try_size_places_loop plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      ctx.program ctx.annotations ctx.tables ctx.request h names os () pl i)
    (fun r => match r.1 with
      | .Ok places => ok (places,r.2.1)
      | .Err _ => fail .panic)

private theorem runs_size_loop (ctx : eval.context.Ctx) (names : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome) (pl : alloc.vec.Vec eval.outcome.Place) (i : Usize)
    (G : alloc.vec.Vec eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (sizeReplay ctx names os pl i) (sizeReplay ctx names os pl i) G (fun _ => True) := by
  unfold sizeReplay
  by_cases hi : i < Slice.len names
  · by_cases hi2 : i < Slice.len os
    · have again : ∀ (next : alloc.vec.Vec eval.outcome.Place) (j : Usize), i + 1#usize = ok j →
          Runs nodes (sizeReplay ctx names os next j) (sizeReplay ctx names os next j) G
            (fun _ => True) := by
        intro next j inc
        exact runs_size_loop ctx names os next j G
      simp only [F1.size_places_unroll _ _ _ _ _ _ _ _ _ _ i,
        eval.units.try_size_places_loop.body,hi,hi2,↓reduceIte,Std.bind_assoc]
      refine runs_pbind (fun nm _ => runs_pbind (fun o _ => ?_))
      obtain ⟨m,u⟩ := nm
      cases o with
      | Violation v =>
        simp only [eval.units.size_place,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]
        exact runs_pbind (again pl)
      | Val v =>
        simp only [eval.units.size_place,Std.bind_assoc]
        refine runs_rbind_u (reads_instance_of_value v _) (fun o1 _ => ?_)
        cases o1 with
        | none =>
          simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]
          exact runs_pbind (again pl)
        | some j =>
          simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer,
            plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          let k := fun (id : Usize) (h : eval.heap.Heap) => do
            let e ← ctx.size_of_expr m u
            let next ← pl.push ⟨id,e⟩
            let off ← i + 1#usize
            sizeReplay ctx names os next off h
          refine runs_mbind_u (K0 := k) (K1 := k) (runs_make_frame j none _) (fun id => ?_)
          unfold k
          exact runs_pbind (fun _ _ => runs_pbind (fun next _ => runs_pbind (again next)))
    · simp only [F1.size_places_unroll _ _ _ _ _ _ _ _ _ _ i,
        eval.units.try_size_places_loop.body,hi,hi2,↓reduceIte,bind_ok]
      exact runs_pair _ G
  · simp only [F1.size_places_unroll _ _ _ _ _ _ _ _ _ _ i,
      eval.units.try_size_places_loop.body,hi,↓reduceIte,bind_ok]
    exact runs_pair _ G
termination_by names.val.length - i.val
decreasing_by exact slice_step_lt (k := 0) hi inc

theorem runs_size_places (ctx : eval.context.Ctx) (names : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome)
    (G : alloc.vec.Vec eval.outcome.Place × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.units.size_places ctx h names os)
      (fun h => eval.units.size_places ctx h names os) G (fun _ => True) := by
  simp only [eval.units.size_places,eval.units.try_size_places,

    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  exact runs_size_loop ctx names os (alloc.vec.Vec.new _) 0#usize G

theorem runs_supplied_out (ctx : eval.context.Ctx) (f : Usize) (n : math.rationals.Rational)
    (exps : Slice I64) (dim : Slice (Usize × I64)) (vs : Slice Usize)
    (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.units.supplied_out ctx h f n exps dim vs)
      (fun h => eval.units.supplied_out ctx h f n exps dim vs) G (fun _ => True) := by
  simp only [eval.units.supplied_out,eval.units.try_convert,eval.units.try_calculate,
    Std.bind_assoc]
  refine runs_rbind_u (reads_sizes_of vs _ _) (fun o _ => ?_)
  obtain ⟨result,host⟩ := o
  cases result with
  | Err reason =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,eval.units.direct_conversion,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact runs_fail _ _ _ _
  | Ok sizes =>
    cases sizes with
    | none =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,eval.units.direct_conversion]
      exact runs_pair none G
    | some sizes =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
      refine runs_pbind (fun p _ => ?_)
      obtain ⟨result,host⟩ := p
      cases result with
      | Err reason =>
        simp [uncurry,eval.units.direct_conversion,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        exact runs_fail _ _ _ _
      | Ok product =>
        cases product with
        | Done p =>
          simp only [bind_ok,
            core.option.Option.is_some,Option.isSome,↓reduceIte,Std.bind_assoc]
          refine runs_pbind (fun empty _ => ?_)
          cases empty <;> simp only [Bool.false_eq_true,↓reduceIte,
            plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,Std.bind_assoc]
          all_goals refine runs_pbind (fun x _ => ?_)
          · convert runs_mbind_u (nodes := nodes) (runs_intern (.Amount x (.Dimension dim)) _)
              (fun id => runs_pair (some (.Val id)) G) using 1 <;>
              (funext h; congr 1; funext z; cases z; simp [uncurry,eval.units.direct_conversion])
          · convert runs_mbind_u (nodes := nodes) (runs_intern (.Amount x .Ratio) _)
              (fun id => runs_pair (some (.Val id)) G) using 1 <;>
              (funext h; congr 1; funext z; cases z; simp [uncurry,eval.units.direct_conversion])
        | Fails op =>
          simp only [uncurry,bind_ok,
            plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,Std.bind_assoc]
          convert runs_mbind_u (nodes := nodes) (runs_raise ctx f (.WithinExactLimit op) _)
            (fun o => runs_pair (some o) G) using 1 <;>
            (funext h; congr 1; funext z; cases z; simp [uncurry,eval.units.direct_conversion])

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
  simp only [eval.given.reads_ratio,eval.given.try_supplied_ratio,Std.bind_assoc]
  refine runs_pbind (fun _ _ => runs_pbind (fun r _ => ?_))
  obtain ⟨result,host⟩ := r
  cases result with
  | Err reason =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact runs_fail _ _ _ _
  | Ok result =>
    cases result
    · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,Std.bind_assoc]
      exact runs_pbind (fun number _ => runs_mbind_u (runs_intern (.Amount number .Ratio) _)
        (fun i => runs_pair (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val i)) G))
    · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,Std.bind_assoc]
      exact runs_mbind_u (runs_raise ctx _ _ _) (fun _ => runs_pair _ G)

end Lemma.Link.Replay
