module
public import Proofs.Steps.KeyedOrders
public import Proofs.Steps.PureSources

/-! `sc_of` and `op_cmp` of `engine/src/core/eval/orders.rs` against `scOf` and `opCmp` (the
specifications of the scalars and their order are in `Proofs.Steps.KeyedOrders`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

open Lemma.Ir.Execution

/-- Arithmetic for an operand comparison is checked in the caller's
history. The returned order agrees with the specified scalar order. -/
def Compared (run : ArithmeticRun (Option math.orders.Order)) (expected : Option Ordering) : Prop :=
  ∃ result events, ArithmeticCall run result events ∧ KdOptOrd result expected

private theorem text_order (heap : eval.heap.Heap) (s t : eval.heap.Span) (ps qs : List Nat)
    (hs : SpanIn heap.words.val s) (ht : SpanIn heap.words.val t)
    (hp : (spanOf heap.words.val s).map (·.val) = ps)
    (hq : (spanOf heap.words.val t).map (·.val) = qs) :
    Compared (fun _ state => do
      let a ← heap.words_of s
      let b ← heap.words_of t
      let o ← eval.orders.compare_texts a b
      ok (.Ok (some o),state)) (some (compare ps qs)) := by
  obtain ⟨a,readA,ha⟩ := spec_imp_exists (words_of_spec heap _ hs)
  obtain ⟨b,readB,hb⟩ := spec_imp_exists (words_of_spec heap _ ht)
  obtain ⟨o,cmp,ho⟩ := spec_imp_exists (kd_compare_texts_spec a b)
  rw [ha,hb,hp,hq] at ho
  exact ⟨some o,[],.pure (by intros; simp only [readA,readB,bind_ok,cmp]),ho⟩

private theorem no_order :
    Compared (fun _ s => ok (.Ok none,s)) none :=
  ⟨none,[],.pure (by intros; rfl),trivial⟩

private theorem bool_order (x y : Bool) :
    Compared (fun _ s =>
      if x = y then ok (.Ok (some math.orders.Order.Equal),s)
      else if x then ok (.Ok (some math.orders.Order.Greater),s)
      else ok (.Ok (some math.orders.Order.Less),s)) (some (compare x y)) := by
  cases x <;> cases y <;>
    first
    | exact ⟨some .Equal,[],.pure (by intros; rfl),by simp [KdOptOrd, OrderingRep]⟩
    | exact ⟨some .Greater,[],.pure (by intros; rfl),by trivial⟩
    | exact ⟨some .Less,[],.pure (by intros; rfl),by trivial⟩

set_option maxHeartbeats 600000 in
theorem s1_op_cmp_checked (heap : eval.heap.Heap) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) :
    Compared (fun slot s => eval.orders.try_op_cmp slot s heap a b) (opCmp x y) := by
  rcases hx with ⟨hl⟩ | ⟨hl,rx,vx,eqx⟩ | ⟨hl,rx,vx,eqx,mx⟩ | ⟨hl,sx,tx⟩ |
    ⟨hl,_,_⟩ | ⟨hl,_,_⟩ | ⟨hl,_⟩ | ⟨hl,_,_,_⟩
  all_goals rcases hy with ⟨hr⟩ | ⟨hr,ry,vy,eqy⟩ | ⟨hr,ry,vy,eqy,my⟩ | ⟨hr,sy,ty⟩ |
    ⟨hr,_,_⟩ | ⟨hr,_,_⟩ | ⟨hr,_⟩ | ⟨hr,_,_,_⟩
  all_goals
    have left := kd_index_cell heap.cells a hl
    have right := kd_index_cell heap.cells b hr
    try casesm* eval.heap.Measure, Meas
  all_goals
    try simp only [CellMeasRep] at *
  all_goals
    subst_vars
    simp [eval.orders.try_op_cmp,eval.orders.number_of,left,right,opCmp,scOf,view,Sc.cmp]
    try first
    | exact no_order
    | exact bool_order _ _
    | exact text_order heap _ _ _ _ sx sy rfl rfl
  all_goals
    obtain ⟨_,first⟩ := rational_checked _ rx vx
    obtain ⟨_,second⟩ := rational_checked _ ry vy
    obtain ⟨o,_,third,order⟩ := compare_checked vx vy
    refine ⟨some o,_,⟨first.writes.append (second.writes.append third.writes),?_⟩,?_⟩
    · intro M trace slot state prior fresh here
      rw [← List.append_assoc]
      apply (first.call fresh here).thenCall
      · intro t call live
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        rw [← List.append_assoc]
        apply (second.call fresh live).thenCall
        · intro u succ here
          simp only [succ,uncurry,bind_ok]
          apply (third.call fresh here).map
          · intro v okCall
            simp [okCall,uncurry]
          · intro v reason failure
            simp [failure,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        · intro u reason failure
          simp [failure,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
      · intro t reason failure
        simp [failure,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
    · have cmp := kd_rational_compare vx vy
      have direct := third.direct
      simp only [math.rationals.compare,direct,uncurry,bind_ok,spec_ok] at cmp
      exact cmp

theorem s1_op_cmp_spec (heap : eval.heap.Heap) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp x y) ⦄ := by
  obtain ⟨o,_,checked,meaning⟩ := s1_op_cmp_checked heap a b x y nodes hx hy
  have call := checked.direct
  simp only [eval.orders.op_cmp,call,uncurry,bind_ok,spec_ok]
  exact meaning

end Lemma.Link
