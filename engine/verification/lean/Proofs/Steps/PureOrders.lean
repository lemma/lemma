module
public import Proofs.Steps.ListsWf
public import Proofs.Steps.KeyedOrders
public import Proofs.Steps.PureSources

/-! `sc_of` and `op_cmp` of `engine/src/core/eval/orders.rs` against `scOf` and `opCmp` (the
specifications of the scalars and their order are in `Proofs.Steps.KeyedOrders`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem pure_scOf : Pure.scOf := by
  intro ctx heap c v x _ hv
  obtain ⟨r, hr, h⟩ := s1_spec_exists (kd_sc_of_spec heap v x _ hv)
  refine ⟨r, hr, ?_⟩
  cases r <;> cases hs : scOf x <;> simp_all [KdOptSc]

/-- The number that `number_of` reads of a value: that of its scalar (`scOf`) when it is a number
(`ratio` false) or a ratio (`ratio` true), none otherwise. -/
def S1NumOf (ratio : Bool) : Option Sc → Option ℚ
  | some (.num q) => if ratio then none else some q
  | some (.ratio q) => if ratio then some q else none
  | _ => none

/-- An optional number of the Rust and of the Lean. -/
def S1OptNum (r : Option math.rationals.Rational) (l : Option ℚ) : Prop :=
  match r, l with
  | none, none => True
  | some r, some q => Rational.Valid r ∧ Rational.toQ r = q
  | _, _ => False

theorem s1_number_of_spec (heap : eval.heap.Heap) (i : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap i.val v) (ratio : Bool) :
    eval.orders.number_of heap i ratio ⦃ r => S1OptNum r (S1NumOf ratio (scOf v)) ⦄ := by
  unfold eval.orders.number_of
  cases hv with
  | bool h | radical h | pair h =>
    rw [kd_index_cell _ _ h]
    cases ratio <;> simp [scOf, view, S1NumOf, S1OptNum]
  | num h hr hv hq =>
    rw [kd_index_cell _ _ h]
    subst hq
    cases ratio
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      step with rational_spec heap hr as ⟨q, hq⟩
      subst hq
      simp [scOf, view, S1NumOf, S1OptNum, hv]
    · simp [scOf, view, S1NumOf, S1OptNum]
  | @amt _ x r m q n h hr hv hq hm =>
    rw [kd_index_cell _ _ h]
    subst hq
    cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> cases ratio
    · simp [scOf, view, S1NumOf, S1OptNum]
    · simp only [↓reduceIte, bind_ok]
      step with rational_spec heap hr as ⟨q, hq⟩
      subst hq
      simp [scOf, view, S1NumOf, S1OptNum, hv]
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      step with rational_spec heap hr as ⟨q, hq⟩
      subst hq
      simp [scOf, view, S1NumOf, S1OptNum, hv]
    · simp [scOf, view, S1NumOf, S1OptNum]
  | text h hs hp =>
    rw [kd_index_cell _ _ h]
    cases ratio <;> simp [scOf, view, S1NumOf, S1OptNum]
  | range h _ _ =>
    rw [kd_index_cell _ _ h]
    cases ratio <;> simp [scOf, view, S1NumOf, S1OptNum]
  | list h _ _ =>
    rw [kd_index_cell _ _ h]
    cases ratio <;> simp [scOf, view, S1NumOf, S1OptNum]
  | inst h _ =>
    rw [kd_index_cell _ _ h]
    cases ratio <;> simp [scOf, view, S1NumOf, S1OptNum]
  | keyed h _ _ _ =>
    rw [kd_index_cell _ _ h]
    cases ratio <;> simp [scOf, view, S1NumOf, S1OptNum]

/-- The order of two numbers that `number_of` read is that of `opCmp` when both are numbers of
one kind (`ratio` says which), and none when one of them is not. -/
theorem s1_numbers_cmp {x y : Value} (ratio : Bool)
    (hk : ∀ a b, S1NumOf ratio (scOf x) = some a → S1NumOf ratio (scOf y) = some b →
      opCmp x y = some (compare a b))
    (hn : (S1NumOf ratio (scOf x) = none ∨ S1NumOf ratio (scOf y) = none) → opCmp x y = none)
    {o o1 : Option math.rationals.Rational} (ho : S1OptNum o (S1NumOf ratio (scOf x)))
    (ho1 : S1OptNum o1 (S1NumOf ratio (scOf y))) :
    (match (generalizing := false) o with
      | none => ok none
      | some x =>
        match (generalizing := false) o1 with
        | none => ok none
        | some y => do
          let o2 ← math.rationals.compare x y
          ok (some o2) : Result (Option math.orders.Order)) ⦃ r => KdOptOrd r (opCmp x y) ⦄ := by
  cases o with
  | none =>
    cases h : S1NumOf ratio (scOf x) with
    | none => simp [hn (Or.inl h), KdOptOrd]
    | some _ => rw [h] at ho; simp [S1OptNum] at ho
  | some r =>
    cases h : S1NumOf ratio (scOf x) with
    | none => rw [h] at ho; simp [S1OptNum] at ho
    | some a =>
      rw [h] at ho
      obtain ⟨hv, rfl⟩ := ho
      cases o1 with
      | none =>
        cases h1 : S1NumOf ratio (scOf y) with
        | none => simp [hn (Or.inr h1), KdOptOrd]
        | some _ => rw [h1] at ho1; simp [S1OptNum] at ho1
      | some r1 =>
        cases h1 : S1NumOf ratio (scOf y) with
        | none => rw [h1] at ho1; simp [S1OptNum] at ho1
        | some b =>
          rw [h1] at ho1
          obtain ⟨hv1, rfl⟩ := ho1
          simp only
          step with kd_rational_compare hv hv1 as ⟨c, hc⟩
          rw [hk _ _ h h1]
          exact hc

theorem s1_text_cmp (heap : eval.heap.Heap) (s t : eval.heap.Span) (ps qs : List Nat)
    (hs : SpanIn heap.words.val s) (ht : SpanIn heap.words.val t)
    (hp : (spanOf heap.words.val s).map (·.val) = ps)
    (hq : (spanOf heap.words.val t).map (·.val) = qs) :
    (do
      let s1 ← eval.heap.Heap.words_of heap s
      let s2 ← eval.heap.Heap.words_of heap t
      let o ← eval.orders.compare_texts s1 s2
      ok (some o) : Result (Option math.orders.Order)) ⦃ r =>
        KdOptOrd r (opCmp (.text ps) (.text qs)) ⦄ := by
  step with words_of_spec heap _ hs as ⟨w, hw⟩
  step with words_of_spec heap _ ht as ⟨w1, hw1⟩
  step with kd_compare_texts_spec w w1 as ⟨o, ho⟩
  rw [hw, hw1, hp, hq] at ho
  simpa [opCmp, scOf, view, Sc.cmp, KdOptOrd] using ho

theorem s1_bool_cmp (x y : Bool) :
    (if x = y then ok (some math.orders.Order.Equal)
      else if x then ok (some math.orders.Order.Greater)
      else ok (some math.orders.Order.Less) : Result (Option math.orders.Order)) ⦃ r =>
        KdOptOrd r (opCmp (.bool x) (.bool y)) ⦄ := by
  cases x <;> cases y <;> simp [opCmp, scOf, view, Sc.cmp, KdOptOrd, OrderingRep,
    show compare false true = .lt by decide, show compare true false = .gt by decide]

private theorem compare_symbolic_spec {heap : eval.heap.Heap} {a b : Usize} {x y : Value}
    {nodes : List ir.program.Node} (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.compare_symbolic heap a b ⦃ r => KdOptOrd r (opCmp x y) ⦄ := by
  unfold eval.orders.compare_symbolic
  step with kd_sc_of_spec heap a x nodes hx as ⟨u,hu⟩
  step with kd_sc_of_spec heap b y nodes hy as ⟨v,hv⟩
  unfold opCmp
  cases h : scOf x <;> cases k : scOf y <;> cases u <;> cases v <;>
    simp [h,k,KdOptSc,KdOptOrd] at hu hv ⊢
  exact kd_sc_cmp_spec hu hv

/-- `op_cmp` of a value of the form `.bool b0` and a value. -/
theorem s1_op_cmp_bool (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {b0 : Bool} (h : heap.cells.val[a.val]? = some (.Bool b0))
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.bool b0) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.bool b0) := .bool h
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    exact s1_bool_cmp _ _
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.num q0` and a value. -/
theorem s1_op_cmp_num (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {x0 : eval.heap.Number} {r0 : math.rationals.Rational} {q0 : ℚ}
    (h : heap.cells.val[a.val]? = some (.Num x0)) (hr : NumberRep heap x0 r0)
    (hv : Rational.Valid r0) (hq : Rational.toQ r0 = q0)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.num q0) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.num q0) := .num h hr hv hq
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.amt q0 n0` and a value. -/
theorem s1_op_cmp_amt (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {x0 : eval.heap.Number} {r0 : math.rationals.Rational} {m0 : eval.heap.Measure} {q0 : ℚ}
    {n0 : Meas} (h : heap.cells.val[a.val]? = some (.Amount x0 m0)) (hr : NumberRep heap x0 r0)
    (hv : Rational.Valid r0) (hq : Rational.toQ r0 = q0) (hm : CellMeasRep heap m0 n0)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.amt q0 n0) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.amt q0 n0) := .amt h hr hv hq hm
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases m0 <;> cases n0 <;> simp only [CellMeasRep] at hm
  all_goals
    cases hy with
    | radical hr | pair hr =>
      rw [kd_index_cell _ _ hr, bind_ok]
      exact compare_symbolic_spec hx0 hy0
    | bool h' =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | num h' hr' hv' hq' =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
      cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
      all_goals
        rw [kd_index_cell _ _ h']
        simp only [bind_ok]
        step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
        step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
        refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
          simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | text h' hs' hp' =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | range h' _ _ =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | list h' _ _ =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | inst h' _ =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
    | keyed h' _ _ _ =>
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.text ps` and a value. -/
theorem s1_op_cmp_text (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {s0 : eval.heap.Span} {ps : List Nat} (h : heap.cells.val[a.val]? = some (.Text s0))
    (hs : SpanIn heap.words.val s0) (hp : (spanOf heap.words.val s0).map (·.val) = ps)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.text ps) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.text ps) := .text h hs hp
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    exact s1_text_cmp heap _ _ _ _ hs hs' hp hp'
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.range x1 y1` and a value. -/
theorem s1_op_cmp_range (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {a0 b0 : Usize} {x1 y1 : Value} (h : heap.cells.val[a.val]? = some (.Range a0 b0))
    (h1 : ValueRep nodes heap a0.val x1) (h2 : ValueRep nodes heap b0.val y1)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.range x1 y1) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.range x1 y1) := .range h h1 h2
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.list ts` and a value. -/
theorem s1_op_cmp_list (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {s0 : eval.heap.Span} {ts : List Ir.Thunk} (h : heap.cells.val[a.val]? = some (.List s0))
    (hs : SpanIn heap.ids.val s0)
    (ht : List.Forall₂ (ThunkRep nodes heap) (spanIds heap s0) ts)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.list ts) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.list ts) := .list h hs ht
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.inst I` and a value. -/
theorem s1_op_cmp_inst (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {j : Usize} {I : Instance} (h : heap.cells.val[a.val]? = some (.Inst j))
    (hj : InstanceRep nodes heap j.val I)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.inst I) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.inst I) := .inst h hj
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` of a value of the form `.keyed rl` and a value. -/
theorem s1_op_cmp_keyed (heap : eval.heap.Heap) (a b : Usize) (y : Value)
    (nodes : List ir.program.Node) {s0 v0 : eval.heap.Span} {rl : List (Instance × List Value)}
    (h : heap.cells.val[a.val]? = some (.Keyed s0 v0)) (hs : SpanIn heap.rows.val s0)
    (hv0 : SpanIn heap.ids.val v0)
    (hrl : RowsRep nodes heap (spanIds heap v0) (spanOf heap.rows.val s0) rl)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp (.keyed rl) y) ⦄ := by
  have hx0 : ValueRep nodes heap a.val (.keyed rl) := .keyed h hs hv0 hrl
  have hy0 := hy
  unfold eval.orders.op_cmp
  simp only [eval.orders.compare_numbers]
  rw [kd_index_cell _ _ h]
  simp only [bind_ok]
  cases hy with
  | radical hr | pair hr =>
    rw [kd_index_cell _ _ hr, bind_ok]
    exact compare_symbolic_spec hx0 hy0
  | bool h' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | num h' hr' hv' hq' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | @amt _ x' r' m' q' n' h' hr' hv' hq' hm' =>
    cases m' <;> cases n' <;> simp only [CellMeasRep] at hm'
    all_goals
      rw [kd_index_cell _ _ h']
      simp only [bind_ok]
      step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
      step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
      refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
        simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | text h' hs' hp' =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | range h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | list h' _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | inst h' _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]
  | keyed h' _ _ _ =>
    rw [kd_index_cell _ _ h']
    simp only [bind_ok]
    step with s1_number_of_spec heap a _ nodes hx0 _ as ⟨o, ho⟩
    step with s1_number_of_spec heap b _ nodes hy0 _ as ⟨o1, ho1⟩
    refine s1_numbers_cmp _ ?_ ?_ ho ho1 <;>
      simp (config := {contextual := true}) [S1NumOf, scOf, view, opCmp, Sc.cmp]

/-- `op_cmp` reads the values in place: the order of their scalars, `opCmp`. -/
theorem s1_op_cmp_spec (heap : eval.heap.Heap) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) :
    eval.orders.op_cmp heap a b ⦃ r => KdOptOrd r (opCmp x y) ⦄ := by
  have symbolic := compare_symbolic_spec hx hy
  cases hx with
  | radical h | pair h =>
    simp only [eval.orders.op_cmp,kd_index_cell _ _ h,
      kd_index_cell _ b (List.getElem?_eq_getElem (Lists.value_lt hy)),bind_ok]
    exact symbolic
  | bool h => exact s1_op_cmp_bool heap a b y nodes h hy
  | num h hr hv hq => exact s1_op_cmp_num heap a b y nodes h hr hv hq hy
  | amt h hr hv hq hm => exact s1_op_cmp_amt heap a b y nodes h hr hv hq hm hy
  | text h hs hp => exact s1_op_cmp_text heap a b y nodes h hs hp hy
  | range h h1 h2 => exact s1_op_cmp_range heap a b y nodes h h1 h2 hy
  | list h hs ht => exact s1_op_cmp_list heap a b y nodes h hs ht hy
  | inst h hj => exact s1_op_cmp_inst heap a b y nodes h hj hy
  | keyed h hs hv hr => exact s1_op_cmp_keyed heap a b y nodes h hs hv hr hy

theorem pure_opCmp : Pure.opCmp := by
  intro ctx heap c a b x y _ hx hy
  obtain ⟨r, hr, h⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  refine ⟨r, hr, ?_⟩
  cases r <;> cases hs : opCmp x y <;> simp_all [KdOptOrd]

end Lemma.Link
