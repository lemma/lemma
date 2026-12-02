module
public import Proofs.Steps.SimpleSyntax

/-! Package S1: equality of the cells of the heap (`core/src/eval/heap.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_same_op (a b : ir.syntax.Op) :
    ir.syntax.same_op a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_op
  cases a <;> cases b <;> simp [ir.syntax.op_number]

theorem s1_same_number {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    eval.heap.same_number a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold eval.heap.same_number
  obtain ⟨o, ho, hord⟩ := rationals_compare_ok ha hb
  rw [ho]
  cases o <;> simp only [OrderOf] at hord
  · simp only [Std.bind_ok, spec_ok]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; subst h; exact absurd hord (lt_irrefl _)
  · simp only [Std.bind_ok, spec_ok, true_iff]
    exact ha.unique hb hord
  · simp only [Std.bind_ok, spec_ok]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; subst h; exact absurd hord (lt_irrefl _)

theorem s1_same_seg (a b : eval.heap.Seg) :
    eval.heap.same_seg a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [eval.heap.same_seg]

theorem s1_same_option (a b : Option Usize) :
    eval.heap.same_option a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [eval.heap.same_option]

theorem s1_same_words (a b : Slice U32) :
    eval.heap.same_words a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold eval.heap.same_words eval.heap.same_words_loop
  have hb : ∀ s i, eval.heap.same_words_loop.body a b s i =
      s1_same_body a b (fun x y => ok (decide (x = y))) s i := by
    intro s i
    unfold eval.heap.same_words_loop.body s1_same_body
    simp
  simp only [hb]
  have := s1_same_start a b (fun x y => ok (decide (x = y))) (fun x y => x = y)
    (fun x y => by simp)
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

theorem s1_same_enclosing (a b : Slice eval.heap.Enclosing) :
    eval.heap.same_enclosing a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold eval.heap.same_enclosing eval.heap.same_enclosing_loop
  have hb : ∀ s i, eval.heap.same_enclosing_loop.body a b s i =
      s1_same_body a b (fun x y => if x.operator = y.operator then ok (decide (x.position = y.position))
        else ok false) s i := by
    intro s i
    unfold eval.heap.same_enclosing_loop.body s1_same_body
    simp
  simp only [hb]
  have := s1_same_start a b (fun x y => if x.operator = y.operator then ok (decide (x.position = y.position))
        else ok false) (fun x y => x = y) (by
      intro x y
      cases x; cases y
      rename_i o1 p1 o2 p2
      by_cases h : o1 = o2 <;> simp [h])
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

theorem s1_same_binds (a b : Slice eval.heap.Bind) :
    eval.heap.same_binds a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold eval.heap.same_binds eval.heap.same_binds_loop
  have hb : ∀ s i, eval.heap.same_binds_loop.body a b s i =
      s1_same_body a b (fun x y => if x.thunk = y.thunk then
        (if x.position = y.position then ok (decide (x.operator = y.operator)) else ok false)
        else ok false) s i := by
    intro s i
    unfold eval.heap.same_binds_loop.body s1_same_body
    simp
  simp only [hb]
  have := s1_same_start a b (fun x y => if x.thunk = y.thunk then
        (if x.position = y.position then ok (decide (x.operator = y.operator)) else ok false)
        else ok false) (fun x y => x = y) (by
      intro x y
      cases x; cases y
      rename_i t1 p1 o1 t2 p2 o2
      by_cases h1 : t1 = t2 <;> by_cases h2 : p1 = p2 <;> simp [h1, h2])
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

theorem s1_same_args (a b : Slice eval.heap.Arg) :
    eval.heap.same_args a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold eval.heap.same_args eval.heap.same_args_loop
  have hb : ∀ s i, eval.heap.same_args_loop.body a b s i =
      s1_same_body a b (fun x y => if x.label = y.label then ok (decide (x.thunk = y.thunk))
        else ok false) s i := by
    intro s i
    unfold eval.heap.same_args_loop.body s1_same_body
    simp
  simp only [hb]
  have := s1_same_start a b (fun x y => if x.label = y.label then ok (decide (x.thunk = y.thunk))
        else ok false) (fun x y => x = y) (by
      intro x y
      cases x; cases y
      rename_i l1 t1 l2 t2
      by_cases h : l1 = l2 <;> simp [h])
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

theorem s1_same_rows (a b : Slice eval.heap.Row) :
    eval.heap.same_rows a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold eval.heap.same_rows eval.heap.same_rows_loop
  have hb : ∀ s i, eval.heap.same_rows_loop.body a b s i =
      s1_same_body a b (fun x y => if x.instance = y.instance then
        ir.syntax.same_ids (alloc.vec.Vec.deref x.key) (alloc.vec.Vec.deref y.key)
        else ok false) s i := by
    intro s i
    unfold eval.heap.same_rows_loop.body s1_same_body
    simp
  simp only [hb]
  have := s1_same_start a b (fun x y => if x.instance = y.instance then
        ir.syntax.same_ids (alloc.vec.Vec.deref x.key) (alloc.vec.Vec.deref y.key)
        else ok false) (fun x y => x = y) (by
      intro x y
      cases x; cases y
      rename_i i1 k1 i2 k2
      by_cases h : i1 = i2
      · simp only [h, ↓reduceIte]
        apply spec_mono (s1_same_ids _ _)
        intro r hr
        rw [hr, s1_vec_eq]
        simp
      · simp [h])
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

end Lemma.Link
