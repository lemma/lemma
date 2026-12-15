module
public import Proofs.Steps.SimpleSyntax
public import Proofs.Plan.SameRational

/-! Package S1: equality of the cells of the heap (`engine/src/core/eval/heap.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_same_op (a b : ir.syntax.Op) :
    ir.syntax.same_op a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_op
  cases a <;> cases b <;> simp [ir.syntax.op_number]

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

theorem s1_same_number (a b : eval.heap.NumberDraft) :
    eval.heap.same_number a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold eval.heap.same_number
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      obtain ⟨xn, xd⟩ := x; obtain ⟨yn, yd⟩ := y
      by_cases h : xn = yn <;> simp [h]
    | Large _ _ _ => simp
  | Large s n d =>
    cases b with
    | Small _ => simp
    | Large t m e =>
      by_cases h : s = t
      · simp only [h, ↓reduceIte]
        apply spec_bind (s1_same_words n m)
        intro r1 hr1
        cases r1
        · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
          rintro ⟨-, rfl, -⟩
          exact absurd (hr1.mpr rfl) (by simp)
        · simp only [↓reduceIte]
          apply spec_mono (s1_same_words d e)
          intro r2 hr2
          rw [hr2]
          have hnm : n = m := Slice.ext _ _ (hr1.mp rfl)
          subst hnm
          rw [← Slice.eq_iff]
          constructor
          · intro hde; rw [hde]
          · intro hq; cases hq; rfl
      · simp [h]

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

theorem s1_same_bind (a b : eval.heap.Bind) :
    eval.heap.same_bind a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold eval.heap.same_bind
  obtain ⟨t1, p1, o1⟩ := a
  obtain ⟨t2, p2, o2⟩ := b
  by_cases h1 : t1 = t2 <;> by_cases h2 : p1 = p2 <;> simp [h1, h2]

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
        (if x.key_start = y.key_start then ok (decide (x.key_len = y.key_len)) else ok false)
        else ok false) s i := by
    intro s i
    unfold eval.heap.same_rows_loop.body s1_same_body
    simp
  simp only [hb]
  have := s1_same_start a b (fun x y => if x.instance = y.instance then
        (if x.key_start = y.key_start then ok (decide (x.key_len = y.key_len)) else ok false)
        else ok false) (fun x y => x = y) (by
      intro x y
      cases x; cases y
      rename_i i1 s1 l1 i2 s2 l2
      by_cases h1 : i1 = i2 <;> by_cases h2 : s1 = s2 <;> simp [h1, h2])
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

end Lemma.Link
