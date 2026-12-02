module
public import Proofs.Heap.Mono
public import Proofs.Steps.SimpleSameHeap
public import Proofs.Steps.SimpleSyntax

/-! The comparison of the cells of the heap says `true` exactly when the cells are equal, for cells
whose numbers are valid. (The comparisons of ids, words, dimensions, types, measures, rows, arguments
and binds are `s1_*` of `Proofs.Steps.SimpleSame*`.) -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-- The numbers of a requirement are valid. -/
def ReqValid : eval.heap.Req → Prop
  | .ScalePositive _ _ q => Rational.Valid q
  | _ => True

theorem lift_decide (p : Prop) [Decidable p] :
    lift (decide p) ⦃ r => r = true ↔ p ⦄ := by
  simp [lift]

/-- A comparison that is a conjunction of two. -/
theorem and_step {P Q : Prop} {m n : Result Bool} (hm : m ⦃ r => r = true ↔ P ⦄)
    (hn : P → n ⦃ r => r = true ↔ Q ⦄) :
    (do let b ← m; if b = true then n else ok false) ⦃ r => r = true ↔ P ∧ Q ⦄ := by
  apply spec_bind hm
  intro b hb
  by_cases h : b = true
  · simp only [h, ite_true]
    exact spec_mono (hn (hb.mp h)) (fun r hr => by rw [hr]; exact ⟨fun hq => ⟨hb.mp h, hq⟩, fun h => h.2⟩)
  · have hb' : b = false := by simpa using h
    subst hb'
    simp only [Bool.false_eq_true, ite_false, spec_ok]
    constructor
    · intro h0; exact absurd h0 (by simp)
    · intro hp; exact absurd (hb.mpr hp.1) h

theorem vec_spec {α : Type} {f : Slice α → Slice α → Result Bool}
    (h : ∀ a b, f a b ⦃ r => r = true ↔ a.val = b.val ⦄) (x y : alloc.vec.Vec α) :
    f (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y) ⦃ r => r = true ↔ x = y ⦄ :=
  spec_mono (h _ _) (fun _ hr => hr.trans (s1_vec_eq x y))

theorem same_req_spec (a b : eval.heap.Req) (ha : ReqValid a) (hb : ReqValid b) :
    eval.heap.same_req a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [eval.heap.same_req]
  · exact s1_same_ty _ _
  · exact lift_decide _
  · refine spec_mono (and_step (s1_same_op _ _) fun _ => s1_same_ids _ _) (fun r hr => ?_)
    rw [hr, s1_vec_eq]
  · exact s1_same_op _ _
  · refine spec_mono (and_step (s1_same_op _ _) fun _ => s1_same_ids _ _) (fun r hr => ?_)
    rw [hr, s1_vec_eq]
  · refine spec_mono (and_step (lift_decide _) fun _ =>
      and_step (lift_decide _) fun _ => s1_same_number ha hb) (fun r hr => ?_)
    exact hr
  · exact lift_decide _
  · refine spec_mono (s1_same_ids _ _) (fun r hr => ?_)
    rw [hr, s1_vec_eq]
  · exact lift_decide _
  · refine spec_mono (and_step (s1_same_ids _ _) fun _ => s1_same_ids _ _) (fun r hr => ?_)
    rw [hr, s1_vec_eq, s1_vec_eq]
  · refine spec_mono (and_step (lift_decide _) fun _ => s1_same_ids _ _) (fun r hr => ?_)
    rw [hr, s1_vec_eq]

theorem reqValid_of {n : Usize} {r : eval.heap.Req} (h : CellValid (.Source n r)) : ReqValid r := by
  cases r <;> exact h

theorem same_cell_spec (a b : eval.heap.Cell) (ha : CellValid a) (hb : CellValid b) :
    eval.heap.same_cell a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [eval.heap.same_cell]
  · exact spec_mono (and_step (lift_decide _) fun _ => s1_same_seg _ _) (fun r hr => by
      rw [hr])
  · simp [core.cmp.impls.PartialEqBool.eq]
  · exact s1_same_number ha hb
  · refine spec_mono (and_step (s1_same_number ha hb) fun _ => s1_same_meas _ _) (fun r hr => ?_)
    exact hr
  · exact vec_spec s1_same_words _ _
  · exact and_step (lift_decide _) fun _ => lift_decide _
  · exact vec_spec s1_same_ids _ _
  · exact lift_decide _
  · exact vec_spec s1_same_rows _ _
  · exact lift_decide _
  · exact and_step (lift_decide _) fun _ => lift_decide _
  · exact and_step (lift_decide _) fun _ => and_step (lift_decide _) fun _ => vec_spec s1_same_args _ _
  · exact and_step (lift_decide _) fun _ => and_step (vec_spec s1_same_binds _ _) fun _ => s1_same_option _ _
  · exact and_step (lift_decide _) fun _ => and_step (s1_same_option _ _) fun _ => vec_spec s1_same_enclosing _ _
  · exact and_step (lift_decide _) fun _ => same_req_spec _ _ (reqValid_of ha) (reqValid_of hb)

end Lemma.Link.HeapSpec
