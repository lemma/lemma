module
public import Proofs.Room.Q39Occs

/-! `plan::room` (`query_room`), the rounds of `region_frames` saturate as the rounds of a step of
the Lean (`regIt_cl`): the Rust holds the weights saturated, and saturating a weight does not change
a saturated sum of products. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem cl_add_cl2 (a b : Nat) : cl (cl a + cl b) = cl (a + b) := cl_add a b

theorem cl_mul_cl2 (a b : Nat) : cl (cl a * cl b) = cl (a * b) := cl_mul a b

theorem cl_add_congr {a b a' b' : Nat} (ha : cl a = cl a') (hb : cl b = cl b') :
    cl (a + b) = cl (a' + b') := by
  rw [← cl_add_cl2, ha, hb, cl_add_cl2]

theorem cl_mul_congr {a b a' b' : Nat} (ha : cl a = cl a') (hb : cl b = cl b') :
    cl (a * b) = cl (a' * b') := by
  rw [← cl_mul_cl2, ha, hb, cl_mul_cl2]

theorem cl_sum_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, cl (f x) = cl (g x)) :
    cl (l.map f).sum = cl (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact cl_add_congr (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem sum_ite_mul_left {α : Type} (l : List α) (c : α → Prop) [DecidablePred c] (a : Nat)
    (b : α → Nat) :
    (l.map fun i => if c i then a * b i else 0).sum = a * (l.map fun i => if c i then b i else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : c x <;> simp [h, Nat.mul_add]

/-- The weight the applications of `p` give `g`, as the Rust holds them. -/
def wSum (sh : List plan.room.Shape) (wt : Nat → Nat → Nat) (p g : Nat) : Nat :=
  ((List.range (appsAt sh p).length).map fun i =>
    if ((appsAt sh p)[i]?.map (·.1.val)) = some g then wt p i else 0).sum

theorem regA_eq (sh : List plan.room.Shape) (wt : Nat → Nat → Nat) (f : Nat → Nat) (p g : Nat) :
    regA sh wt f p g = f p * wSum sh wt p g := by
  unfold regA wSum
  exact sum_ite_mul_left _ _ (f p) (wt p)

/-- The rounds of `region_frames` saturate as the iterates `F` of a step with weights `W` and the
rows `Rm`. -/
theorem regIt_cl (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (wr : Bool)
    (wt : Nat → Nat → Nat) (dd n : Nat) (hn : sh.length = n) (W Rm : Nat → Nat → Nat)
    (hW : ∀ p < n, ∀ g, cl (wSum sh wt p g) = cl (W p g))
    (hR : wr = true → ∀ p < n, ∀ g, ((idsAt rw p).filter (· = g)).length = Rm p g)
    (F : Nat → Nat → Nat) (hF0 : ∀ g, F 0 g = 0)
    (hFs : ∀ k g, F (k + 1) g = (if g = dd then 1 else 0) +
      ((List.range n).map fun p => F k p * W p g + (if wr then F k p * Rm p g else 0)).sum) :
    ∀ k g, cl (regIt sh rw wr wt dd k g) = cl (F k g) := by
  intro k
  induction k with
  | zero => intro g; rw [hF0]; rfl
  | succ k ih =>
    intro g
    rw [hFs]
    show cl (regAcc sh rw wr wt dd (regIt sh rw wr wt dd k) sh.length g) = _
    unfold regAcc
    rw [hn]
    apply cl_add_congr rfl
    apply cl_sum_congr
    intro p hp
    have hp' : p < n := List.mem_range.mp hp
    unfold regP
    rw [regA_eq]
    apply cl_add_congr
    · exact cl_mul_congr (ih p) (hW p hp' g)
    · cases wr with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rw [hR rfl p hp' g, Nat.mul_comm]
        exact cl_mul_congr (ih p) rfl

end Lemma.Link.RoomQ
