module
public import Specification.Ir.WalkGrowth
public import Proofs.ExecutionWrites
public import Proofs.Plan.OccWalk

@[expose] public section

namespace Lemma.Ir.Execution
open Lemma.Link

/-- After a pop the remaining visits include every newly pending child.
A reused slot never requires an additional allocation. -/
theorem WalkGrowth.pending_layout {bits stride written high limit : Nat} (g : WalkGrowth)
    (root : Nat) (pending : List (Expr × Bool × Ann))
    (room : limit * stride < 2 ^ (bits - 1))
    (out : written + (pending.flatMap occOf).length ≤ limit) (stack : high ≤ limit) :
    Addressable bits (g.visits stride root written pending.length high (pending.flatMap occOf)) := by
  cases original : pending with
  | nil => simp [WalkGrowth.visits,Addressable]
  | cons item rest =>
    obtain ⟨e,b,a⟩ := item
    let children := kidsOf b a e
    let next := children ++ rest
    have remaining : ((e,b,a) :: rest).flatMap occOf = (e,b,a) :: next.flatMap occOf := by
      rw [List.flatMap_cons,occOf_cons,List.cons_append]
      simp only [next,children,List.flatMap_append]
    rw [original,remaining,List.length_cons] at out
    have lower := flatMap_occOf_length next
    have level : rest.length + (Expr.children b a e).length = next.length := by
      simp [next,children,kidsOf,Nat.add_comm]
    rw [remaining,WalkGrowth.visits,List.length_cons,Nat.add_sub_cancel,level]
    refine Addressable.append (Addressable.append (g.output.push_layout ?_)
      ((g.stack root).writes_layout ?_)) (g.pending_layout root next room (by omega) (by omega))
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room
termination_by (pending.flatMap occOf).length
decreasing_by rw [original,remaining,List.length_cons]; exact Nat.lt_succ_self _

theorem WalkGrowth.roots_layout {bits stride limit : Nat} (g : WalkGrowth)
    (room : limit * stride < 2 ^ (bits - 1)) (index written : Nat)
    (roots : List (Option Nat × Expr × Ann))
    (size : written + (roots.flatMap fun r => Expr.occ r.2.2 r.2.1).length ≤ limit) :
    Addressable bits (g.roots stride index written roots) := by
  induction roots generalizing index written with
  | nil => simp [WalkGrowth.roots,Addressable]
  | cons root rest ih =>
    obtain ⟨label,e,a⟩ := root
    simp only [List.flatMap_cons,List.length_append] at size
    have nonempty : 1 ≤ (Expr.occ a e).length := by
      rw [Expr.occ_eq,occB_unfold]
      simp
    rw [WalkGrowth.roots]
    refine Addressable.append (Addressable.append ((g.stack index).push_layout ?_) ?_)
      (ih _ _ (by omega))
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room
    · have h := g.pending_layout (written := written) (high := 1) index [(e,false,a)] room
      have eq : [(e,false,a)].flatMap occOf = Expr.occ a e := by
        simp [occOf,occB,Expr.occ]
      rw [eq] at h
      exact h (by omega) (by omega)

end Lemma.Ir.Execution
