module
public import Specification.Ir.DecisionSchedule
public import Proofs.Query.DecisionPasses

@[expose] public section

namespace Lemma.Ir.DecisionSchedule

variable {c : Ctx} {A : Annotations} {π : Place} {test : Place → Bool → Key → Bool}
  {paths : List Key} {guards : List Place} {p : Key}

theorem pass_count (π : Place) (guards : List Place) :
    (passes π guards).length = 2 * (guards.length + 1) := by
  unfold passes
  induction guards generalizing π with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append,ih g,List.length_cons]
    simp
    omega

theorem retained (test : Place → Bool → Key → Bool) (paths : List Key) (gs : List Place) :
    (gs.foldl (retain test) paths).Sublist paths := by
  induction gs generalizing paths with
  | nil => exact List.Sublist.refl _
  | cons g gs ih => exact (ih _).trans (List.filter_sublist)

theorem visit_bound (test : Place → Bool → Key → Bool) (paths : List Key) (gs : List Place) :
    visits test paths gs ≤ 2 * paths.length * gs.length := by
  induction gs generalizing paths with
  | nil => simp [visits]
  | cons g gs ih =>
    rw [visits,List.length_cons,Nat.mul_succ,Nat.add_comm]
    have small : (retain test paths g).length ≤ paths.length := List.filter_sublist.length_le
    exact Nat.add_le_add_right ((ih _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 small))) _

theorem survives :
    p ∈ guards.foldl (retain test) paths ↔ p ∈ paths ∧
      ∀ g ∈ guards, test g false p = true ∨ test g true p = true := by
  induction guards generalizing paths with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih]
    simp only [retain,List.mem_filter,Bool.or_eq_true,List.forall_mem_cons,and_assoc]

theorem needed_iff
    (correct : ∀ g ∈ π :: guards, ∀ b, ∀ q ∈ paths, test g b q = true ↔ Witness c A π g b q) :
    p ∈ needed test paths π guards ↔
      p ∈ paths ∧ PatternNeeded c A π {g | g ∈ guards} p := by
  rw [needed,survives,PatternNeeded.decisions]
  refine and_congr_right fun mem => ?_
  have active : insert π {g | g ∈ guards} = {g | g ∈ π :: guards} := by
    ext g
    simp
  rw [active]
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  rw [correct g hg false p mem,correct g hg true p mem]
  unfold Witness
  simp only [and_or_left,exists_or]

end Lemma.Ir.DecisionSchedule
