module
public import Proofs.Query.StableWidening
public import Proofs.Query.StableWideQueryCost
public import Proofs.Query.RequiredNeeds

/-! Every structural dependency of widening viability fits the set
already charged by the widening work formula. -/

@[expose] public section
namespace Lemma.Ir

open Lemma.Link Lemma.Link.WorldEnsure Lemma.Link.RequiredLoop Lemma.Size
open Lemma.Ir.RequiredRule

variable {c : Ctx} {π σ : Place} {es : List Entry}

theorem WideCan.dependencies (setup : Setup c c.ann) (law : TotalLaw c es)
    (entry : HasEntry es π)
    (path : Relation.ReflTransGen (Needs c (WideReceiver c c.ann)) π σ) :
    MadeP (c.widening c.ann) c.ann π.frame.start σ := by
  apply (seen_wide wide_table).made
  induction path with
  | refl =>
    obtain ⟨e,he,rfl⟩ := entry
    exact ⟨wide_good (QueryDepthW.Rank.answer_good_widening setup _ law e he),
      Works.hold_start (fun i h => .start h) fun Φ op t j h => .start h⟩
  | tail _ edge ih =>
    exact needs_made (stage_wide setup).fam wide_table rfl ih
      (needs_map (fun _ _ _ _ _ _ _ out => (Late.mayOut_whole _).mpr out) edge)

theorem WideCan.dependency_count (setup : Setup c c.ann) (law : TotalLaw c es)
    (entry : HasEntry es π) :
    let deps := {σ | Relation.ReflTransGen (Needs c (WideReceiver c c.ann)) π σ}
    deps.Finite ∧ deps.ncard ≤ (c.widening c.ann).places c.ann π.frame.start := by
  have fin := (countable_wide setup π.frame).places
  have sub : {σ | Relation.ReflTransGen (Needs c (WideReceiver c c.ann)) π σ} ⊆
      {σ | MadeP (c.widening c.ann) c.ann π.frame.start σ} :=
    fun _ => WideCan.dependencies setup law entry
  exact ⟨fin.subset sub,Set.ncard_le_ncard sub fin⟩

theorem WideCan.place_budget (c : Ctx) (π : Place) :
    4 * (c.widening c.ann).places c.ann π.frame.start + 2 ≤ wideningCost c π := by
  simp only [wideningCost,traversalCost,closeAdds]
  omega

theorem WideCan.not_row {p : Place} (good : GoodP (c.widening c.ann) c.ann p) :
    ¬ AtRow p := by
  cases p
  obtain ⟨-,h⟩ := good
  cases h with
  | mk hi => exact CleanEntry.goodI_not_starts id hi

/-- Each outstanding dependency is strictly below its caller. The row
alternative of the accepting solver cannot arise in this world. -/
theorem WideCan.descends (setup : Setup c c.ann)
    (good : GoodP (c.widening c.ann) c.ann π)
    (edge : Needs c (WideReceiver c c.ann) π σ) :
    GoodP (c.widening c.ann) c.ann σ ∧
    μ (c.widening c.ann) c.ann σ < μ (c.widening c.ann) c.ann π := by
  obtain ⟨g,f⟩ := needs_good (stage_wide setup).fam rfl (wide_good good)
    (needs_map (fun _ _ _ _ _ _ _ out => (Late.mayOut_whole _).mpr out) edge)
  have gs := Late.goodP_whole.mp g
  exact ⟨gs,f.resolve_left (WideCan.not_row gs)⟩

theorem WideCan.stack_budget (C : Caps) (e q t P N W K Q : Nat) (one : 1 ≤ P) :
    roundSteps P C.insts ≤ roundAdds C e q t P N W K Q := by
  have cap : 3 * C.insts + 7 ≤ stepAdds C e q t P N W K := by
    unfold stepAdds advanceLen computeLen elementRules
    omega
  have h := Nat.mul_le_mul_left (3 * P) cap
  have i := Nat.mul_le_mul_right C.insts one
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm P 3,Nat.one_mul] at h i
  unfold roundSteps roundAdds
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm P 2]
  omega

end Lemma.Ir
