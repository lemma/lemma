module
public import Proofs.Bounds.GuardActive
public import Proofs.Bounds.GuardCoverage

/-! Only an active parent can contribute reverse edges. Count every
occurrence of its strict arguments, including repetitions, and both
votes for an undecided test. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Aeneas.Std PatternWitness PatternWitness.Work QueryDepthW QueryDepthW.Rank
open Lemma.Size

variable {c : Ctx} {es : List Entry} {d : Region c} {π : Place}

theorem active_edges (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π) :
    activeTraffic d es ≤ (c.possible c.ann).places c.ann π.frame.start * max 4 c.prog.mostParts := by
  unfold activeTraffic
  rw [List.filter_map]
  refine le_trans (traffic_arity (P := c.prog) ?_) ?_
  · intro y mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    have := (List.mem_filter.mp he).1
    obtain ⟨_,_,_,occ⟩ := Works.good_occR (RKA.answer_good_w0 setup law (stepHyp setup) e this)
    exact Program.parts_le (Works.occR_hasExpr occ)
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ (active_count setup law start cover)

theorem active_probes (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π) :
    probeCount d es ≤ (c.possible c.ann).places c.ann π.frame.start := by
  unfold probeCount
  apply made_count setup law start List.filter_sublist
  intro e mem
  obtain ⟨he,act⟩ := List.mem_filter.mp mem
  exact cover e.place (of_decide_eq_true act).1 e he (.inl .refl)

theorem active_scans (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π) :
    let P := (c.possible c.ann).places c.ann π.frame.start
    probeCells d es es.length ≤ P * P := by
  refine le_trans (probeCells_width d es (width := (c.possible c.ann).places c.ann π.frame.start)
    (fun i lt active => scope_count setup law start cover active (i+1))) ?_
  exact Nat.mul_le_mul_left _ (active_probes setup law start cover)

/-- The solver already budgets at least twelve steps per place in
each of its possible rounds. Thus even a scan per active place is
bounded without charging for unrelated entries in the total memo. -/
theorem active_budget (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π) :
    12 * probeCells d es es.length + activeTraffic d es ≤ requiredCost c π := by
  let P := (c.possible c.ann).places c.ann π.frame.start
  let i := (c.possible c.ann).forms c.ann π.frame.start
  let e := 2 + 2 * c.prog.mostParts
  have cost : 12 * P + max 4 c.prog.mostParts ≤ requiredRoundAdds P e i := by
    have part : 12 * P + 1 ≤ roundSteps P i := by
      have := Nat.mul_le_mul_left (3*P) (show 4 ≤ 2*i+4 by omega)
      unfold roundSteps
      omega
    have := Nat.mul_le_mul part (le_refl (requiredStepAdds e i))
    rw [Nat.add_mul,one_mul] at this
    have step := Nat.le_mul_of_pos_right (12 * P)
      (show 0 < requiredStepAdds e i by unfold requiredStepAdds; omega)
    unfold requiredStepAdds e at *
    unfold requiredRoundAdds requiredStepAdds
    omega
  have all := Nat.mul_le_mul (Nat.le_succ P) cost
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm P 12,Nat.mul_assoc] at all
  have sc := active_scans setup law start cover
  have ed := active_edges setup law start cover
  change 12 * _ + _ ≤ 1 + P * requiredEnsureCost c π.frame.start +
    (1 + (P + 1) * requiredRoundAdds P e i)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 12 sc) ed).trans (all.trans ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _)))

end Lemma.Ir.Execution.Conditions
