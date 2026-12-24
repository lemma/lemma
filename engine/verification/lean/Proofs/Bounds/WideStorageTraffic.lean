module
public import Proofs.Bounds.WideStorage

/-! A decision runs restriction and then exclusion. Their reverse lists
are different. Both charge only parents in the settled region. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {d : Region c} {g : Place} {b : Bool}

theorem active_reverse_edges {base same : Place → Bool} {needs : Place → Option (List Place)}
    (unseeded : ∀ y, HasEntry es y → base y = false → d.active y)
    (sub : ∀ y, (edges (needs y)).Sublist (edges (gate c.prog base same b y).inputs)) :
    edgeCount needs (es.map Entry.place) ≤ activeTraffic d es := by
  unfold activeTraffic
  induction es with
  | nil => simp [edgeCount,Conditions.traffic]
  | cons e es ih =>
    have tail := ih fun y ⟨a,mem,eq⟩ => unseeded y ⟨a,List.mem_cons_of_mem _ mem,eq⟩
    simp only [List.map_cons,edgeCount,List.flatMap_cons,List.length_append] at tail ⊢
    by_cases active : d.active e.place
    · rw [List.filter_cons_of_pos (by simp [active])]
      exact Nat.add_le_add ((sub e.place).length_le.trans (gate_edges _)) tail
    · have off : base e.place = true := Bool.eq_true_of_not_eq_false fun clear =>
        active (unseeded _ ⟨e,List.mem_cons_self,rfl⟩ clear)
      have small := (sub e.place).length_le
      simp only [gate,off,↓reduceIte] at small
      change (edges (needs e.place)).length ≤ 0 at small
      rw [List.filter_cons_of_neg (by simp [active]),Nat.eq_zero_of_le_zero small,zero_add]
      exact tail

variable [DecidableEq Place]

theorem wide_restriction_bound (d : Region c) (es : List Entry) (pass : Place × Bool) :
    passEdges c.prog es (wideBit d) pass ≤ activeTraffic d es := by
  apply active_reverse_edges (base := wideBit d) (same := fun y => decide (y ∈ ConditionAt.flags es pass.1))
    (b := pass.2)
  · intro y _ clear
    by_contra absent
    have := (wideBit_spec d y).mpr (.inl absent)
    simp [clear] at this
  · exact fun _ => .refl _

omit [DecidableEq Place] in
theorem wide_exclusion_bound {facts : Facts} {has : Place → Bool}
    (unseeded : ∀ y, HasEntry es y → early facts g b has y = false → d.active y) :
    edgeCount (facts.requires c.prog g b has) (es.map Entry.place) ≤ activeTraffic d es :=
  active_reverse_edges unseeded (exclusion_edges _ _ _ _ _)

abbrev FieldVisit := (Nat × Bool) × Place × Bool

noncomputable def exclusionNeeds (c : Ctx) (facts : Facts) (p : FieldVisit) :=
  facts.requires c.prog p.2.1 p.2.2 (fun y => !labelBit c.prog p.1 y)

noncomputable def fieldEdges (d : Region c) (es : List Entry) (facts : Facts) (p : FieldVisit) :=
  passEdges c.prog es (wideBit d) p.2 +
    edgeCount (exclusionNeeds c facts p) (es.map Entry.place)

noncomputable def fieldTraffic (d : Region c) (es : List Entry) (facts : Facts) (p : FieldVisit) :=
  let needs := exclusionNeeds c facts p
  let places := es.map Entry.place
  passTraffic c.prog es (wideBit d) p.2 +
    notifications (reverseIndex needs places) places.length (start needs (fun _ => 0) places)

theorem field_bound (law : TotalLaw c es) (facts : FieldVisit → Facts) (visits : List FieldVisit)
    (unseeded : ∀ p ∈ visits, ∀ y, HasEntry es y →
      early (facts p) p.2.1 p.2.2 (fun q => !labelBit c.prog p.1 q) y = false → d.active y) :
    let sent := (visits.map fun p => fieldTraffic d es (facts p) p).sum
    let edges := (visits.map fun p => fieldEdges d es (facts p) p).sum
    sent ≤ edges ∧ edges ≤ visits.length * (2 * activeTraffic d es) := by
  constructor
  · exact List.sum_le_sum fun p _ => Nat.add_le_add (pass_bound law _ p.2)
      (notifications_bound _ _ law.1.1)
  · simpa only [List.length_map,smul_eq_mul] using
      List.sum_le_length_nsmul (visits.map fun p => fieldEdges d es (facts p) p)
        (2 * activeTraffic d es) (by
          intro n hn
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
          rw [two_mul]
          exact Nat.add_le_add (wide_restriction_bound d es p.2) (wide_exclusion_bound (unseeded p hp)))

end Lemma.Ir.Execution.Conditions
