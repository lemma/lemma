module
public import Proofs.Bounds.ConditionSpace

/-! A short-circuit schedule for the mandatory decision. It prices the
same restrictions as the specification. A failed negative decision skips
the positive pass. A successful pair ends this guard search. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open PatternWitness PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {es : List Entry} {π : Place} {guards : List Place}
  {base : Place → Bool} {keys : List Key} {answers : Place → RequiredKeys} {P : Program}

/-- Position of the first guard that settles the key, or the number of
guards including the target if all guard pairs fail. -/
def firstPair (P : Program) (es : List Entry) (base : Place → Bool)
    (π : Place) (guards : List Place) :=
  (π :: guards).findIdx fun g =>
    decide (π ∈ restrict P es base g false) && decide (π ∈ restrict P es base g true)

theorem firstPair_complete (off : base π = false) :
    Work.mandatory P es base π guards = false ↔ firstPair P es base π guards = guards.length + 1 := by
  rw [firstPair,← List.length_cons (a := π),List.findIdx_eq_length]
  simp [Work.mandatory,off]

def guardVisits (P : Program) (es : List Entry) (base : Place → Bool)
    (π : Place) (guards : List Place) :=
  if base π then [] else (π :: guards).take (firstPair P es base π guards + 1)

def decisions (P : Program) (es : List Entry) (base : Place → Bool)
    (π : Place) (guards : List Place) :=
  (guardVisits P es base π guards).flatMap fun g =>
    ([(g,false),(g,true)] : List (Place × Bool)).filter fun p =>
      !p.2 || decide (π ∈ restrict P es base p.1 false)

theorem decisions_sublist :
    (decisions P es base π guards).Sublist (DecisionSchedule.passes π guards) := by
  have sub : (guardVisits P es base π guards).Sublist (π :: guards) := by
    unfold guardVisits
    split
    · exact List.nil_sublist _
    · exact List.take_sublist _ _
  exact (List.Sublist.flatMap_right _ (fun _ _ => List.filter_sublist)).trans
    (sub.flatMap fun g => [(g,false),(g,true)])

theorem decisions_count :
    let gs := guardVisits P es base π guards
    (decisions P es base π guards).length = gs.length +
      (gs.filter fun g => decide (π ∈ restrict P es base g false)).length := by
  unfold decisions
  generalize guardVisits P es base π guards = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases keep : π ∈ restrict P es base g false <;>
      simp [List.filter_cons,keep] at ih ⊢ <;> omega

/-- The empty-path decision precedes the finite keys. It can eliminate
the entire finite search, including candidate enumeration. -/
def columnsScanned (P : Program) (es : List Entry) (answers : Place → RequiredKeys)
    (π : Place) (guards : List Place) (keys : List Key) : List Key :=
  [] :: if Work.mandatory P es (fun y => (answers y).test []) π guards then [] else keys

theorem universal_column :
    collect P es answers π guards keys = .all →
      columnsScanned P es answers π guards keys = [[]] := by
  simp only [collect,columnsScanned]
  split <;> simp

def visitedPasses (P : Program) (es : List Entry) (answers : Place → RequiredKeys)
    (π : Place) (guards : List Place) (keys : List Key) :=
  (columnsScanned P es answers π guards keys).flatMap fun k =>
    (decisions P es (fun y => (answers y).test k) π guards).map fun pass => (k,pass)

theorem visited_sublist :
    (visitedPasses P es answers π guards keys).Sublist (schedule π guards keys) := by
  have sub : (columnsScanned P es answers π guards keys).Sublist ([] :: keys) := by
    apply List.Sublist.cons_cons
    split
    · exact List.nil_sublist _
    · exact List.Sublist.refl _
  refine (List.Sublist.flatMap_right _ ?_).trans
    (sub.flatMap fun k => (DecisionSchedule.passes π guards).map fun pass => (k,pass))
  intro k _
  exact List.Sublist.map _ decisions_sublist

theorem visited_work (law : TotalLaw c es) (answers : Place → RequiredKeys)
    (π : Place) (guards : List Place) (keys : List Key) :
    let visits := visitedPasses c.prog es answers π guards keys
    let seeds := fun (k : Key) y => (answers y).test k
    let edges := (visits.map fun p => passEdges c.prog es (seeds p.1) p.2).sum
    let sent := (visits.map fun p => passTraffic c.prog es (seeds p.1) p.2).sum
    visits.length ≤ (keys.length + 1) * (2 * (guards.length + 1)) ∧
    sent ≤ edges ∧ edges ≤ visits.length * Conditions.traffic (es.map Entry.place) :=
  schedule_bound law answers visited_sublist

/-- For an inactive entry, the region seed holds for every key. Such
entries start marked and never register a reverse edge. -/
noncomputable def activePlaces (region : Region c) (es : List Entry) : List Place := by
  classical
  exact (es.map Entry.place).filter fun y => decide (region.active y)

omit [DecidableEq Place] in
theorem active_edges_le (region : Region c) (es : List Entry) :
    Conditions.traffic (activePlaces region es) ≤ Conditions.traffic (es.map Entry.place) := by
  unfold Conditions.traffic activePlaces
  exact (List.filter_sublist.map allowance).sum_le_sum (fun _ _ => Nat.zero_le _)

omit [DecidableEq Place] in
private theorem active_gate_bound (region : Region c) (same : Place → Bool) (b : Bool)
    (marked : ∀ y, HasEntry es y → ¬ region.active y → base y = true) :
    edgeCount (inputs (gate c.prog base same b)) (es.map Entry.place) ≤
      Conditions.traffic (activePlaces region es) := by
  classical
  unfold activePlaces
  induction es with
  | nil => simp [edgeCount,Conditions.traffic]
  | cons e es ih =>
    have rest := ih fun y mem => marked y (by
      obtain ⟨entry,inside,eq⟩ := mem
      exact ⟨entry,List.mem_cons_of_mem _ inside,eq⟩)
    simp only [List.map_cons,edgeCount,List.flatMap_cons,List.length_append]
    by_cases active : region.active e.place
    · simp only [List.filter_cons,decide_eq_true active,↓reduceIte,
        Conditions.traffic,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (gate_edges _) rest
    · have seed := marked e.place ⟨e,List.mem_cons_self,rfl⟩ active
      simp only [List.filter_cons,decide_eq_false active,Bool.false_eq_true,↓reduceIte]
      have none : inputs (gate c.prog base same b) e.place = some [] := by
        simp [inputs,gate,seed]
      rw [none,show (edges (some [])).length = 0 from rfl,zero_add]
      exact rest

theorem active_traffic (region : Region c) (law : TotalLaw c es)
    (seeds : ∀ k y, HasEntry es y → ((answers y).test k = true ↔ region.seed y k))
    (visits : List (Key × Place × Bool)) :
    let marks := fun (k : Key) y => (answers y).test k
    let edges := (visits.map fun p => passEdges c.prog es (marks p.1) p.2).sum
    let sent := (visits.map fun p => passTraffic c.prog es (marks p.1) p.2).sum
    sent ≤ edges ∧ edges ≤ visits.length * Conditions.traffic (activePlaces region es) := by
  refine ⟨List.sum_le_sum fun p _ => pass_bound law _ p.2,?_⟩
  induction visits with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    apply Nat.add_le_add ih
    unfold passEdges rules
    exact active_gate_bound region _ _ fun y entry outside =>
      (seeds p.1 y entry).mpr fun inside => (outside inside).elim

end Lemma.Ir.Execution.Conditions
