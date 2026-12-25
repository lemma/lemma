module
public import Proofs.Query.ConditionMandatory
public import Proofs.Query.ConditionCandidates
public import Proofs.Query.RequiredParts
public import Proofs.Query.WorkCaps

/-! Mandatory propagation uses one reverse edge per vote. An unresolved
choice registers the test twice. Keep these parallel edges when counting
both stored entries and notifications. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {base : Place → Bool} {π g : Place}
  {guards : List Place} {keys : List Key} {answers : Place → RequiredKeys}

theorem gate_capacity (P : Program) (base same : Place → Bool) (b : Bool)
    (places : List Place) :
    edgeCount (inputs (gate P base same b)) places ≤ Conditions.traffic places := by
  induction places with
  | nil => simp [Conditions.traffic,edgeCount]
  | cons y ys ih =>
    simp only [Conditions.traffic,List.map_cons,List.sum_cons,edgeCount,
      List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (gate_edges y) ih

theorem traffic_arity {P : Program} {places : List Place}
    (parts : ∀ x ∈ places, x.expr.parts.length ≤ P.mostParts) :
    Conditions.traffic places ≤ places.length * max 4 P.mostParts := by
  have cap := List.sum_le_length_nsmul (places.map allowance) (max 4 P.mostParts) (by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact max_le_max le_rfl ((Lemma.Link.QueryTop.strictParts_le_parts _).trans (parts x hx)))
  simpa [Conditions.traffic] using cap

variable [DecidableEq Place]

/-- At each step of the queue, the already processed places and the
waiting places together fit one vector of memo length. -/
theorem queue_width {done : List Place} {q : Queue} {gates : Place → Gate}
    (valid : Valid (inputs gates) (allowanceAt gates) (es.map Entry.place) done q) :
    q.waiting.length + done.length ≤ es.length := by
  simpa only [List.length_append,List.length_map] using valid.capacity.2

def passEdges (P : Program) (es : List Entry) (base : Place → Bool) (pass : Place × Bool) :=
  edgeCount (inputs (rules P es base pass.1 pass.2)) (es.map Entry.place)

def passTraffic (P : Program) (es : List Entry) (base : Place → Bool) (pass : Place × Bool) :=
  let gates := rules P es base pass.1 pass.2
  let places := es.map Entry.place
  notifications (reverseIndex (inputs gates) places) places.length
    (start (inputs gates) (allowanceAt gates) places)

/-- The scratch bound applies to the actual reverse rows, even when
some operands never fire or some input places are absent. -/
theorem pass_storage (P : Program) (es : List Entry) (base : Place → Bool) (pass : Place × Bool)
    (seen : Finset Place) :
    slots seen (reverseIndex (inputs (rules P es base pass.1 pass.2)) (es.map Entry.place)) ≤
      passEdges P es base pass ∧
    passEdges P es base pass ≤ Conditions.traffic (es.map Entry.place) :=
  ⟨index_slots _ _ _,gate_capacity _ _ _ _ _⟩

theorem pass_exact (law : TotalLaw c es) (base : Place → Bool) (pass : Place × Bool) :
    passTraffic c.prog es base pass =
      slots (restrict c.prog es base pass.1 pass.2).toFinset
        (reverseIndex (inputs (rules c.prog es base pass.1 pass.2)) (es.map Entry.place)) := by
  have eq := notifications_eq
    (indexed (inputs (rules c.prog es base pass.1 pass.2)) law.1.1) (es.map Entry.place).length
    (initial (slack := allowanceAt (rules c.prog es base pass.1 pass.2)) law.1.1)
  rw [show slots ([] : List Place).toFinset _ = 0 by simp [slots],zero_add] at eq
  exact eq

theorem pass_bound (law : TotalLaw c es) (base : Place → Bool) (pass : Place × Bool) :
    passTraffic c.prog es base pass ≤ passEdges c.prog es base pass :=
  notifications_bound _ _ law.1.1

/-- Full schedule for a finite collection, including the empty-key test.
Short circuits can discard any suffix of a guard search. -/
def schedule (π : Place) (guards : List Place) (keys : List Key) :=
  ([] :: keys).flatMap fun k => (DecisionSchedule.passes π guards).map fun pass => (k,pass)

omit [DecidableEq Place] in
theorem schedule_length (π : Place) (guards : List Place) (keys : List Key) :
    (schedule π guards keys).length = (keys.length + 1) * (2 * (guards.length + 1)) := by
  simp [schedule,List.length_flatMap,DecisionSchedule.pass_count,List.map_const',
    Nat.add_mul,Nat.add_comm]

/-- Charge only passes that were visited. Any subsequence of the full
schedule obeys the same bound, including the empty-key-only case. -/
theorem schedule_bound (law : TotalLaw c es) (answers : Place → RequiredKeys)
    {visits : List (Key × Place × Bool)} (sub : visits.Sublist (schedule π guards keys)) :
    let seeds := fun (k : Key) y => (answers y).test k
    let edges := (visits.map fun p => passEdges c.prog es (seeds p.1) p.2).sum
    let sent := (visits.map fun p => passTraffic c.prog es (seeds p.1) p.2).sum
    visits.length ≤ (keys.length + 1) * (2 * (guards.length + 1)) ∧
    sent ≤ edges ∧ edges ≤ visits.length * Conditions.traffic (es.map Entry.place) := by
  refine ⟨sub.length_le.trans (schedule_length _ _ _).le,?_,?_⟩
  · exact List.sum_le_sum fun p _ => pass_bound law _ p.2
  · simpa only [List.length_map,smul_eq_mul] using
      List.sum_le_length_nsmul (visits.map fun p =>
        passEdges c.prog es (fun y => (answers y).test p.1) p.2)
        (Conditions.traffic (es.map Entry.place)) (by
          intro n hn
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
          exact (pass_storage _ _ _ _ ∅).2)

end Lemma.Ir.Execution.Conditions
