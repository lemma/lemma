module
public import Proofs.Query.InspectionFront

@[expose] public section

namespace Lemma.Ir.Execution.Inspection

open InspectionScan Classical

/-- Count a memo entry only if its frame can be reached from this inspection.
The subset may conservatively include other places. -/
noncomputable def cost (allowed : Set Place) (es : List Entry) (n : Nat) : Nat :=
  ((es.take n).filter fun a => decide (a.place ∈ allowed)).length

def Closed (P : Program) (allowed : Set Place) :=
  ∀ {π ρ}, π ∈ allowed → Edge P π ρ → ρ ∈ allowed

def Credit (P : Program) (es : List Entry) (n : Nat) (s : State) (used bound : Nat) : Prop :=
  ∃ allowed, Closed P allowed ∧ s.waiting ⊆ allowed ∧ used + cost allowed es n + 1 ≤ bound

variable {P : Program} {es : List Entry} {n used bound : Nat} {s : State} {e : Entry}

theorem Credit.turn (credit : Credit P es (n+1) s used bound) (get : es[n]? = some e) :
    (e.place ∈ s.waiting → used + 2 ≤ bound) ∧
    ∀ next, (e.place ∈ s.waiting → next ≤ used + 1) →
      (e.place ∉ s.waiting → next ≤ used) → Credit P es n (visit P e s) next bound := by
  obtain ⟨allowed,closed,sub,pay⟩ := credit
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp get
  have amount : cost allowed es (n+1) =
      cost allowed es n + if e.place ∈ allowed then 1 else 0 := by
    unfold cost
    rw [List.take_succ_eq_append_getElem lt,eq,List.filter_append,List.length_append]
    by_cases ok : e.place ∈ allowed <;> simp [ok]
  rw [amount] at pay
  constructor
  · intro active
    rw [ite_eq_left (sub active)] at pay
    omega
  intro next marked skipped
  refine ⟨allowed,closed,?_,?_⟩
  · rintro q (⟨old,_⟩ | ⟨live,edge⟩)
    · exact sub old
    · exact closed (sub live) edge
  by_cases active : e.place ∈ s.waiting
  · rw [ite_eq_left (sub active)] at pay
    exact by have := marked active; omega
  have := skipped active
  omega

end Lemma.Ir.Execution.Inspection
