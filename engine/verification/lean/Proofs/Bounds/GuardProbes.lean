module
public import Proofs.Query.ConditionRegion
public import Proofs.Query.NegativeProbe

/-! Only an active probe needs an inspection scan. Charge just those
earlier entries that fall within its inspection scope. A single last
unit of credit can be reused by all scans. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.Link.QueryContract

variable {c : Ctx} {d : Region c} {es : List Entry} {e : Entry} {i initial used bound : Nat}

def inspected (d : Region c) (e : Entry) := d.active e.place ∧ probe e.place.expr = true

noncomputable def probeCells (d : Region c) (es : List Entry) (n : Nat) : Nat :=
  (((es.take n).zipIdx.filter fun p => decide (inspected d p.1)).map fun p =>
    Inspection.cost (Inspection.Scope p.1.place.frame) es (p.2+1)).sum

@[simp] theorem probeCells_zero (d : Region c) (es : List Entry) : probeCells d es 0 = 0 := by
  simp [probeCells]

theorem probeCells_step (d : Region c) (get : es[i]? = some e) :
    probeCells d es (i+1) = probeCells d es i +
      if inspected d e then Inspection.cost (Inspection.Scope e.place.frame) es (i+1) else 0 := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp get
  unfold probeCells
  rw [List.take_succ_eq_append_getElem lt,eq,List.zipIdx_append]
  by_cases test : inspected d e <;> simp [test,List.length_take,min_eq_left lt.le]

theorem probeCells_mono (d : Region c) (es : List Entry) {i j : Nat} (le : i ≤ j) :
    probeCells d es i ≤ probeCells d es j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply ih.trans
    by_cases lt : k < es.length
    · rw [probeCells_step d (List.getElem?_eq_getElem lt)]
      exact Nat.le_add_right _ _
    · have h := le_of_not_gt lt
      simp only [probeCells,List.take_of_length_le h,List.take_of_length_le (Nat.le_succ_of_le h)]
      exact le_rfl

theorem probeCells_le (d : Region c) (es : List Entry) (i : Nat) :
    probeCells d es i ≤ probeCells d es es.length := by
  by_cases lt : i ≤ es.length
  · exact probeCells_mono d es lt
  · simp [probeCells,List.take_of_length_le (le_of_not_ge lt)]

theorem probe_credit (get : es[i]? = some e) (active : d.active e.place)
    (test : probe e.place.expr = true) (prior : used ≤ initial + probeCells d es i) :
    Inspection.Credit c.prog es (i+1) ⟨{e.place},∅⟩ used
      (initial + probeCells d es (i+1) + 1) := by
  refine ⟨Inspection.Scope e.place.frame,Inspection.scope_closed _ _,?_,?_⟩
  · intro q hq
    have same : q = e.place := hq
    rw [same]
    exact .inl .refl
  · rw [probeCells_step d get,ite_eq_left (show inspected d e from ⟨active,test⟩)]
    omega

theorem probe_room (get : es[i]? = some e) (active : d.active e.place)
    (test : probe e.place.expr = true) (prior : used ≤ initial + probeCells d es i)
    (room : initial + probeCells d es es.length + 1 ≤ bound) :
    Inspection.Credit c.prog es (i+1) ⟨{e.place},∅⟩ used bound := by
  obtain ⟨scope,closed,sub,pay⟩ := probe_credit get active test prior
  have := probeCells_le d es (i+1)
  exact ⟨scope,closed,sub,by omega⟩

end Lemma.Ir.Execution.Conditions
