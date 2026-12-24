module
public import Proofs.Query.ConditionRegion

/-! Only an active parent can contribute reverse edges. Count every
occurrence of its strict arguments, including repetitions, and both
votes for an undecided test. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Aeneas.Std PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {d : Region c}

noncomputable def activeTraffic (d : Region c) (es : List Entry) :=
  Conditions.traffic ((es.map Entry.place).filter fun y => decide (d.active y))

theorem active_index_space_of_active [DecidableEq Place] {i : Usize} {y : Place} {base same : Place → Bool} {b : Bool}
    (key : (es.map Entry.place)[i.val]? = some y) (off : base y = false)
    (required : ∀ q, HasEntry es q → base q = false → d.active q) (q : Place) :
    (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length + allowance y ≤
      activeTraffic d es := by
  let needs := inputs (gate c.prog base same b)
  let active := fun q => decide (d.active q)
  have on : ∀ z ∈ es.map Entry.place, base z = false → active z = true := by
    intro z mem clear
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true (required _ ⟨a,ma,rfl⟩ clear)
  have bound : ∀ xs : List Place, xs ⊆ es.map Entry.place →
      edgeCount needs xs ≤ Conditions.traffic (xs.filter active) := by
    intro xs
    induction xs with
    | nil => simp [Conditions.traffic,edgeCount]
    | cons x xs ih =>
      intro sub
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [edgeCount,List.flatMap_cons,List.length_append]
      by_cases clear : base x = false
      · rw [List.filter_cons_of_pos (on x (sub List.mem_cons_self) clear)]
        exact Nat.add_le_add (gate_edges x) tail
      · have yes := Bool.eq_true_of_not_eq_false clear
        have empty : (edges (needs x)).length = 0 := by simp [needs,inputs,gate,yes,edges]
        rw [empty,zero_add,List.filter_cons]
        split
        · exact tail.trans (Nat.le_add_left _ _)
        · exact tail
  have row := index_slots needs ((es.map Entry.place).take i.val) {q}
  simp only [slots,Finset.sum_singleton] at row
  have cost := row.trans (bound _ (List.take_sublist _ _).subset)
  refine (Nat.add_le_add_right cost _).trans ?_
  have mem := on y (List.mem_of_getElem? key) off
  obtain ⟨cap,eq⟩ := List.getElem?_eq_some_iff.mp key
  change _ ≤ Conditions.traffic ((es.map Entry.place).filter active)
  conv => rhs; rw [← List.take_append_drop i.val (es.map Entry.place),
    List.drop_eq_getElem_cons cap,eq,List.filter_append,List.filter_cons_of_pos mem]
  simp [Conditions.traffic]

theorem active_index_space [DecidableEq Place] {i : Usize} {y : Place} {base same : Place → Bool} {b : Bool} {k : Key}
    (key : (es.map Entry.place)[i.val]? = some y) (off : base y = false)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k)) (q : Place) :
    (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length + allowance y ≤
      activeTraffic d es := by
  apply active_index_space_of_active key off ?_ q
  intro z mem clear
  by_contra absent
  have yes := (required z mem).mpr (fun present => absurd present absent)
  simp [clear] at yes

end Lemma.Ir.Execution.Conditions
