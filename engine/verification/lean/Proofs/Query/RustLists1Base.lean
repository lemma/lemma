module

public import Proofs.Query.RustLists1Find
public import Proofs.Query.RustDecide
public import Proofs.Query.RustSearchFold
public import Proofs.Query.RustSearchMember
public import Proofs.Steps.ListsIntern

/-! The small functions of `astep/lists.rs` that `junction`,
`find`, `elementwise`, `over_list`, `body_operator` and `end` call. Each returns `ok` and is the
Lean function or rep it stands for:

- `top_rep` is `topR`, `final_rep` the final rep with no values, `violation_rep` the rep of
  `violationRep_exact` (`topR` for a `Top` rep, else the final rep with no values);
- `may_other_value` is `otherValue`;
- `rep_of` and `given` read the rep of a place from the given records (`ReadRepsRep`): `rep_of` is
  `Err` exactly for a place that is not given, `given` panics exactly then. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- `top_rep` is `topR`. -/
theorem top_rep_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.astep.lists.top_rep ⦃ r => RepRep nodes heap r topR ⦄ := by
  unfold eval.query.astep.lists.top_rep
  obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
  rw [hp, bind_ok, spec_ok]
  exact hpr

/-- `final_rep` is the final rep with no values. -/
theorem final_rep_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.astep.lists.final_rep ⦃ r => RepRep nodes heap r (.plain true AParts.empty) ⦄ := by
  unfold eval.query.astep.lists.final_rep
  obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
  rw [hp, bind_ok, spec_ok]
  exact ⟨rfl, hpr⟩

/-- `violation_rep` is the rep of `violationRep_exact`. -/
theorem violation_rep_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.astep.lists.violation_rep r
      ⦃ x => RepRep nodes heap x (if A.isTop then topR else .plain true AParts.empty) ⦄ := by
  unfold eval.query.astep.lists.violation_rep
  obtain ⟨t, ht, htv⟩ := spec_imp_exists (rep_is_top_spec h)
  rw [ht, bind_ok]
  have hA : A.isTop = t := by
    cases t
    · cases A <;> simp_all [ARep.isTop]
    · obtain ⟨P, rfl⟩ := htv.1 rfl
      rfl
  rw [hA]
  cases t
  · exact final_rep_spec nodes heap
  · exact top_rep_spec nodes heap

/-- `is_bool` of a value: whether it is the boolean `b`. -/
theorem is_bool_spec {v : Usize} {x : Value} (h : ValueRep nodes heap v.val x) (b : Bool) :
    eval.query.astep.lists.is_bool heap v b ⦃ y => (y = true ↔ x = .bool b) ⦄ := by
  unfold eval.query.astep.lists.is_bool
  cases h with
  | bool hc =>
    rename_i y
    rw [kd_index_cell _ _ hc]
    cases y <;> cases b <;> simp
  | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp
  | radical hc => rw [kd_index_cell _ _ hc]; simp
  | pair hc => rw [kd_index_cell _ _ hc]; simp
  | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp
  | text hc _ _ => rw [kd_index_cell _ _ hc]; simp
  | range hc _ _ => rw [kd_index_cell _ _ hc]; simp
  | list hc _ _ => rw [kd_index_cell _ _ hc]; simp
  | inst hc _ => rw [kd_index_cell _ _ hc]; simp
  | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp

/-- `may_other_value` is `otherValue`. -/
theorem may_other_value_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A)
    (b : Bool) :
    eval.query.astep.lists.may_other_value heap b r ⦃ x => x = otherValue b A ⦄ := by
  unfold eval.query.astep.lists.may_other_value
  cases r <;> cases A <;> simp only [RepRep] at h
  · simp [otherValue]
  · rename_i v x
    dsimp only
    obtain ⟨y, hy, hyv⟩ := spec_imp_exists (is_bool_spec h b)
    rw [hy, bind_ok, spec_ok]
    cases x with
    | bool c =>
      have : y = (c == b) := by
        cases y <;> cases c <;> cases b <;> simp_all
      rw [this]
      cases c <;> cases b <;> rfl
    | _ =>
      have : y = false := by
        cases y
        · rfl
        · exact absurd (hyv.mp rfl) (by simp)
      rw [this]
      rfl
  · rename_i f p g q
    obtain ⟨rfl, hq⟩ := h
    dsimp only
    obtain ⟨y, hy, hyv⟩ := spec_imp_exists (parts_is_empty_spec hq)
    rw [hy, bind_ok, spec_ok, hyv]
    simp [otherValue]

/-- `rep_of`: the rep of a given place, `Err` with the place exactly when it is not given. -/
theorem rep_of_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap) {look : eval.query.astep.Look}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap look.reps ps R)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.astep.lists.rep_of look p ⦃ r =>
      (∀ q, r = .Err q ↔ q = .Need p ∧ π ∉ ps) ∧
        ∀ x, r = .Ok x → π ∈ ps ∧ RepRep nodes heap x (R π).rep ⦄ := by
  unfold eval.query.astep.lists.rep_of
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨fun q => ?_, fun x hx => by cases hx⟩
    have := hon.mp rfl
    constructor
    · intro hq
      cases hq
      exact ⟨rfl, this⟩
    · rintro ⟨rfl, -⟩
      rfl
  | some x =>
    simp only [spec_ok]
    refine ⟨fun q => ?_, ?_⟩
    · have := (hos x rfl).1
      simp only [reduceCtorEq, false_iff, not_and, not_not]
      exact fun _ => this
    · rintro y hy
      cases hy
      exact hos x rfl

/-- `given`: the rep of a given place. -/
theorem given_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap) {look : eval.query.astep.Look}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap look.reps ps R)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hin : π ∈ ps) :
    eval.query.astep.lists.given look p ⦃ x => RepRep nodes heap x (R π).rep ⦄ := by
  unfold eval.query.astep.lists.given
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | none => exact absurd hin (hon.1 rfl)
  | some x => simp only [spec_ok]; exact (hos x rfl).2

end Lemma.Link.QueryLists
