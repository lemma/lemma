module
public import Specification.Link.Admission
public import Proofs.Plan.ReportsAnnAll

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link.Admission

private theorem parts_exist (nodes : List ir.annotations.AnnNode) (js : List Nat)
    (h : ∀ j ∈ js, ∃ a, AnnTreeRep nodes j a ∧ a.Named) :
    ∃ ps, List.Forall₂ (AnnTreeRep nodes) js ps ∧ ∀ p ∈ ps, Ann.Named p := by
  induction js with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons j js ih =>
    obtain ⟨a, ha, hn⟩ := h j (by simp)
    obtain ⟨ps, hr, hp⟩ := ih (fun k hk => h k (by simp [hk]))
    exact ⟨a :: ps, .cons ha hr, by simp only [List.forall_mem_cons]; exact ⟨hn, hp⟩⟩

/-- An annotation DAG unrolls at every root, including repeated uses of a child. -/
theorem tree_exists {ra : ir.annotations.Annotations} (wf : WfAnnotations ra)
    (parts : ∀ n ∈ ra.nodes.val, n.parts.val.length < nameLimit)
    (i : Nat) (hi : i < ra.nodes.val.length) :
    ∃ a, AnnTreeRep ra.nodes.val i a ∧ a.Named := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let n := ra.nodes.val[i]
    have hn : ra.nodes.val[i]? = some n := List.getElem?_eq_getElem hi
    obtain ⟨ps, rel, named⟩ := parts_exist ra.nodes.val (ids n.parts) (by
      intro j hj
      have hj' := wf.1 i n hn j hj
      exact ih j hj' (hj'.trans hi))
    have hr := WordRep.of_val n.rank
    have hl := WordRep.of_val n.layer
    refine ⟨_, .node hn hr hl rel, .node hr.2 hl.2 ?_ named⟩
    rw [← rel.length_eq, ids, List.length_map]
    exact parts n (List.mem_of_getElem? hn)

private theorem size_none {ra : ir.annotations.Annotations} {P : Program} (hs : AnnAtSpots ra P)
    {d m u : Nat} (hno : ∀ D, P.definitions[d]? = some D → ∀ t ∈ D.tables, t.measure = m →
      ∀ r ∈ t.rows, r.name ≠ u) : sizeRoot ra d m u = none := by
  unfold sizeRoot
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨D, hD, t, ht, hm, r, hr, hu⟩ := hs.2.1 e he
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  rw [h1] at hD
  exact hno D hD t ht (by rw [hm, h2]) r hr (by rw [hu, h3])

/-- Decode only referenced roots. The evidence table can contain unused nodes. -/
theorem annotations_exist {ra : ir.annotations.Annotations} {P : Program}
    (wf : WfAnnotations ra) (spots : AnnAtSpots ra P)
    (parts : ∀ n ∈ ra.nodes.val, n.parts.val.length < nameLimit) :
    ∃ A, AnnRep ra P A ∧ Annotations.SpotsNamed P A ∧ Annotations.OnSpots P A := by
  classical
  have decode (root : Option Usize) :
      ∃ a : Ann, (∀ r, root = some r → r.val < ra.nodes.val.length) →
        TreeRep ra.nodes.val root a ∧ a.Named := by
    cases root with
    | none =>
      refine ⟨default, fun _ => ⟨rfl, ?_⟩⟩
      exact .node (WordRep.of_val 0#usize).2 (WordRep.of_val 0#usize).2 (by decide) (by simp)
    | some i =>
      by_cases h : i.val < ra.nodes.val.length
      · obtain ⟨a, hr⟩ := tree_exists wf parts i.val h
        exact ⟨a, fun _ => hr⟩
      · exact ⟨default, fun valid => (h (valid i rfl)).elim⟩
  choose tree ht using decode
  have hm (d l : Nat) := ht (memberRoot ra d l) (by
    intro r hr
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact wf.2.1 e (List.mem_of_find?_eq_some he))
  have hs (d m u : Nat) := ht (sizeRoot ra d m u) (by
    intro r hr
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact wf.2.2 e (List.mem_of_find?_eq_some he))
  let rank := fun d m u => ((unitRankOf ra d m u).getD 0#usize).val
  refine ⟨⟨fun d l => tree (memberRoot ra d l), fun d m u => tree (sizeRoot ra d m u), rank⟩,
    ?_, ?_, ?_⟩
  · intro d D _
    refine ⟨fun m _ => (hm d m.label).1, fun t _ r _ => ⟨(hs d t.measure r.name).1, ?_⟩⟩
    dsimp [rank]
    cases unitRankOf ra d t.measure r.name with
    | none => rfl
    | some v => exact WordRep.of_val v
  · intro d D _
    exact ⟨fun m _ => (hm d m.label).2, fun t _ r _ =>
      ⟨(hs d t.measure r.name).2, (WordRep.of_val ((unitRankOf ra d t.measure r.name).getD 0#usize)).2⟩⟩
  · have empty : tree none = default := (ht none (by simp)).1
    constructor
    · intro d l absent
      dsimp
      rw [memberRoot_none spots absent, empty]
    · intro d m u absent
      dsimp [rank]
      rw [size_none spots absent, unitRankOf_none spots absent, empty]
      exact ⟨rfl, rfl⟩

end Lemma.Link.Admission
