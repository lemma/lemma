module
public import Proofs.Admission.EndsExpressions

/-! The scan of the table of annotations returns for every table. It names a node that the data
format does not hold, or every node is one that it holds and the sizes are the sizes of the trees,
up to what 64 bits hold. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec ControlFlow

private theorem annotation_parts (sizes : Slice U64) (parts : alloc.vec.Vec Usize) :
    plan.admission.annotation_size_loop sizes parts 0#usize 1#u64
      (decide (parts.val.length < nameLimit)) ⦃ r =>
        if r.2 then parts.val.length < nameLimit ∧ expandedSize sizes.val (ids parts) = some r.1.val
        else ¬ (parts.val.length < nameLimit ∧ ∀ j ∈ ids parts, j < sizes.val.length) ⦄ := by
  unfold plan.admission.annotation_size_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × U64 × Bool => parts.val.length - q.1.val)
    (inv := fun q => if q.2.2 then parts.val.length < nameLimit ∧
      expandedSize sizes.val ((ids parts).take q.1.val) = some q.2.1.val
      else ¬ (parts.val.length < nameLimit ∧ ∀ j ∈ ids parts, j < sizes.val.length))
  · rintro ⟨i, count, valid⟩ prev
    dsimp only at prev ⊢
    unfold plan.admission.annotation_size_loop.body
    cases valid with
    | false => simpa using prev
    | true =>
      obtain ⟨bound, acc⟩ := prev
      by_cases more : i < alloc.vec.Vec.len parts
      · have hi : i.val < parts.val.length := by scalar_tac
        have get := List.getElem?_eq_getElem hi
        simp only [more, ite_true, vec_index_ok get, bind_ok]
        obtain ⟨r, call, hr⟩ := spec_imp_exists (add_child_spec sizes count parts.val[i.val])
        obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        have hj : j.val = i.val + 1 := by simpa using eq
        cases child : sizes.val[parts.val[i.val].val]? with
        | none =>
          rw [child] at hr
          subst hr
          simp only [call, bind_ok, uncurry, inc, spec_ok]
          refine ⟨?_, by omega⟩
          show ¬ _
          intro ok
          have small := ok.2 parts.val[i.val].val
            (List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩)
          have := List.getElem?_eq_none_iff.mp child
          omega
        | some x =>
          rw [child] at hr
          obtain ⟨k, rfl, hk⟩ := hr
          simp only [call, bind_ok, uncurry, inc, spec_ok]
          refine ⟨⟨bound, ?_⟩, by omega⟩
          rw [hj, List.take_add_one, ids, List.getElem?_map, get, hk]
          exact expanded_push acc child
      · have stop : (ids parts).length ≤ i.val := by rw [ids, List.length_map]; scalar_tac
        rw [List.take_of_length_le stop] at acc
        simp [more, bound, acc]
  · by_cases bound : parts.val.length < nameLimit <;> simp [bound, expandedSize]

/-- The size of a node of the annotations, or a fault of the node. -/
theorem annotation_size_exact (sizes : Slice U64) (node : ir.annotations.AnnNode) :
    plan.admission.annotation_size sizes node ⦃ r => match r with
      | some n => node.parts.val.length < nameLimit ∧
          expandedSize sizes.val (ids node.parts) = some n.val
      | none => ¬ (node.parts.val.length < nameLimit ∧ ∀ j ∈ ids node.parts, j < sizes.val.length) ⦄
    := by
  unfold plan.admission.annotation_size
  obtain ⟨⟨v,valid⟩,run,hr⟩ := spec_imp_exists (annotation_parts sizes node.parts)
  simp only [Execution.input_named, bind_ok, alloc.vec.Vec.len_val, run, uncurry]
  cases valid
  · simp only [Bool.false_eq_true,ite_false,spec_ok]; exact hr
  · simp only [ite_true,spec_ok]; exact hr

/-- What holds before each node of the scan and at its end. -/
def AnnInv (t : Artifact) (parts : List (List Nat)) (sizes : List U64) (i : Nat) (valid : Bool) :
    Prop :=
  if valid then i ≤ parts.length ∧ sizes.length = i ∧ Capped sizes (sizesOf (parts.take i)) ∧
    ∀ k n, k < i → t.annNodes[k]? = some n → Artifact.AnnNodeOk k n
  else ∃ n, t.annNodes[sizes.length]? = some n ∧ ¬ Artifact.AnnNodeOk sizes.length n

theorem annotations_scan (nodes : alloc.vec.Vec ir.annotations.AnnNode) (t : Artifact)
    (stored : t.annNodes = nodes.val.map fun n =>
      { rank := n.rank.val, layer := n.layer.val, parts := ids n.parts }) :
    plan.admission.evidence.evidence_loop0 nodes (alloc.vec.Vec.new U64) 0#usize true ⦃ r =>
      if r.2 then Capped r.1.val t.annSizes ∧
        ∀ k n, t.annNodes[k]? = some n → Artifact.AnnNodeOk k n
      else ∃ n, t.annNodes[r.1.val.length]? = some n ∧
        ¬ Artifact.AnnNodeOk r.1.val.length n ⦄ := by
  have all : t.annNodes.map (·.parts) = nodes.val.map fun n => ids n.parts := by
    rw [stored,List.map_map]; rfl
  have count : t.annNodes.length = nodes.val.length := by simp [stored]
  unfold plan.admission.evidence.evidence_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec U64 × Usize × Bool => nodes.val.length - q.2.1.val)
    (inv := fun q => AnnInv t (nodes.val.map fun n => ids n.parts) q.1.val q.2.1.val q.2.2)
  · rintro ⟨prev, i, valid⟩ ih
    dsimp only at ih ⊢
    unfold plan.admission.evidence.evidence_loop0.body
    cases valid with
    | false => simpa [AnnInv] using ih
    | true =>
      obtain ⟨bound, len, capped, checked⟩ := ih
      by_cases more : i < alloc.vec.Vec.len nodes
      · have hi : i.val < nodes.val.length := by scalar_tac
        have get := List.getElem?_eq_getElem hi
        have at_ : t.annNodes[i.val]? = some
            { rank := nodes.val[i.val].rank.val, layer := nodes.val[i.val].layer.val,
              parts := ids nodes.val[i.val].parts } := by
          rw [stored,List.getElem?_map,get]; rfl
        obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        have hj : j.val = i.val + 1 := by simpa using eq
        obtain ⟨o,call,ho⟩ := spec_imp_exists
          (annotation_size_exact (alloc.vec.Vec.deref prev) nodes.val[i.val])
        simp only [more, ite_true, vec_index_ok get, call, bind_ok]
        cases o with
        | none =>
          rw [deref_val] at ho
          simp only [bind_ok, uncurry, inc, spec_ok]
          refine ⟨?_, by omega⟩
          show ∃ n, _
          rw [len]
          refine ⟨_,at_,fun ok => ho ⟨?_,?_⟩⟩
          · simpa [ids] using ok.1
          · rw [len]; exact ok.2
        | some n =>
          obtain ⟨limit, value⟩ := ho
          rw [deref_val] at value
          obtain ⟨next,push,hn⟩ := spec_imp_exists (alloc.vec.Vec.push_spec prev n (by scalar_tac))
          simp only [push, bind_ok, uncurry, inc, spec_ok]
          refine ⟨?_, by omega⟩
          show j.val ≤ _ ∧ _
          refine ⟨by simp; omega,by simp [hn,hj,len],?_,?_⟩
          · rw [hn,hj,List.take_add_one,List.getElem?_map,get]
            simp only [Option.map_some,Option.toList_some]
            rw [sizesOf_snoc]
            unfold Capped at capped ⊢
            rw [List.map_append,List.map_append,← capped]
            simp only [List.map_cons,List.map_nil,Capped.expanded capped value]
          · intro p x lt found
            rw [hj] at lt
            by_cases same : p = i.val
            · subst p
              rw [at_] at found
              cases found
              refine ⟨by simpa [ids] using limit,?_⟩
              intro p hp
              have := (expanded_sound value).1 p hp
              omega
            · exact checked p x (by omega) found
      · have eq : i.val = nodes.val.length := by scalar_tac
        simp only [more, ite_true, ite_false, spec_ok]
        rw [eq,List.take_of_length_le (by simp)] at capped
        refine ⟨by rw [Artifact.annSizes,all]; exact capped,fun k n found => ?_⟩
        refine checked k n ?_ found
        rw [eq,← count]
        exact (List.getElem?_eq_some_iff.mp found).choose
  · exact ⟨by simp,by simp,by simp [Capped,sizesOf],fun k n lt => by simp at lt⟩

end Lemma.Link.Admission
