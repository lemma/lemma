module
public import Proofs.Steps.KeyedMarks
public import Proofs.Steps.KeyedCell

/-! The requirements that `keyed_rows` raises: the empty key parts and the keys that conflict with
the key of another row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

/-- A view of the input fields used to construct the ordered diagnostic.
The two slices share the original row and value vectors. -/
structure KeyInputs (nodes : List ir.program.Node) (base : eval.heap.Heap)
    (data : eval.keyed.KeyIssues) (rs : List Requirement) : Prop where
  count : data.empty.val.length + data.conflicting.val.length = rs.length
  empty : ∀ i (hi : i < data.empty.val.length) (lt : i < rs.length),
    Lists.RequirementRep nodes base (.KeyContainsValue data.empty.val[i]) rs[i]
  key : ∀ j (hj : j < data.conflicting.val.length) (lt : data.empty.val.length + j < rs.length),
    ∃ (inside : data.conflicting.val[j].val < data.rows.val.length) (key : Slice Usize),
      eval.keyed.key_of data.values data.rows.val[data.conflicting.val[j].val] = ok key ∧
      key.val.length ≤ data.values.val.length ∧
      Lists.RequirementRep nodes base (.KeysDistinct ⟨key⟩) rs[data.empty.val.length + j]

theorem kd_key_inputs {nodes : List ir.program.Node} {base : eval.heap.Heap}
    {rows : Slice eval.heap.Row} {vs empty conflicts : Slice Usize}
    {rl : List (Instance × List Value)} {fields : List Value}
    (hrows : RowsRep nodes base (vs.val.map (·.val)) rows.val rl)
    (hE : List.Forall₂ (ValueRep nodes base) (empty.val.map (·.val)) fields)
    (inside : ∀ i ∈ conflicts.val, i.val < rows.val.length) :
    KeyInputs nodes base ⟨rows,vs,empty,conflicts⟩ (fields.map .keyContainsValue ++
      conflicts.val.map fun i => .keysDistinct (kdKeyOf rl i.val)) := by
  have hn : empty.val.length = fields.length := by simpa using hE.length_eq
  constructor
  · simp [hn]
  · intro i hi lt
    dsimp only at hi ⊢
    obtain ⟨_,rep⟩ := kd_forall₂_getElem hE (j := i) (by simpa using hi)
    rw [List.getElem_append_left (by simp; omega),List.getElem_map]
    simpa [RequirementRep] using rep
  · intro j hj lt
    dsimp only at hj ⊢
    have bound := inside _ (List.getElem_mem hj)
    obtain ⟨key,call,rep⟩ := spec_imp_exists (kd_key_of_rep rows vs rl hrows _ bound)
    refine ⟨bound,key,call,?_,?_⟩
    · obtain ⟨_,_,_,_,width,_⟩ := kd_rowsRep_get hrows _ bound
      obtain ⟨_,get,parts⟩ := spec_imp_exists
        (kd_key_of_spec vs rows.val[conflicts.val[j].val] (by simpa using width))
      rw [call,ok.injEq] at get
      subst get
      have := congrArg List.length parts
      simp only [List.length_map,List.length_take,List.length_drop] at this
      omega
    · rw [List.getElem_append_right (by simp; omega),List.getElem_map]
      simp only [RequirementRep,ids,List.length_map,← hn,Nat.add_sub_cancel_left]
      exact rep

end Lemma.Proofs
