module
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.KeyedRaiseAllR

/-! The two scans supply the ordered causes for a failed key check. -/
@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Link.Lists
namespace Lemma.Proofs
open Lemma.Ir

open Classical in
/-- The distinct sources that the requirements of `keyedOut` make. -/
noncomputable def Kd2Srcs (c : Ctx) (Φ : Frame) (index : Bool)
    (rl : List (Instance × List Value)) : Nat :=
  (Sources.dedup ((KdReqs index rl).map fun r => (⟨c.subject Φ, r⟩ : Source))).length

/-- The number of new cells that `keyed_rows` makes at most: the subject, the sources and the
violation. -/
noncomputable def Kd2Growth (c : Ctx) (Φ : Frame) (index : Bool)
    (rl : List (Instance × List Value)) : Nat :=
  2 + Kd2Srcs c Φ index rl

def keyFailures (index : Bool) (rows : alloc.vec.Vec eval.heap.Row) (vs : Slice Usize)
    (empties conflicting : alloc.vec.Vec Usize) : eval.keyed.KeyIssues :=
  ⟨rows.deref,vs,empties.deref,if index then conflicting.deref else Array.to_slice (Std.Array.empty Usize)⟩

theorem kd_failure_inputs {heap : eval.heap.Heap} {nodes : List ir.program.Node}
    {index : Bool} {rows : alloc.vec.Vec eval.heap.Row} {vs : Slice Usize}
    {rl : List (Instance × List Value)} {empties conflicting : alloc.vec.Vec Usize}
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hE : List.Forall₂ (ValueRep nodes heap) (ids empties) (emptyParts rl))
    (hconf : conflicting.val.map (·.val) = kdConflicting rl)
    (cond : emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)) :
    KdReqs index rl ≠ [] ∧
    KeyInputs nodes heap (keyFailures index rows vs empties conflicting) (KdReqs index rl) := by
  have hrows' : RowsRep nodes heap (vs.val.map (·.val)) rows.deref.val rl := by
    rw [deref_val]; exact hrows
  have hkeys : conflictKeys rl = (conflicting.val.map (·.val)).map (kdKeyOf rl) := by
    rw [hconf, kd_conflictKeys_eq]
  have hclt : ∀ i ∈ conflicting.val, i.val < rows.val.length := by
    intro i hi
    have := List.mem_map_of_mem (f := (·.val)) hi
    rw [hconf, kdConflicting, List.mem_filter, List.mem_range] at this
    rw [kd_rowsRep_length hrows]; exact this.1
  have nonempty : KdReqs index rl ≠ [] := by
    rcases cond with h|⟨rfl,h⟩
    · simp [KdReqs,h]
    · simp [KdReqs,mt (kd_distinct_iff rl).mpr h]
  have input : KeyInputs nodes heap (keyFailures index rows vs empties conflicting) (KdReqs index rl) := by
    have empty : List.Forall₂ (ValueRep nodes heap)
        (empties.deref.val.map (·.val)) (emptyParts rl) := by rw [deref_val]; exact hE
    cases index with
    | false =>
      let nil := Array.to_slice (Std.Array.empty Usize)
      have eq : nil.val = [] := rfl
      have no : ∀ i ∈ nil.val, i.val < rows.deref.val.length := by simp [eq]
      simpa [KdReqs,keyFailures,eq] using kd_key_inputs hrows' empty no
    | true =>
      have bound : ∀ i ∈ conflicting.deref.val, i.val < rows.deref.val.length := by
        rw [deref_val,deref_val]; exact hclt
      simpa [keyFailures,KdReqs,hkeys,Function.comp_def] using kd_key_inputs hrows' empty bound
  exact ⟨nonempty,input⟩

end Lemma.Proofs
