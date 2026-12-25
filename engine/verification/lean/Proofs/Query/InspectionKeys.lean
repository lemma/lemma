module
public import Proofs.Query.RustRequiredSet
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable eval.query.table QueryRequired

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}
    {h : heap.Heap} {s : IdSet} {keys : Set Key} {k : Key} {id : Usize}

theorem inspection_id {added : Bool} {dst : IdSet}
    (rep : KSet h (.Keys s) keys) (key : PathRep h id.val k)
    (room : h.cells.val.length + 2 ≤ Usize.max) (direct : IdSet.insert s id = ok (added,dst)) :
    KSet h (.Keys dst) (insert k keys) := by
  obtain ⟨xs,ids,paths,meaning⟩ := rep
  have count := ids_length_le ids.2.1 paths
  have result := idSet_insert_spec ids id (by omega)
  rw [direct,spec_ok] at result
  let ys := if id.val ∈ xs then xs else xs ++ [id.val]
  have mem : ∀ i, i ∈ ys ↔ i = id.val ∨ i ∈ xs := by
    intro i
    unfold ys
    split <;> simp <;> grind
  refine ⟨ys,result.2,fun i hi => ?_,fun q => ?_⟩
  · rcases (mem i).mp hi with rfl | old
    · exact ⟨_,key⟩
    · exact paths _ old
  · rw [Set.mem_insert_iff,meaning]
    constructor
    · rintro (rfl | ⟨i,hi,path⟩)
      · exact ⟨_,(mem _).mpr (.inl rfl),key⟩
      · exact ⟨_,(mem _).mpr (.inr hi),path⟩
    · rintro ⟨i,hi,path⟩
      rcases (mem i).mp hi with rfl | old
      · exact .inl (given_pathRep_functional path key)
      · exact .inr ⟨i,old,path⟩

/-- Keep the physical insertion order even when several occurrences
of a free given contribute the same key. -/
theorem MergeHost.inspection_insert (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (rep : KSet h (.Keys s) keys) (key : PathRep h id.val k)
    (few : h.cells.val.length < bound) (room : h.cells.val.length + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ added dst, IdSet.try_insert (table.IndexBuffer.Blanket host) s id state =
        ok (.Ok added,dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.insert s id = ok (added,dst) ∧ KSet h (.Keys dst) (insert k keys)) ∨
      ∃ reason dst, IdSet.try_insert (table.IndexBuffer.Blanket host) s id state =
        ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,ids,paths,meaning⟩ := rep
  have count := ids_length_le ids.2.1 paths
  obtain ⟨writes,charge,next,step⟩ :=
    b.decision_insert width here paid ids (count.trans_lt few) (by omega) id
  refine ⟨writes,charge,next,step.imp_left ?_⟩
  rintro ⟨added,dst,checked,alive,passed,direct⟩
  refine ⟨added,dst,checked,alive,passed,direct,?_⟩
  exact inspection_id ⟨xs,ids,paths,meaning⟩ key room direct

end Lemma.Ir.Execution
