module
public import Proofs.Query.InspectionReady

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryMust InspectionScan InspectionMarks Lemma.Link.Lists QueryTable

/-- The front of the scan at its start: only the root is marked and waiting, and no key is met. -/
theorem front_initial {c : Ctx} {es : List Entry} {h : heap.Heap} {e : Entry} {root : Usize}
    {flags : alloc.vec.Vec Bool} {ids : query.table.IdSet}
    (answer : IsAnswer c es) (get : es[root.val]? = some e)
    (blank : flags.val = List.replicate (root.val+1) false) (empty : IdSetRep ids []) :
    Front es (root.val+1) ⟨{e.place},∅⟩ ⟨flags.set root true,ids⟩ h := by
  constructor
  · simp [blank]
  · rintro ρ mem
    obtain rfl : ρ = e.place := mem
    exact ⟨root.val,e,by omega,get,rfl⟩
  · intro i a before ha
    simp only [alloc.vec.Vec.set_val_eq,blank,List.getElem?_set,Set.mem_singleton_iff]
    by_cases eq : i = root.val
    · subst i
      rw [get] at ha
      cases ha
      simp
    · have diff := places_ne answer.1 ha get eq
      simp [Ne.symm eq,diff,before]
  · exact ⟨[],empty,by simp,by simp⟩

theorem Ready.initial {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx}
    {es : List Entry} {bound : Nat} {h : heap.Heap} {e : Entry} {root : Usize}
    {flags : alloc.vec.Vec Bool} {ids : query.table.IdSet}
    (answer : IsAnswer c es) (get : es[root.val]? = some e)
    (wf : WfHeap nodes h) (rep : MemoRep c nodes h memo es)
    (credit : Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length bound)
    (blank : flags.val = List.replicate (root.val+1) false) (empty : IdSetRep ids []) :
    Ready nodes c es memo bound {k | InspectionMust c.prog e.place k} (root.val+1)
      ⟨flags.set root true,ids⟩ h := by
  refine ⟨(List.getElem?_eq_some_iff.mp get).1,wf,rep,⟨{e.place},∅⟩,credit,
    front_initial answer get blank empty,?_⟩
  simp [owes]

end Lemma.Ir.Execution.Inspection
