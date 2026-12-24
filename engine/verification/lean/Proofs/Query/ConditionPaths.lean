module
public import Proofs.Query.ConditionSummary
public import Proofs.Query.SelectedGraph

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Link.HeapSpec Aeneas.Std

/-- A pending source is already encoded by a path identifier and a label.
Retain the order and do not materialize wildcard positions. -/
def sourceRows (cl : eval.query.machine.Closed) :=
  cl.givens.val.filter fun g => !g.fallback && g.supplied.isNone

def SourceKeys (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (keys : List Key) :=
  List.Forall₂ (fun g key => ∃ path, PathRep heap g.instance.val path ∧
    key = path ++ [.label g.label.val]) (sourceRows cl) keys

variable {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx}
  {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
  {ps : List Place} {cl : eval.query.machine.Closed} {keys : List Key}

theorem source_keys (hcl : ClosedRep c ctx.request.values.val heap ps .Pending π cl) :
    ∃ keys, SourceKeys heap cl keys ∧ keys.length ≤ cl.givens.val.length := by
  obtain ⟨_,_,_,_,_,given,_⟩ := hcl
  have build : ∀ xs : List eval.query.machine.GivenAt, xs ⊆ cl.givens.val →
      ∃ keys : List Key, List.Forall₂ (fun g key => ∃ path, PathRep heap g.instance.val path ∧
        key = path ++ [.label g.label.val]) xs keys := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[],.nil⟩
    | cons g xs ih =>
      intro sub
      obtain ⟨head,tail⟩ := List.cons_subset.mp sub
      obtain ⟨_,_,_,_,_,_,path,_⟩ := given g head
      obtain ⟨keys,matched⟩ := ih tail
      exact ⟨_ :: keys,.cons ⟨_,path,rfl⟩ matched⟩
  obtain ⟨ks,rel⟩ := build (sourceRows cl) (fun _ h => (List.mem_filter.mp h).1)
  exact ⟨ks,rel,rel.length_eq.symm.le.trans (List.length_filter_le ..)⟩

theorem SourceKeys.patterns (hin : QueryInputs ctx heap1 c memo es place π)
    (hcl : ClosedRep c ctx.request.values.val heap ps .Pending π cl)
    (rep : SourceKeys heap cl keys) (k : Key) :
    SourceDemand c c.ann π k ↔ ∃ p ∈ keys, Key.Matches p k := by
  have paths := selected_paths_iff (fun _ => True) hin
    (visited := Pending (c.widening c.ann) π) (fun h => h) hcl (selected := cl)
    (fun _ h => h) (fun _ h _ _ => iff_of_true h trivial) k
  simp only [and_true] at paths
  rw [SourceDemand,paths]
  constructor
  · rintro ⟨g,mem,fb,sup,path,hp,hit⟩
    have row : g ∈ sourceRows cl := List.mem_filter.mpr ⟨mem,by simp [fb,sup]⟩
    obtain ⟨key,inside,q,hq,rfl⟩ := Lemma.Ir.Forall₂.exists_left rep g row
    exact ⟨_,inside,given_pathRep_functional hp hq ▸ hit⟩
  · rintro ⟨p,hp,hit⟩
    obtain ⟨g,row,q,hq,rfl⟩ := Lemma.Ir.Forall₂.exists_left (List.Forall₂.flip rep) p hp
    simp only [sourceRows,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
      Option.isNone_iff_eq_none] at row
    exact ⟨g,row.1,row.2.1,row.2.2,q,hq,hit⟩

end Lemma.Link.QueryContract
