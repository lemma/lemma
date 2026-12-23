module
public import Proofs.Query.RustLists2LookAbs
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir QueryTable

/-- At each prefix of a lookup the only growing component is the list of
distinct instances. No rigid values or lists need to be copied per row. -/
def candidates (xs : List Instance) : ARep := .top ⟨[],xs,[]⟩

def CandidateIds (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (ids : eval.query.table.IdSet) (xs : List Instance) : Prop :=
  ∃ is, IdSetRep ids is ∧ List.Forall₂ (fun i j => ValueRep nodes heap i (.inst j)) is xs

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ids : eval.query.table.IdSet}
    {xs : List Instance}

theorem CandidateIds.length (rep : CandidateIds nodes heap ids xs) :
    ids.items.val.length = xs.length := by
  obtain ⟨is,hi,hx⟩ := rep
  exact (idSetRep_length hi).trans hx.length_eq

theorem candidate_join (xs : List Instance) (i : Instance) (eqv : Value → Value → Bool) :
    (candidates xs).join eqv (ARep.ofOutcome (.val (.inst i))) = candidates (xs ++ [i]) := by
  simp [candidates,ARep.ofOutcome,Decide.inst_not_rigid,ARep.join,AParts.join,AParts.atTop]

theorem CandidateIds.insert (rep : CandidateIds nodes heap ids xs)
    {id : Usize} {i : Instance} (instanceRep : ValueRep nodes heap id.val (.inst i))
    (room : xs.length + 2 ≤ Usize.max) :
    ids.insert id ⦃ r => ∃ ys, CandidateIds nodes heap r.2 ys ∧
      (candidates ys).Same (candidates (xs ++ [i])) ∧ ys.length ≤ xs.length + 1 ⦄ := by
  obtain ⟨is,hi,hx⟩ := rep
  rw [← hx.length_eq] at room
  apply spec_mono (idSet_insert_spec hi id room)
  rintro ⟨fresh,t⟩ ⟨_,out⟩
  by_cases hit : id.val ∈ is
  · obtain ⟨j,hj,hij⟩ := forall₂_mem_left hx hit
    have same := instRep_fun _ _ _ hij instanceRep
    subst j
    refine ⟨xs,⟨is,by simpa [hit] using out,hx⟩,?_,Nat.le_succ _⟩
    simp [candidates,ARep.Same,AParts.Same]
    exact hj
  · refine ⟨xs ++ [i],⟨is ++ [id.val],by simpa [hit] using out,
      QuerySimStepList.forall₂_append hx (.cons instanceRep .nil)⟩,?_,by simp⟩
    simp [candidates,ARep.Same,AParts.Same]

end Lemma.Link.QueryLists
