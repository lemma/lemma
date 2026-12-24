module
public import Proofs.Veto.ScalarSchedulePair

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open Execution.Conditions

variable {c : Ctx} {es : List Entry} {d : Region c} {π g h : Place} {guards : List Place}

/-- A single choice cannot count towards two different terminal guards. -/
theorem Uses.unique {P : Program} (left : Uses P g π) (right : Uses P h π)
    (last : Terminal P g) (other : Terminal P h) : g = h := by
  obtain ⟨Φ,x,test,y,ty,rfl,one⟩ := left
  obtain ⟨Ψ,z,check,w,t,eq,two⟩ := right
  cases eq
  exact shared_terminal one last two other .here .here

private theorem pairs (distinct : guards.Nodup)
    (counted : ∀ g ∈ guards, Repeated d es g ∧ Terminal c.prog g) :
    ∃ uses : List Place, uses.Nodup ∧ uses.length = 2 * guards.length ∧
      ∀ p ∈ uses, HasEntry es p ∧ ∃ g ∈ guards, Uses c.prog g p := by
  induction guards with
  | nil => exact ⟨[],by simp⟩
  | cons g gs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    have later := fun h (mem : h ∈ gs) => counted h (List.mem_cons_of_mem _ mem)
    obtain ⟨uses,nd,len,inside⟩ := ih unique later
    obtain ⟨⟨p,q,diff,_,ep,left,_,eq,right⟩,last⟩ := counted g List.mem_cons_self
    have free : ∀ r, Uses c.prog g r → r ∉ uses := by
      intro r use mem
      obtain ⟨_,h,found,test⟩ := inside r mem
      exact fresh ((use.unique test last (later h found).2).symm ▸ found)
    refine ⟨p :: q :: uses,?_,?_,?_⟩
    · simp [diff,free p left,free q right,nd]
    · simp [len,Nat.mul_add]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨ep,g,List.mem_cons_self,left⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨eq,g,List.mem_cons_self,right⟩
      obtain ⟨entry,h,mem,use⟩ := inside r hr
      exact ⟨entry,h,List.mem_cons_of_mem _ mem,use⟩

theorem guard_bound (distinct : guards.Nodup)
    (counted : ∀ g ∈ guards, Repeated d es g ∧ Terminal c.prog g) :
    2 * guards.length ≤ es.length := by
  obtain ⟨uses,nd,len,inside⟩ := pairs distinct counted
  have sub : uses ⊆ es.map Entry.place := by
    intro p mem
    obtain ⟨e,he,loc⟩ := (inside p mem).1
    exact List.mem_map.mpr ⟨e,he,loc⟩
  have bound := nd.length_le_of_subset sub
  rw [List.length_map,len] at bound
  exact bound

/-- Each selected terminal consumes at least two distinct memo rows.
The target pass is accounted for separately, even if it is also on the
guard list. The bound concerns passes, not the cost of each pass. -/
theorem pass_bound (π : Place) (distinct : guards.Nodup)
    (counted : ∀ g ∈ guards, Repeated d es g ∧ Terminal c.prog g) :
    2 * guards.length ≤ es.length ∧
      (DecisionSchedule.passes π guards).length ≤ es.length + 2 := by
  have bound := guard_bound distinct counted
  rw [DecisionSchedule.pass_count,Nat.mul_add]
  exact ⟨bound,by omega⟩

/-- An exact list of repeated terminal identities exists within the
memo. Its definition uses only structural repetition and forwarding. -/
theorem finite_schedule (d : Region c) (law : TotalLaw c es) :
    ∃ guards : List Place, guards.Nodup ∧
      (∀ g, g ∈ guards ↔ Repeated d es g ∧ Terminal c.prog g) ∧
      2 * guards.length ≤ es.length := by
  classical
  let guards := (es.map Entry.place).filter
    (fun g => decide (Repeated d es g ∧ Terminal c.prog g))
  have distinct : guards.Nodup := law.1.1.filter _
  have exactList : ∀ g, g ∈ guards ↔ Repeated d es g ∧ Terminal c.prog g := by
    intro g
    simp only [guards,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨p,_,_,_,mem,use,_⟩ := h.1
    obtain ⟨e,he,loc⟩ := use.entry law mem
    exact List.mem_map.mpr ⟨e,he,loc⟩
  exact ⟨guards,distinct,exactList,guard_bound distinct (fun h hh => (exactList h).mp hh)⟩

end Lemma.Ir.ScalarSchedule
