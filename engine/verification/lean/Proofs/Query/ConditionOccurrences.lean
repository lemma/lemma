module
public import Proofs.Query.ConditionAdd
public import Proofs.Query.ConditionAnchors
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions QueryTable PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}

def remember (xs : List Nat) (k : Nat) := if k ∈ xs then xs else xs ++ [k]

theorem remember_length (xs : List Nat) (k : Nat) : (remember xs k).length ≤ xs.length + 1 := by
  unfold remember
  split <;> simp

@[simp] theorem mem_remember {xs : List Nat} {k x : Nat} :
    x ∈ remember xs k ↔ x = k ∨ x ∈ xs := by
  unfold remember
  split <;> simp <;> grind

/-- The scan records each guard once, in the order of its second use. -/
structure Occurs (v : query.conditions.Occurrences) (log : List Nat) : Prop where
  tracked : ∃ xs ys, IdSetRep v.seen xs ∧ IdSetRep v.repeated ys ∧
    xs.length ≤ log.length ∧ ys.length ≤ log.length ∧
    (∀ x, x ∈ xs ↔ x ∈ log) ∧ (∀ x, x ∈ ys ↔ 2 ≤ log.count x)

theorem note {s : query.table.IdSet} {xs : List Nat} {g : Usize}
    (cost : Budget host m live word slot bound)
    (rep : IdSetRep s xs) (small : xs.length < bound)
    (active : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ dst next,
      (s.try_insert (table.IndexBuffer.Blanket host) g state =
        ok (.Ok (decide (g.val ∉ xs)),dst,next) ∧ live next (prior ++ writes) ∧
          Passed m (prior ++ writes) ∧ IdSetRep dst (remember xs g.val)) ∨
      (s.try_insert (table.IndexBuffer.Blanket host) g state =
        ok (.Err .Refused,dst,next) ∧ GrowthStop m (prior ++ writes) .Refused) := by
  have room := cost.room
  obtain ⟨writes,bill,next,step⟩ :=
    cost.merge.decision_insert cost.width active paid rep small (by omega) g
  have fit := bill.layout cost.layout cost.items
  rcases step with ⟨added,dst,call,here,pass,direct⟩ | ⟨reason,dst,call,stop⟩
  · have result := idSet_insert_spec rep g (by omega)
    rw [direct,spec_ok] at result
    exact ⟨_,fit,dst,next,.inl ⟨by rw [call,← result.1],here,pass,result.2⟩⟩
  · obtain rfl := (stop.denied paid fit).1
    exact ⟨_,fit,dst,next,.inr ⟨call,stop⟩⟩

theorem record {v : query.conditions.Occurrences} {log : List Nat} (g : Usize)
    (cost : Budget host m live word slot bound)
    (rep : Occurs v log) (small : log.length < bound)
    (active : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ dst next,
      (v.record (table.IndexBuffer.Blanket host) g state =
        ok (.Ok (),dst,next) ∧ live next (prior ++ writes) ∧
          Passed m (prior ++ writes) ∧ Occurs dst (g.val :: log)) ∨
      (v.record (table.IndexBuffer.Blanket host) g state =
        ok (.Err .Refused,dst,next) ∧ GrowthStop m (prior ++ writes) .Refused) := by
  obtain ⟨xs,ys,seen,again,lx,ly,first,second⟩ := rep.tracked
  obtain ⟨w,fit,s,t,ok₁ | denied⟩ := note (g := g) cost seen (by omega) active paid
  case inr =>
    exact ⟨_,fit,{v with seen := s},t,.inr ⟨by simp only [query.conditions.Occurrences.record,denied.1,bind_ok,
      uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],denied.2⟩⟩
  obtain ⟨call,here,pass,r⟩ := ok₁
  have len : (remember xs g.val).length ≤ (g.val :: log).length :=
    (remember_length _ _).trans (by simp [lx])
  have same : ∀ x, x ∈ remember xs g.val ↔ x ∈ g.val :: log := by simp [first]
  simp only [query.conditions.Occurrences.record,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  by_cases hit : g.val ∈ xs
  · obtain ⟨u,space,d,z,ok₂ | denied⟩ := note (g := g) cost again (by omega) here pass
    case inr =>
      rw [List.append_assoc] at denied
      exact ⟨_,fit.append space,⟨s,d⟩,z,.inr ⟨by simp [hit,denied.1,uncurry,
        WorldId.from_err],denied.2⟩⟩
    rw [List.append_assoc] at ok₂
    refine ⟨_,fit.append space,⟨s,d⟩,z,.inl ⟨by simp [hit,ok₂.1,uncurry
      ],ok₂.2.1,ok₂.2.2.1,
      ⟨_,_,r,ok₂.2.2.2,len,(remember_length _ _).trans (by simp [ly]),same,?_⟩⟩⟩
    intro x
    by_cases eq : x = g.val
    · subst x
      simp [(first _).mp hit]
    · simp [eq,Ne.symm eq,second]
  · refine ⟨_,fit,{v with seen := s},t,.inl ⟨by simp [hit],here,pass,
      ⟨_,_,r,again,len,by simp; omega,same,?_⟩⟩⟩
    intro x
    by_cases eq : x = g.val
    · subst x
      have absent : g.val ∉ log := mt (first _).mpr hit
      simp [second,List.count_eq_zero_of_not_mem absent]
    · simp [Ne.symm eq,second]

end Lemma.Ir.Execution.Conditions
