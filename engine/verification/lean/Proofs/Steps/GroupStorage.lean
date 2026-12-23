module
public import Proofs.Steps.KeyedStorage

/-! A group header and its link each have their own spare capacity.
The mark array is reserved once for all input rows. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution

namespace Lemma.Link.Merge

def Pushes {M T : Type} (sort : SortHost M) (slot : plan.typing.Slot M T) : Prop :=
  ∀ {s n prior} {v dst : alloc.vec.Vec T} {x},
    Active sort n prior s → v.val.length < n → n ≤ Usize.max → v.push x = ok dst →
    ∃ next, (slot.store s v x = ok (.Ok (),next,dst) ∧ Active sort n prior next) ∨
      ∃ reason, slot.store s v x = ok (.Err reason,next,v) ∧ Halted sort n prior reason

structure GroupHost (M : Type) extends KeyHost M where
  groups : plan.typing.Slot M (alloc.vec.Vec Usize)
  links : plan.typing.Slot M (Option Usize)
  flags : plan.premises.TableBuffer M Bool
  group : Pushes sort groups
  link : Pushes sort links
  marks : sort.trace.Fresh flags 1

/-- The lookup index also records distinct (key length, range position)
pairs. Each new pair is justified by a separate row. -/
structure LookupHost (M : Type) extends GroupHost M where
  places : plan.typing.Slot M (Usize × Usize)
  place : Pushes sort places

namespace GroupHost

variable {M T : Type} {s : M} {prior : List Event} {n : Nat} {c : GroupHost M}

theorem direct_push (T : Type) : Pushes SortHost.direct
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot T) := by
  intro s n prior v dst x here few room put
  exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,put],here⟩⟩

def direct : GroupHost Unit where
  toKeyHost := .direct
  groups := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _
  links := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _
  flags := plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Bool
  group := direct_push _
  link := direct_push _
  marks := CopyTrace.direct_fresh Bool 1

theorem unmarked (here : Active c.sort n prior s) (count : Usize) (small : count.val ≤ n) :
    c.flags.fresh s count ⦃ r => c.Post n prior (· = alloc.vec.Vec.new Bool) r ⦄ := by
  obtain ⟨xs,paid,live⟩ := here
  have space : ConflictCost n c.sort.stride (freshEvents count.val 1) := .space small (by decide)
  obtain ⟨t,⟨granted,ok⟩ | ⟨reason,denied,fail⟩⟩ := c.marks live count
  · rw [granted,spec_ok]
    exact ⟨⟨_,paid.append space,by rwa [← List.append_assoc]⟩,rfl⟩
  · rw [denied,spec_ok]
    exact ⟨_,paid.append space,by rwa [← List.append_assoc]⟩

theorem sweep {P : Slice Bool → Prop}
    {call : Result (core.result.Result Unit eval.storage.Stop × Slice Bool × M)}
    (here : Active c.sort n prior s)
    (run : ∀ {xs}, c.sort.Live n xs s → call ⦃ r => c.sort.Marked n xs P r ⦄) :
    ∃ next, (∃ dst, call = ok (.Ok (),dst,next) ∧ Active c.sort n prior next ∧ P dst) ∨
      ∃ reason dst, call = ok (.Err reason,dst,next) ∧ Halted c.sort n prior reason := by
  obtain ⟨xs,paid,live⟩ := here
  obtain ⟨⟨r,dst,t⟩,get,post⟩ := spec_imp_exists (run (SortHost.begin_call live))
  cases r with
  | Err reason =>
    obtain ⟨ys,bill,fail⟩ := post
    exact ⟨t,.inr ⟨reason,dst,get,_,paid.append (.sort bill),by rwa [← List.append_assoc]⟩⟩
  | Ok done =>
    obtain ⟨⟨ys,bill,there⟩,ok⟩ := post
    exact ⟨t,.inl ⟨dst,get,⟨_,paid.append (.sort bill),by rwa [← List.append_assoc]⟩,ok⟩⟩

end GroupHost

def LookupHost.direct : LookupHost Unit where
  toGroupHost := .direct
  places := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _
  place := GroupHost.direct_push _

end Lemma.Link.Merge
