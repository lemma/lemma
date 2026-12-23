module
public import Proofs.ExecutionMerge
public import Proofs.Steps.OrderCalls
public import Specification.Ir.StrictStorage

/-! Storage for indexing conflict candidates. The comparison and index
operations use the same history even when either one stops. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution

namespace Lemma.Link.Merge

open eval.table

abbrev ConflictCost (rows stride : Nat) :=
  ConflictWrites rows (MergeWrites rows) (SortWrites rows stride)

def Active {M : Type} (c : SortHost M) (n : Nat) (prior : List Event) (s : M) : Prop :=
  ∃ writes, ConflictCost n c.stride writes ∧ c.trace.live s (prior ++ writes)

def Halted {M : Type} (c : SortHost M) (n : Nat) (prior : List Event)
    (reason : eval.storage.Stop) : Prop :=
  ∃ writes, ConflictCost n c.stride writes ∧ c.trace.failed (prior ++ writes) reason

structure KeyHost (M : Type) where
  sort : SortHost M
  buffer : IndexBuffer M
  start : ∀ {s n prior t}, Active sort n prior s → KeyTable.new = ok t →
    ∃ next, (buffer.index s = ok (.Ok t,next) ∧ Active sort n prior next) ∨
      ∃ reason, buffer.index s = ok (.Err reason,next) ∧ Halted sort n prior reason
  mark : ∀ {s n prior} {t out : KeyTable} {key value added},
    Active sort n prior s → t.entries.val.length < n → t.insert key value = ok (added,out) →
    ∃ next, (buffer.remember s t key value = ok (.Ok added,next,out) ∧ Active sort n prior next) ∨
      ∃ reason, buffer.remember s t key value = ok (.Err reason,next,t) ∧ Halted sort n prior reason
  store : ∀ {s n prior} {v dst : alloc.vec.Vec Usize} {x},
    Active sort n prior s → v.val.length < n → n ≤ Usize.max → v.push x = ok dst →
    ∃ next, (buffer.plantypingSlotSelfUsizeInst.store s v x = ok (.Ok (),next,dst) ∧
        Active sort n prior next) ∨
      ∃ reason, buffer.plantypingSlotSelfUsizeInst.store s v x = ok (.Err reason,next,v) ∧
        Halted sort n prior reason

namespace KeyHost

variable {M T : Type} {s : M} {prior : List Event} {n : Nat} {c : KeyHost M}

def Post (c : KeyHost M) (n : Nat) (prior : List Event) (post : T → Prop) :
    core.result.Result T eval.storage.Stop × M → Prop
  | (.Ok value,t) => Active c.sort n prior t ∧ post value
  | (.Err reason,_) => Halted c.sort n prior reason

theorem begin_call (h : c.sort.trace.live s prior) : Active c.sort n prior s :=
  ⟨[],.empty,by rwa [List.append_nil]⟩

theorem comparison {run : ArithmeticRun T} {x : T} {events}
    (here : Active c.sort n prior s) (call : ArithmeticCall run x events) :
    run c.sort.limbs s ⦃ r => c.Post n prior (· = x) r ⦄ := by
  obtain ⟨xs,paid,live⟩ := here
  have cost : ConflictCost n c.sort.stride events := .sort (.compare call.writes)
  obtain ⟨t,⟨granted,ok⟩ | ⟨reason,denied,fail⟩⟩ := call.call c.sort.magnitude live
  · change run c.sort.limbs s = _ at granted
    rw [granted,spec_ok]
    exact ⟨⟨_,paid.append cost,by rwa [← List.append_assoc]⟩,rfl⟩
  · change run c.sort.limbs s = _ at denied
    rw [denied,spec_ok]
    exact ⟨_,paid.append cost,by rwa [← List.append_assoc]⟩

def direct : KeyHost Unit where
  sort := .direct
  buffer := plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
  start := by
    intro s n prior t here get
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,get],here⟩⟩
  mark := by
    intro s n prior t out key value added here few put
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
      put,uncurry],here⟩⟩
  store := by
    intro s n prior v dst x here few room put
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,put],here⟩⟩

theorem result {call : CopyTrace.Call T Unit} {post : T → Prop}
    (spec : call ⦃ r => direct.Post n prior post r ⦄) :
    ∃ value, call = ok (.Ok value,()) ∧ post value := by
  obtain ⟨⟨r,⟨⟩⟩,run,h⟩ := spec_imp_exists spec
  cases r with
  | Ok x => exact ⟨x,run,h.2⟩
  | Err reason =>
    obtain ⟨_,_,bad⟩ := h
    exact False.elim bad

end KeyHost
end Lemma.Link.Merge
