module
public import Proofs.Math.LimbCalls

/-! A sort alternates between growing a position vector and comparing
two existing keys. Both use the same allocation history. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution

namespace Lemma.Link.Merge

inductive SortWrites (n stride : Nat) : List Event → Prop where
  | empty : SortWrites n stride []
  | positions {k} : k ≤ n → SortWrites n stride (freshEvents k stride)
  | compare {xs} : ComparisonWrites xs → SortWrites n stride xs
  | append {xs ys} : SortWrites n stride xs → SortWrites n stride ys →
      SortWrites n stride (xs ++ ys)

structure SortHost (M : Type) where
  trace : CopyTrace M
  stride : Nat
  limbs : plan.premises.TableBuffer M U32
  slots : plan.premises.TableBuffer M Usize
  magnitude : trace.Fresh limbs 4
  positions : trace.Fresh slots stride

namespace SortHost

variable {M T : Type} {s : M} {prior : List Event} {n : Nat} {c : SortHost M}

def Live (c : SortHost M) (n : Nat) (prior : List Event) (s : M) : Prop :=
  ∃ writes, SortWrites n c.stride writes ∧ c.trace.live s (prior ++ writes)

def Stopped (c : SortHost M) (n : Nat) (prior : List Event) (reason : eval.storage.Stop) : Prop :=
  ∃ writes, SortWrites n c.stride writes ∧ c.trace.failed (prior ++ writes) reason

def Post (c : SortHost M) (n : Nat) (prior : List Event) (post : T → Prop) :
    core.result.Result T eval.storage.Stop × M → Prop
  | (.Ok value,t) => c.Live n prior t ∧ post value
  | (.Err reason,_) => c.Stopped n prior reason

/-- A conflict sweep updates the caller's marks in place. A refusal
preserves the history up to that comparison or buffer reservation.
Only a completed sweep publishes the new marks. -/
def Marked (c : SortHost M) (n : Nat) (prior : List Event) (post : Slice Bool → Prop) :
    core.result.Result Unit eval.storage.Stop × Slice Bool × M → Prop
  | (.Ok (),marked,t) => c.Live n prior t ∧ post marked
  | (.Err reason,_,_) => c.Stopped n prior reason

theorem begin_call (h : c.trace.live s prior) : c.Live n prior s :=
  ⟨[],.empty,by rwa [List.append_nil]⟩

theorem follow {writes : List Event} {call : CopyTrace.Call T M} {x : T}
    (here : c.Live n prior s) (cost : SortWrites n c.stride writes)
    (result : ∀ {xs}, c.trace.live s xs → c.trace.Returns (xs ++ writes) call x) :
    call ⦃ r => c.Post n prior (· = x) r ⦄ := by
  obtain ⟨xs,paid,live⟩ := here
  obtain ⟨t,⟨granted,ok⟩ | ⟨reason,denied,fail⟩⟩ := result live
  · rw [granted,spec_ok]
    exact ⟨⟨_,paid.append cost,by rwa [← List.append_assoc]⟩,rfl⟩
  · rw [denied,spec_ok]
    exact ⟨_,paid.append cost,by rwa [← List.append_assoc]⟩

theorem fresh (here : c.Live n prior s) (count : Usize) (small : count.val ≤ n) :
    c.slots.fresh s count ⦃ r => c.Post n prior (· = alloc.vec.Vec.new Usize) r ⦄ :=
  follow here (.positions small) (fun live => c.positions live count)

theorem comparison {run : ArithmeticRun T} {x : T} {events}
    (here : c.Live n prior s) (call : ArithmeticCall run x events) :
    run c.limbs s ⦃ r => c.Post n prior (· = x) r ⦄ :=
  follow here (.compare call.writes) (fun live => call.call c.magnitude live)

def direct : SortHost Unit where
  trace := .direct
  stride := 8
  limbs := plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32
  slots := plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Usize
  magnitude := CopyTrace.direct_fresh _ _
  positions := CopyTrace.direct_fresh _ _

theorem result {call : CopyTrace.Call T Unit} {post : T → Prop}
    (spec : call ⦃ r => direct.Post n prior post r ⦄) :
    ∃ value, call = ok (.Ok value,()) ∧ post value := by
  obtain ⟨⟨r,⟨⟩⟩,run,h⟩ := spec_imp_exists spec
  cases r with
  | Ok x => exact ⟨x,run,h.2⟩
  | Err reason =>
    obtain ⟨_,_,bad⟩ := h
    exact False.elim bad

end SortHost
end Lemma.Link.Merge
