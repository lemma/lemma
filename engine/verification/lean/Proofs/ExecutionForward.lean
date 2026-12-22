module
public import Specification.Ir.ReferenceStorage
public import Proofs.ExecutionLiteral

/-! A fresh read vector can survive multiple successful appends before
the step encounters a missing condition. Each append observes its own
capacity and the state reached by all previous allocations. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {state : M}
    {prior : List Event} {h : heap.Heap} {n limit : Nat} {s : outcome.Stepped}

structure ForwardBuffer (host : storage.Storage M) (m : Machine) (initial : M)
    (baseEvents : List Event) where
  live : M → List Event → Prop
  here : live initial baseEvents
  growth : Growth
  stride : Usize
  size : stride.val ≤ 16
  seen : ∀ t (v : alloc.vec.Vec outcome.Place),
    let events := baseEvents ++ forwardReads growth stride.val v.val.length
    live t events → growth.At host m live stride t events v

namespace ForwardBuffer

variable (b : ForwardBuffer host m state prior)

def history (count : Nat) := prior ++ forwardReads b.growth b.stride.val count

def At (t : M) (count : Nat) : Prop :=
  b.live t (b.history count) ∧ Passed m (b.history count)

theorem start (passed : Passed m prior) : b.At state 0 := by
  simpa [At,history,forwardReads,Growth.writes] using And.intro b.here passed

theorem next (k : Nat) :
    b.history (k + 1) = b.history k ++ b.growth.push b.stride.val k := by
  unfold history forwardReads
  rw [b.growth.writes_add _ _ k 1]
  simp [Growth.writes]

def Pays (count limit : Nat) (call : Result (core.result.Result outcome.Stepped storage.Stop × M))
    (expected : outcome.Stepped) : Prop :=
  ∃ k, count ≤ k ∧ k ≤ limit ∧ ∃ t,
    (call = ok (.Ok expected,t) ∧ b.At t k) ∨
    (∃ reason, call = ok (.Err reason,t) ∧ GrowthStop m (b.history k) reason)

theorem returned {t : M} (atSlot : b.At t n) (le : n ≤ limit) :
    b.Pays n limit (ok (.Ok s,t)) s :=
  ⟨_,le_rfl,le,t,.inl ⟨rfl,atSlot⟩⟩

theorem push {t : M} {v dest : alloc.vec.Vec outcome.Place} {p : outcome.Place}
    (width : m.bits = Usize.numBits) (ready : b.At t v.val.length)
    (write : v.push p = ok dest) :
    ∃ next, (∃ i, storage.append host t v p = ok (.Ok i,next,dest) ∧
        b.At next (v.val.length + 1)) ∨
      ∃ reason, storage.append host t v p = ok (.Err reason,next,v) ∧
        GrowthStop m (b.history (v.val.length + 1)) reason := by
  have small : v.val.length < Usize.max := by
    unfold alloc.vec.Vec.push at write
    dsimp only at write
    split at write
    · rename_i fit
      simp only [Bool.or_eq_true, decide_eq_true_eq] at fit
      scalar_tac
    · simp at write
  obtain ⟨⟨decision,next,row⟩,call,status⟩ :=
    spec_imp_exists (Growth.append_checked (b.seen t v ready.1) p ready.1 ready.2 width small)
  refine ⟨next, ?_⟩
  dsimp only at status
  cases decision with
  | Ok i =>
    obtain ⟨_,pushed,alive,pass,_⟩ := status
    rw [write,ok.injEq] at pushed
    subst row
    exact .inl ⟨i,call,by rw [At,b.next]; exact ⟨alive,pass⟩⟩
  | Err reason =>
    obtain ⟨kind,rfl,failed⟩ := status
    refine .inr ⟨reason,call,?_⟩
    rw [b.next]
    have denial := failed []
    rw [List.append_nil] at denial
    exact growthStop_of kind denial

end ForwardBuffer

end Lemma.Ir.Execution
