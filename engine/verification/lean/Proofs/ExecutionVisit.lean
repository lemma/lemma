module
public import Proofs.ExecutionSchedule
public import Specification.Ir.ExplanationStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.eval.storage

variable {M T : Type} {host : Storage M} {m : Machine} {initial state : M}
    {s : stacks.PlaceStack} {events : List Event}

structure VisitHost (host : Storage M) (m : Machine) (initial : M) extends EvalHost host m initial true where
  retain : ∀ {state s events}, StackHistory host m initial true state s events →
    ∀ {T : Type}, TraceItem T → ∀ row : alloc.vec.Vec T, ∃ b : Buffer,
      b.At host state row row.len m events ∧ b.stride.val ≤ 24

theorem visit_events (position : Usize) (index reads : Buffer) :
    index.events position ++ reads.events position =
      explanationVisit position.val index.capacity.val reads.capacity.val
        index.stride.val reads.stride.val := by
  simp [Buffer.events, requested, explanationVisit, appendEvents]

/-- At a failed append the checked operation returns the unmodified buffer.
The allocator saw the complete history up to that position. -/
def RetainStop (host : Storage M) (m : Machine) (initial : M) (bound : Nat) (reason : Stop) : Prop :=
  ∃ (T : Type) (row : alloc.vec.Vec T) (value : T), ∃ state s events next, ∃ b : Buffer,
    TraceItem T ∧ StackHistory host m initial true state s events ∧
    row.len.val < bound ∧ b.At host state row row.len m events ∧ b.stride.val ≤ 24 ∧
    storage.append host state row value = ok (.Err reason,next,row) ∧
    ∀ rest, ResourceFailureAt m ((events ++ b.events row.len) ++ rest)
      (stopAt (row.len.val+1) b.stride reason)

theorem RetainStop.refused {bound : Nat} {reason : Stop}
    (failure : RetainStop host m initial bound reason)
    (fits : bound < 2 ^ m.bits) (layout : bound * 24 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ (T : Type) (row : alloc.vec.Vec T), ∃ state s events, ∃ b : Buffer,
      TraceItem T ∧ StackHistory host m initial true state s events ∧
      row.len.val < bound ∧ b.At host state row row.len m events ∧
      b.capacity.val < row.len.val + 1 ∧
      m.grants (events ++ [.index (row.len.val+1)]) ((row.len.val+1) * b.stride.val) = false := by
  obtain ⟨T,row,_,state,s,events,_,b,item,hist,lt,observed,small,_,stop⟩ := failure
  have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left bound small) layout
  obtain ⟨kind,grow,grant⟩ := Buffer.denied hist.passed lt fits room stop
  exact ⟨kind,T,row,state,s,events,b,item,hist,lt,observed,grow,grant⟩

theorem StackHistory.save (history : StackHistory host m initial true state s events)
    (physical : VisitHost host m initial) (width : m.bits = Usize.numBits)
    (item : TraceItem T) (row : alloc.vec.Vec T) (x : T) {bound : Nat}
    (lt : row.val.length < bound) :
    ∃ r next out, storage.append host state row x = ok (r,next,out) ∧
      match r with
      | .Err reason => RetainStop host m initial bound reason
      | .Ok _ => out.val = row.val ++ [x] ∧
        ∃ later, StackHistory host m initial true next s later := by
  obtain ⟨b,observed,small⟩ := physical.retain history item row
  have hl : row.len.val = row.val.length := by simp
  obtain ⟨⟨r,next,out⟩,call,post⟩ := spec_imp_exists
    (append_spec host state row x b.capacity b.stride history.passed width observed.layout
      (by simpa only [hl] using observed.grant))
  refine ⟨r,next,out,call,?_⟩
  cases r with
  | Err reason =>
    obtain ⟨eq,fail⟩ := post
    change out = row at eq
    subst out
    refine ⟨T,row,x,state,s,events,next,b,item,history,by omega,observed,small,call,?_⟩
    simpa only [Buffer.events,hl] using fail
  | Ok k =>
    obtain ⟨_,eq,pass,_⟩ := post
    exact ⟨eq,_,history.retain rfl item observed call (by simpa only [Buffer.events,hl] using pass)⟩

end Lemma.Ir.Execution
