module
public import Proofs.ExecutionStacks

/-! The stack keeps its allocation when a dependency completes. Each checked push
updates the same pending places and cursors as an ordinary machine step. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Machine

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.eval.storage

variable {M : Type}

inductive StackHistory (host : Storage M) (m : Machine) (initial : M) :
    M → stacks.PlaceStack → List Event → Prop where
  | start {s} (fresh : stacks.PlaceStack.new = ok s) : StackHistory host m initial initial s []
  | push {state next s t p events b} (before : StackHistory host m initial state s events)
      (atTop : Buffer.At b host state s.items s.top m events)
      (reserved : Backed host state next s.items (s.top.val+1) b.capacity)
      (pushed : stacks.PlaceStack.push s p = ok t)
      (passed : Passed m (events ++ b.events s.top)) :
      StackHistory host m initial next t (events ++ b.events s.top)
  | pop {state s t p events} (before : StackHistory host m initial state s events)
      (popped : stacks.PlaceStack.pop s = ok (p,t)) : StackHistory host m initial state t events

variable {host : Storage M} {m : Machine} {initial state : M}
  {s : stacks.PlaceStack} {events : List Event}

theorem StackHistory.passed (history : StackHistory host m initial state s events) :
    Passed m events := by
  induction history with
  | start => simp [Passed]
  | push _ _ _ _ pass _ => exact pass
  | pop _ _ ih => exact ih

/-- The host reports the capacity and its allocation decision at each observed state. -/
def StackHost (host : Storage M) (m : Machine) (initial : M) : Prop :=
  ∀ {state s events}, StackHistory host m initial state s events →
    ∃ b : Buffer, b.At host state s.items s.top m events

def StackStop (host : Storage M) (m : Machine) (initial : M) (bound : Nat) (reason : Stop) : Prop :=
  ∃ state s events, ∃ b : Buffer, StackHistory host m initial state s events ∧
    s.top.val < bound ∧ b.At host state s.items s.top m events ∧
    ∀ rest, ResourceFailureAt m ((events ++ b.events s.top) ++ rest)
      (stopAt (s.top.val+1) b.stride reason)

/-- Only pushes below the proved bound on pending places need backing. -/
def StackRoom (host : Storage M) (m : Machine) (initial : M) (bound : Nat) : Prop :=
  ∀ {state s events} {b : Buffer}, StackHistory host m initial state s events →
    s.top.val < bound → b.At host state s.items s.top m events →
    Sufficient m (events ++ b.events s.top)

theorem StackRoom.of_grants {bound : Nat} (fits : bound < 2 ^ m.bits)
    (layout : ∀ {state s events} {b : Buffer}, StackHistory host m initial state s events →
      b.At host state s.items s.top m events → bound * b.stride.val < 2 ^ (m.bits - 1))
    (grant : ∀ {state s events} {b : Buffer}, StackHistory host m initial state s events →
      b.At host state s.items s.top m events → s.top.val < bound →
      b.capacity.val < s.top.val+1 →
      m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * b.stride.val) = true) :
    StackRoom host m initial bound := by
  intro state s events b hist lt atTop
  have check : s.top.val+1 < 2 ^ m.bits := Nat.lt_of_le_of_lt lt fits
  have index := hist.passed.push (e := .index (s.top.val+1)) (by simp [Event.check,check])
  refine (passed_iff.mp ?_).2
  by_cases grow : b.capacity.val < s.top.val+1
  · have size := lt_of_le_of_lt (Nat.mul_le_mul_right b.stride.val lt) (layout hist atTop)
    have allocated := index.push (e := .allocate ((s.top.val+1)*b.stride.val))
      (by simp [Event.check,size,grant hist atTop lt grow])
    simpa [Buffer.events,requested,grow] using allocated
  · simpa [Buffer.events,requested,grow] using index

theorem StackRoom.no_stop {bound : Nat} (room : StackRoom host m initial bound)
    (reason : Stop) : ¬ StackStop host m initial bound reason := by
  rintro ⟨state,s,events,b,hist,lt,atTop,failed⟩
  have fits : InputFits m (events ++ b.events s.top) := by
    intro n hn
    rcases List.mem_append.mp hn with old | new
    · exact (passed_iff.mp hist.passed).1 n old
    · simp [Buffer.events, requested] at new
  exact no_failure fits (room hist lt atTop) _ (by simpa using failed [])

/-- If the entire pending stack fits the platform layout, a stop requires
an actual denied growth request. Reusing an inactive slot cannot stop. -/
theorem StackStop.refused {bound : Nat} {reason : Stop}
    (failure : StackStop host m initial bound reason) (fits : bound < 2 ^ m.bits)
    (layout : ∀ {state s events} {b : Buffer}, StackHistory host m initial state s events →
      b.At host state s.items s.top m events → bound * b.stride.val < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ state s events, ∃ b : Buffer,
      StackHistory host m initial state s events ∧ b.At host state s.items s.top m events ∧
      s.top.val < bound ∧ b.capacity.val < s.top.val+1 ∧
      m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * b.stride.val) = false := by
  obtain ⟨state,s,events,b,hist,lt,atTop,stop⟩ := failure
  have check : s.top.val+1 < 2 ^ m.bits := Nat.lt_of_le_of_lt lt fits
  have index := hist.passed.push (e := .index (s.top.val+1)) (by simp [Event.check,check])
  have denied : ¬ Passed m (events ++ b.events s.top) := by
    intro passed
    obtain ⟨hi,hs⟩ := passed_iff.mp passed
    exact no_failure hi hs _ (by simpa using stop [])
  have grow : b.capacity.val < s.top.val+1 := by
    by_contra ng
    exact denied (by simpa [Buffer.events,requested,ng] using index)
  have size := lt_of_le_of_lt (Nat.mul_le_mul_right b.stride.val lt) (layout hist atTop)
  have grant : m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * b.stride.val) = false := by
    by_contra ng
    have allocated := index.push (e := .allocate ((s.top.val+1)*b.stride.val))
      (by simp [Event.check,size,show m.grants _ _ = true from Bool.eq_true_of_not_eq_false ng])
    exact denied (by simpa [Buffer.events,requested,grow] using allocated)
  have failed : ResourceFailureAt m ((events ++ b.events s.top) ++ [])
      (.refused ((s.top.val+1)*b.stride.val)) :=
    ⟨events ++ [Event.index (s.top.val+1)],.allocate ((s.top.val+1)*b.stride.val),[],by simp [Buffer.events,requested,grow],
      by simp [Event.check,size,grant],index⟩
  have same := (stop []).unique failed
  refine ⟨?_,state,s,events,b,hist,atTop,lt,grow,grant⟩
  cases reason <;> simp [stopAt] at same ⊢

/-- The native pending frame is a place and one cursor. For admitted
requests, a checked stack cannot exhaust an index or overflow its layout. -/
theorem StackStop.native {reason : Stop} (failure : StackStop host m initial (2^30) reason)
    (native : m.bits = 64)
    (stride : ∀ {state s events} {b : Buffer}, StackHistory host m initial state s events →
      b.At host state s.items s.top m events → b.stride.val = 24) :
    reason = .Refused ∧ ∃ state s events, ∃ b : Buffer,
      StackHistory host m initial state s events ∧ b.At host state s.items s.top m events ∧
      s.top.val < 2 ^ 30 ∧ b.capacity.val < s.top.val+1 ∧
      m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * 24) = false := by
  obtain ⟨refused,state,s,events,b,hist,observed,lt,grow,denied⟩ :=
    failure.refused (by rw [native]; decide) (by
      intro state s events b hist atTop
      rw [native,stride hist atTop]
      decide)
  rw [stride hist observed] at denied
  exact ⟨refused,state,s,events,b,hist,observed,lt,grow,denied⟩

theorem StackHistory.schedule (history : StackHistory host m initial state s events)
    (physical : StackHost host m initial) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length) {bound : Nat} (lt : s.top.val < bound) (p : stacks.Pending) :
    stacks.PlaceStack.try_push host s state p ⦃ r => match r.1 with
      | .Err reason => r.2.1 = s ∧ StackStop host m initial bound reason
      | .Ok _ => stacks.PlaceStack.push s p = ok r.2.1 ∧
        ∃ later, StackHistory host m initial r.2.2 r.2.1 later ⦄ := by
  obtain ⟨b,observed⟩ := physical history
  refine spec_mono (try_stack_push_spec host state s p b history.passed width live observed) ?_
  rintro ⟨result,t,next⟩ post
  cases result with
  | Err reason => exact ⟨post.1,state,s,events,b,history,lt,observed,post.2⟩
  | Ok =>
    obtain ⟨_,_,_,push,pass,reserved⟩ := post
    exact ⟨push,_,history.push observed reserved push pass⟩

end Lemma.Ir.Execution
