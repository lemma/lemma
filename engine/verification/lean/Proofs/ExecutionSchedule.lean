module
public import Proofs.ExecutionStacks
public import Specification.Ir.EvalStorage
public import Proofs.Memo.Denial
public import Proofs.Memo.Storage

/-! The stack keeps its allocation when a dependency completes. Each checked push
updates the same pending places and cursors as an ordinary machine step. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Machine

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.eval.storage

variable {M : Type}

/-- The allocator's observations belong to root storage and one physical memo, at its
actual point in the execution. -/
structure MemoBuffers (host : Storage M) (m : Machine) (state : M) (events : List Event) where
  live : M → List Event → Prop
  here : live state events
  place : Usize
  placeSize : place.val ≤ 16
  places : FreshHost outcome.Place host m live place
  entry : Usize
  word : Usize
  entrySize : entry.val ≤ 32
  wordSize : word.val ≤ 8
  entries : FreshHost outcome.Entry host m live entry
  slots : FreshHost Usize host m live word

/-- Each root or memo transition retains the actual translated call and its result.
The count bounds the requested entry position, including initial capacity. -/
inductive MemoAction (host : Storage M) (m : Machine) (state : M) (events : List Event) :
    M → Nat → List Event → Option Stop → Prop where
  | places {n : Usize} {next result} (b : MemoBuffers host m state events)
      (call : plan.premises.TableBuffer.Blanket.fresh outcome.Place host state n = ok (result,next)) :
      MemoAction host m state events next n.val (rootStorage n.val b.place.val)
        (match result with | .Ok _ => none | .Err reason => some reason)
  | start {n : Usize} {next result} (b : MemoBuffers host m state events)
      (call : outcome.Memo.try_with_capacity host n state = ok (result,next)) :
      MemoAction host m state events next n.val (memoStart n.val b.entry.val b.word.val)
        (match result with | .Ok _ => none | .Err reason => some reason)
  | write {e out : outcome.Memo} {value next result capacity}
      (b : MemoBuffers host m state events)
      (space : AtCapacity capacity host m b.live b.entry state events e.entries)
      (call : outcome.Memo.try_push host e value state = ok (result,out,next)) :
      MemoAction host m state events next (e.entries.val.length + 1)
        (memoWrite capacity b.entry.val b.word.val e.entries.val.length e.slots.val.length
          (Lemma.Bytes.grownSlots e.slots.val.length))
        (match result with | .Ok _ => none | .Err reason => some reason)

inductive StackHistory (host : Storage M) (m : Machine) (initial : M) :
    M → stacks.PlaceStack → List Event → Prop where
  | start {s} (fresh : stacks.PlaceStack.new = ok s) : StackHistory host m initial initial s []
  | push {state next s t p events b} (before : StackHistory host m initial state s events)
      (atTop : Buffer.At b host state s.items s.top m events)
      (reserved : Backed host state next s.items (s.top.val+1) b.capacity)
      (pushed : stacks.PlaceStack.push s p = ok t)
      (passed : Passed m (events ++ b.events s.top)) :
      StackHistory host m initial next t (events ++ b.events s.top)
  | memo {state next s prior n writes} (before : StackHistory host m initial state s prior)
      (act : MemoAction host m state prior next n writes none)
      (passed : Passed m (prior ++ writes)) :
      StackHistory host m initial next s (prior ++ writes)
  | pop {state s t p events} (before : StackHistory host m initial state s events)
      (popped : stacks.PlaceStack.pop s = ok (p,t)) : StackHistory host m initial state t events

variable {host : Storage M} {m : Machine} {initial state : M}
  {s : stacks.PlaceStack} {events : List Event}

theorem StackHistory.passed (history : StackHistory host m initial state s events) :
    Passed m events := by
  induction history with
  | start => simp [Passed]
  | push _ _ _ _ pass _ => exact pass
  | memo _ _ pass _ => exact pass
  | pop _ _ ih => exact ih

/-- The host reports the capacity and its allocation decision at each observed state. -/
def StackHost (host : Storage M) (m : Machine) (initial : M) : Prop :=
  ∀ {state s events}, StackHistory host m initial state s events →
    ∃ b : Buffer, b.At host state s.items s.top m events

structure EvalHost (host : Storage M) (m : Machine) (initial : M) : Prop where
  stack : StackHost host m initial
  start : ∀ {state s events}, StackHistory host m initial state s events →
    Nonempty (MemoBuffers host m state events)
  write : ∀ {state s events}, StackHistory host m initial state s events →
    ∀ e : outcome.Memo, ∃ (b : MemoBuffers host m state events) (capacity : Nat),
      AtCapacity capacity host m b.live b.entry state events e.entries

def MemoStop (host : Storage M) (m : Machine) (initial : M) (bound : Nat) (reason : Stop) : Prop :=
  ∃ state s events next n writes,
    StackHistory host m initial state s events ∧ n ≤ bound ∧
    MemoAction host m state events next n writes (some reason) ∧
    Lemma.Link.PlanRoom.GrowthStop m (events ++ writes) reason

theorem MemoStop.mono {a b : Nat} {reason : Stop} (le : a ≤ b)
    (stopped : MemoStop host m initial a reason) : MemoStop host m initial b reason := by
  obtain ⟨state,s,events,next,n,writes,hist,lt,act,fail⟩ := stopped
  exact ⟨state,s,events,next,n,writes,hist,lt.trans le,act,fail⟩

theorem MemoStop.refused {bound : Nat} {reason : Stop}
    (failure : MemoStop host m initial bound reason)
    (fits : 32 * bound < 2 ^ (m.bits - 1)) (minimum : 128 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ state s events next n writes,
      StackHistory host m initial state s events ∧ n ≤ bound ∧
      MemoAction host m state events next n writes (some reason) ∧
      ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
        m.grants (events ++ before) bytes = false := by
  obtain ⟨state,s,events,next,n,writes,hist,le,act,fail⟩ := failure
  have room : Addressable m.bits writes := by
    generalize some reason = result at act
    cases act with
    | places b =>
      have space := Nat.mul_le_mul le b.placeSize
      unfold rootStorage freshEvents
      split <;> simp [Addressable]
      omega
    | start b =>
      apply memoStart_layout
      · have := Nat.mul_le_mul le b.entrySize
        omega
      · have := b.wordSize
        omega
    | write b =>
      apply memoWrite_layout
      · have := Nat.mul_le_mul le b.entrySize
        omega
      · have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 le) b.wordSize
        omega
  obtain ⟨kind,deny⟩ := fail.denied hist.passed room
  exact ⟨kind,state,s,events,next,n,writes,hist,le,act,deny⟩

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

/-- A stop inside a resumed evaluator is the first unmet request in the
whole history, even if an earlier allocation had exactly the same size. -/
theorem StackStop.from_prefix {prior : List Event} {bound : Nat} {reason : Stop}
    (failure : StackStop host (m.after prior) initial bound reason) (passed : Passed m prior) :
    ∃ state s events, ∃ b : Buffer,
      StackHistory host (m.after prior) initial state s events ∧
      s.top.val < bound ∧ b.At host state s.items s.top (m.after prior) events ∧
      Passed m (prior ++ events) ∧
      ∀ rest, ResourceFailureAt m (prior ++ events ++ b.events s.top ++ rest)
        (stopAt (s.top.val+1) b.stride reason) := by
  obtain ⟨state,s,events,b,hist,lt,atTop,stop⟩ := failure
  refine ⟨state,s,events,b,hist,lt,atTop,passed.after_iff.mp hist.passed,fun rest => ?_⟩
  simpa only [List.append_assoc] using passed.failure_after.mp (stop rest)

end Lemma.Ir.Execution
