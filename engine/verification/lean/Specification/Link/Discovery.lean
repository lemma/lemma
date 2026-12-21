module
public import Specification.Link.InferenceStorage

@[expose] public section

open Lemma.Ir.Execution

namespace Lemma.Link

/-- A queued child acquires its scope first. Ranking also copies the enclosing rank and layer pairs.
Each child then acquires its path and enters the pending queue.
Finding a failure transfers that path to a separate vector. The allocator
sees those writes in walk order even when the final reports merge. -/
inductive DiscoveryWrite where
  | enqueue (depth : Nat) (operators : Nat := 0) (scope : BinderRequest := ⟨[],0⟩)
  | found
  /-- An operand can be well typed and use scratch space without joining the queue. -/
  | infer (requests : InferenceLayout → List Event → List Event)

structure DiscoveryStorage where
  pending : Growth
  failures : Growth
  word : Nat
  entry : Nat
  failure : Nat
  binders : BinderLayout
  inference : {s : InferenceLayout // s.Fits}
  prior : List Event

@[simp] theorem BinderRequest.empty (s : BinderLayout) :
    BinderRequest.events ⟨[],0⟩ s = [] := by
  simp [BinderRequest.events,BinderStorage.inherited,freshEvents]

/-- A scratch call observes the requests of every preceding queue operation. -/
def DiscoveryStorage.after (s : DiscoveryStorage) (xs : List Event) : DiscoveryStorage :=
  { s with prior := s.prior ++ xs }

namespace DiscoveryWrite

def pendingCount : List DiscoveryWrite → Nat
  | [] => 0
  | .enqueue _ _ _ :: rest => pendingCount rest + 1
  | .found :: rest | .infer _ :: rest => pendingCount rest

def failureCount : List DiscoveryWrite → Nat
  | [] => 0
  | .found :: rest => failureCount rest + 1
  | .enqueue _ _ _ :: rest | .infer _ :: rest => failureCount rest

/-- Queue and failure slots in order, ignoring the scratch requests between them. -/
def slots : List DiscoveryWrite → List DiscoveryWrite
  | [] => []
  | .infer _ :: rest => slots rest
  | step :: rest => step :: slots rest

def events (s : DiscoveryStorage) : Nat → Nat → List DiscoveryWrite → List Event
  | _, _, [] => []
  | p, f, .enqueue depth operators scope :: rest =>
    let xs := scope.events s.binders ++ freshEvents operators (2 * s.word) ++ freshEvents depth s.word ++
      s.pending.push s.entry p
    xs ++ events (s.after xs) (p + 1) f rest
  | p, f, .infer req :: rest =>
    let xs := req s.inference.val s.prior
    xs ++ events (s.after xs) p f rest
  | p, f, .found :: rest =>
    let xs := s.failures.push s.failure f
    xs ++ events (s.after xs) p (f + 1) rest

end DiscoveryWrite
end Lemma.Link
