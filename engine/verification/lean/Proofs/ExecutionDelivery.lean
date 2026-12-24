module
public import Proofs.ExecutionInputStart

/-! Composition of the extracted calls in Input.finish_on and Input.finish_with.
The runtime's value resolver takes the completed path table and does no growth. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev RawBindings := Slice (Usize × Usize)
abbrev ResolveValues := Slice Usize → Except Usize (alloc.vec.Vec request.ReqVal)

inductive InputResult where
  | path (bad : Usize)
  | value (bad : Usize)
  | binding (bad : request.BindingError)
  | accepted (h : heap.Heap) (req : request.Request)

/-- The runtime passes a slice of the right length, including for the inline
case. The old contents of that slice play no role in the result. -/
def inputCalls {M : Type} (host : storage.Storage M) (parts : PathParts)
    (prefixes : Slice (Option Usize)) (slots : Slice Usize)
    (rows : RawBindings) (resolve : ResolveValues) (initial : M) :
    Result (core.result.Result InputResult storage.Stop × M) := do
  let (buffer,s) ← pathBuffer host parts.len initial
  match buffer with
  | .Err reason => ok (.Err reason,s)
  | .Ok _ =>
    let (fresh,t) ← heap.Heap.try_new host s
    match fresh with
    | .Err reason => ok (.Err reason,t)
    | .Ok base =>
      let (status,h,ids,u) ← request.try_paths host base parts prefixes slots t
      match status with
      | .Err reason => ok (.Err reason,u)
      | .Ok (some bad) => ok (.Ok (.path bad),u)
      | .Ok none =>
        let rq ← request.Request.new
        let (space,v,entries) ← storage.reserve host u rq.entries rows.len
        match space with
        | .Err reason => ok (.Err reason,v)
        | .Ok _ =>
          match resolve ids with
          | .error bad => ok (.Ok (.value bad),v)
          | .ok values =>
            let (last,out,w) ← request.Request.try_bindings host
              {rq with entries,values} ids rows v
            match last with
            | .Err reason => ok (.Err reason,w)
            | .Ok (some bad) => ok (.Ok (.binding bad),w)
            | .Ok none => ok (.Ok (.accepted h out),w)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {cell word entry : Usize} {parts : PathParts}
    {prefixes : Slice (Option Usize)} {rows : RawBindings} {resolve : ResolveValues}

def inputCells (parts : PathParts) := 1 + pathSegments (inputKeys parts)

def DeliveryStop (m : Machine) (prior : List Event) (parts : PathParts) (rows : RawBindings)
    (reason : storage.Stop) : Prop :=
  (∃ start writes, prior <+: start ∧ Passed m start ∧ GrowthStop m (start ++ writes) reason ∧
    (parts.val.length * 8 < 2 ^ (m.bits - 1) → rows.val.length * 16 < 2 ^ (m.bits - 1) →
      Addressable m.bits writes)) ∨
  CellStop m prior (inputCells parts) reason ∨
  BindingStop m prior rows.val.length (inputCells parts) reason

structure PathDelivery (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (cell word entry : Usize)
    (parts : PathParts) (prefixes : Slice (Option Usize)) (rows : RawBindings)
    (state : M) (prior : List Event) (h : heap.Heap) (ids : Slice Usize)
    (next : M) (events : List Event) : Prop where
  built : ∃ s base t u previous,
    pathBuffer host parts.len state = ok (.Ok (),s) ∧
    heap.Heap.try_new host s = ok (.Ok base,t) ∧ heap.Heap.new = ok base ∧
    InputTrail host m live cell word t
      (prior ++ inputPathStorage parts.val.length word.val ++ heapStart cell.val word.val)
      base u previous h ∧
    events = previous ++ freshEvents rows.val.length entry.val ∧
    Backed host u next (alloc.vec.Vec.new (Usize × Usize)) rows.val.length 0#usize
  heap : InputHeap m.bits h
  limit : h.cells.val.length ≤ inputCells parts
  paths : ∃ keys, ResolvedPaths (inputParents prefixes) (inputKeys parts) keys ∧
    PathIds h ids.val keys
  paid : live next events ∧ Passed m events

def emptyInput (values : alloc.vec.Vec request.ReqVal) : request.Request :=
  ⟨values,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def Delivered (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (cell word entry : Usize)
    (parts : PathParts) (prefixes : Slice (Option Usize)) (rows : RawBindings)
    (resolve : ResolveValues) (state : M) (prior : List Event)
    (h : heap.Heap) (out : request.Request) (next : M) (events : List Event) : Prop :=
  ∃ ids values s before, PathDelivery host m live cell word entry parts prefixes rows
    state prior h ids s before ∧ resolve ids = .ok values ∧
    BindingTrail host m live entry word s before (emptyInput values) next events out ∧
    BoundKeys ids.val values rows.val out ∧ live next events ∧ Passed m events

theorem PathDelivery.prefix {ids h next events}
    (receipt : PathDelivery host m live cell word entry parts prefixes rows
      state prior h ids next events) : prior <+: events := by
  obtain ⟨s,base,t,u,previous,_,_,_,trail,rfl,_⟩ := receipt.built
  exact (((List.prefix_append _ _).trans (List.prefix_append _ _)).trans trail.prefix).trans
    (List.prefix_append _ _)

theorem DeliveryStop.denied {reason : storage.Stop}
    (failure : DeliveryStop m prior parts rows reason)
    (ids : parts.val.length * 8 < 2 ^ (m.bits - 1))
    (cells : inputCells parts * 96 < 2 ^ (m.bits - 1))
    (bindings : rows.val.length * 16 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ before bytes, prior <+: before ∧ m.grants before bytes = false := by
  rcases failure with ⟨start,writes,sub,paid,fail,space⟩ | path | bind
  · obtain ⟨eq,a,n,-,-,deny⟩ := fail.denied paid (space ids bindings)
    exact ⟨eq,_,n,sub.trans (List.prefix_append _ _),deny⟩
  · exact path.denied cells
  · exact bind.denied bindings (by omega)

/-- The request that the stop names is the first event that the machine does not meet: the
machine met every event of the history before it, and a layout holds its size. -/
theorem DeliveryStop.first {reason : storage.Stop}
    (failure : DeliveryStop m prior parts rows reason)
    (ids : parts.val.length * 8 < 2 ^ (m.bits - 1))
    (cells : inputCells parts * 96 < 2 ^ (m.bits - 1))
    (bindings : rows.val.length * 16 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ before bytes, prior <+: before ∧ Passed m before ∧
      bytes < 2 ^ (m.bits - 1) ∧ m.grants before bytes = false := by
  rcases failure with ⟨start,writes,sub,paid,fail,space⟩ | path | bind
  · obtain ⟨eq,a,n,-,-,met,size,deny⟩ := fail.first paid (space ids bindings)
    exact ⟨eq,_,n,sub.trans (List.prefix_append _ _),met,size,deny⟩
  · exact path.first cells
  · exact bind.first bindings (by omega)

end Lemma.Ir.Execution
