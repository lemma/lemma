module
public import Proofs.Plan.BinderLayout
public import Proofs.Plan.TypeBody
public import Proofs.Plan.TurnCapacity
public import Proofs.Reasons.TypingStorage
public import Proofs.Reasons.BinderHost

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

abbrev PendingQueue := alloc.vec.Vec plan.typing_reasons.Pending
abbrev FailedPaths := alloc.vec.Vec (alloc.vec.Vec Usize × Bool)

/-- A fixed schedule works for any live state. With observed capacities the
writer can instead recover the current host state from its allocation history. -/
def ReadStorage {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop :=
  PlanRoom.InferenceHost host m live s ∨
    (PlanRoom.TurnBuffers host m live s ∧
      ∀ {prior a b}, live a prior → live b prior → a = b)

theorem ReadStorage.of_turn {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {s : InferenceLayout}
    (physical : PlanRoom.TurnHost host m live s)
    (unique : ∀ {prior a b}, live a prior → live b prior → a = b) :
    ReadStorage host m live s :=
  .inr ⟨physical.buffers,unique⟩

namespace DiscoveryWriter

theorem ScheduledRead.requests {nested : Bool} {α : Type} {run : ReadCall α} {x : α}
    (schedule : ScheduledRead run x)
    (observe : ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {s : InferenceLayout},
      PlanRoom.TurnHost host m live s → ObservedRead host m live s run x nested)
    {M : Type} (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop) :
    ∃ req : InferenceLayout → List Event → List Event,
      (∀ s : InferenceLayout, s.Fits → ∀ prior, Addressable 64 (req s prior)) ∧
      ∀ s prior, ReadStorage host m live s → ∀ state, live state prior → Passed m prior →
        (CopyTrace.checked m live).Returns (prior ++ req s prior)
          (run (plan.reports.ReportBuffer.Blanket host) state) x := by
  classical
  have atHistory : ∀ s : InferenceLayout, ∀ prior : List Event, ∃ events : List Event,
      (s.Fits → Addressable 64 events) ∧
      (ReadStorage host m live s → ∀ state, live state prior → Passed m prior →
        (CopyTrace.checked m live).Returns (prior ++ events)
          (run (plan.reports.ReportBuffer.Blanket host) state) x) := by
    intro s prior
    by_cases fixed : PlanRoom.InferenceHost host m live s
    · obtain ⟨events,room,call⟩ := schedule s
      exact ⟨events,room,fun _ _ => call fixed⟩
    by_cases active : ReadStorage host m live s ∧ ∃ state, live state prior ∧ Passed m prior
    · obtain ⟨supports,chosen,h,p⟩ := active
      obtain ⟨physical,unique⟩ := Or.resolve_left supports fixed
      obtain ⟨events,fit,call⟩ := observe (physical.turn unique) h p
      refine ⟨events,fit.wide,?_⟩
      intro _ state here passed
      rw [unique here h]
      exact call
    exact ⟨[],by simp [Addressable],fun supports state h p =>
      False.elim (active ⟨supports,state,h,p⟩)⟩
  choose req room execute using atHistory
  exact ⟨req,fun s fits prior => room s prior fits,execute⟩

end DiscoveryWriter

structure DiscoveryWriter (M : Type) where
  host : eval.storage.Storage M
  machine : Machine
  live : M → List Event → Prop
  prior : List Event
  word : Usize
  entry : Usize
  failure : Usize
  pending : Growth
  failures : Growth
  binders : BinderLayout
  inference : {s : InferenceLayout // s.Fits}

namespace DiscoveryWriter

open DiscoveryWrite plan.typing_reasons plan.reports

variable {M : Type} (w : DiscoveryWriter M)

def storage : DiscoveryStorage :=
  ⟨w.pending,w.failures,w.word.val,w.entry.val,w.failure.val,w.binders,w.inference,w.prior⟩

def history (writes : List DiscoveryWrite) : List Event :=
  w.prior ++ events w.storage 0 0 writes

/-- Only the vector being extended needs a capacity observation. A child
path has already been allocated when the pending slot is requested. -/
def ObservedFor (Entry Failure : Type) (writes : List DiscoveryWrite) : Prop :=
  ∀ (before : List DiscoveryWrite) (step : DiscoveryWrite),
    (before ++ [step]).IsPrefix writes →
    match step with
    | .enqueue depth ops req =>
      ((0 < depth → BinderHost w.host w.machine w.live w.binders) ∧
       (0 < ops → ∃ stride : Usize, stride.val = 2 * w.word.val ∧
        FreshHost (Usize × Usize) w.host w.machine w.live stride)) ∧
      ∀ queue : alloc.vec.Vec Entry, queue.val.length = pendingCount before →
        ∀ state, let seen := w.history before ++ req.events w.binders ++ freshEvents ops (2 * w.word.val) ++
                   freshEvents depth w.word.val
                 w.live state seen → Passed w.machine seen →
                 w.pending.At w.host w.machine w.live w.entry state seen queue
    | .infer _ => ReadStorage w.host w.machine w.live w.inference.val
    | .found =>
      ∀ found : alloc.vec.Vec Failure, found.val.length = failureCount before →
        ∀ state, w.live state (w.history before) → Passed w.machine (w.history before) →
          w.failures.At w.host w.machine w.live w.failure state (w.history before) found

abbrev Observed := w.ObservedFor Pending (alloc.vec.Vec Usize × Bool)

variable {w : DiscoveryWriter M} {xs ys : List DiscoveryWrite}

def ReachedFor (w : DiscoveryWriter M) (Entry Failure : Type) (xs : List DiscoveryWrite)
    (start resume : M → Result (core.result.Result (alloc.vec.Vec Failure) eval.storage.Stop × M)) : Prop :=
  w.ObservedFor Entry Failure xs → ∀ state, w.live state w.prior → Passed w.machine w.prior →
    ∃ next, (start state = resume next ∧ w.live next (w.history xs) ∧ Passed w.machine (w.history xs)) ∨
      ∃ reason, start state = ok (.Err reason,next) ∧ WriteStop w.machine (w.history xs) reason

theorem ObservedFor.prefix {E F : Type} (h : w.ObservedFor E F ys) (pre : xs.IsPrefix ys) :
    w.ObservedFor E F xs :=
  fun before step p => h before step (p.trans pre)

theorem history_prefix (w : DiscoveryWriter M) (pre : xs.IsPrefix ys) :
    (w.history xs).IsPrefix (w.history ys) := by
  obtain ⟨tail,rfl⟩ := pre
  unfold history
  rw [events_append,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem history_operands (w : DiscoveryWriter M) (depth ops : Nat) (req : BinderRequest) :
    w.history (xs ++ [.enqueue depth ops req]) = w.history xs ++ req.events w.binders ++ freshEvents ops (2 * w.word.val) ++
      freshEvents depth w.word.val ++ w.pending.push w.entry.val (pendingCount xs) := by
  simp [history,events_append,events,DiscoveryStorage.after,storage]

theorem history_child (w : DiscoveryWriter M) (depth : Nat) :
    w.history (xs ++ [.enqueue depth]) = w.history xs ++ freshEvents depth w.word.val ++
      w.pending.push w.entry.val (pendingCount xs) := by
  simp [history,events_append,events,DiscoveryStorage.after,storage,freshEvents]

theorem history_found (w : DiscoveryWriter M) :
    w.history (xs ++ [.found]) = w.history xs ++
      w.failures.push w.failure.val (failureCount xs) := by
  simp [history,events_append,events,DiscoveryStorage.after,storage]

theorem child (physical : FreshHost Usize w.host w.machine w.live w.word)
    (queue : PendingQueue) (parent index expr : Usize) (scope : plan.typing.Scope)
    (head : Option ir.syntax.Ty) (alive : Bool) (source : Pending) (hit : queue.val[parent.val]? = some source)
    {types : List Ir.Ty} (rep : List.Forall₂ TyRep source.scope.binders.val types)
    (definition : scope.definition = source.scope.definition)
    (binders : scope.binders.val = head.toList ++ source.scope.binders.val)
    (short : source.path.val.length < Usize.max) (space : queue.val.length < Usize.max)
    (count : queue.val.length = pendingCount xs)
    (obs : w.Observed (xs ++ [.enqueue (source.path.val.length + 1) 0 ⟨types,scope.binders.val.length⟩]))
    (state : M) (here : w.live state (w.history xs)) (passed : Passed w.machine (w.history xs))
    (width : w.machine.bits = Usize.numBits) :
    let seen := w.history (xs ++ [.enqueue (source.path.val.length + 1) 0 ⟨types,scope.binders.val.length⟩])
    let run := push_child (ReportBuffer.Blanket w.host) state queue parent index expr head alive
    ∃ next, (∃ path v, source.path.push index = ok path ∧
        queue.push {expr,scope,path,alive} = ok v ∧ run = ok (.Ok (),next,v) ∧
        w.live next seen ∧ Passed w.machine seen) ∨
      (∃ reason, run = ok (.Err reason,next,queue) ∧ WriteStop w.machine seen reason) := by
  rw [history_operands,← count]
  simp only [show freshEvents 0 (2 * w.word.val) = [] by rfl,List.append_nil]
  have observed := obs xs (.enqueue _ _ _) (List.prefix_refl _)
  have scopeCall := (observed.1.1 (by omega)).child width here passed source.scope head
    scope.binders binders
  have nscope : scope.binders.val.length = head.toList.length + types.length := by
    rw [binders,List.length_append,rep.length_eq]
  have same : plan.typing.Scope.mk source.scope.definition scope.binders = scope := by
    rw [← definition]
  rw [same,w.binders.sizes.scope_eq rep,← nscope] at scopeCall
  obtain ⟨ready,⟨call,⟨liveScope,passedScope⟩⟩ | ⟨reason,refused,stop⟩⟩ := scopeCall
  · exact checked_pending_child physical queue parent index expr head scope alive source hit short space
      call liveScope passedScope width (by
        simpa [freshEvents] using observed.2 queue count)
  · refine ⟨ready,.inr ⟨reason,?_,(stop.append _).append _⟩⟩
    simp [plan.typing_reasons.push_child,alloc.vec.Vec.index_slice_index,vec_idx parent hit,refused,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem record {E F : Type} (found : alloc.vec.Vec F) (value : F)
    (space : found.val.length < Usize.max)
    (count : found.val.length = failureCount xs)
    (obs : w.ObservedFor E F (xs ++ [.found])) (state : M)
    (here : w.live state (w.history xs)) (passed : Passed w.machine (w.history xs))
    (width : w.machine.bits = Usize.numBits) :
    let seen := w.history (xs ++ [.found])
    let run := slotWrite w.host state found value
    ∃ next, (∃ v, found.push value = ok v ∧ run = ok (.Ok (),next,v) ∧
        w.live next seen ∧ Passed w.machine seen) ∨
      (∃ reason, run = ok (.Err reason,next,found) ∧ WriteStop w.machine seen reason) := by
  rw [history_found,← count]
  exact checked_slot (obs xs .found (List.prefix_refl _) found count state here passed)
    value here passed width space

/-- The root and each transferred child already own their buffers. -/
theorem transfer {E F : Type} (queue : alloc.vec.Vec E) (item : E)
    (space : queue.val.length < Usize.max) (count : queue.val.length = pendingCount xs)
    (obs : w.ObservedFor E F (xs ++ [.enqueue 0])) (state : M)
    (here : w.live state (w.history xs)) (passed : Passed w.machine (w.history xs))
    (width : w.machine.bits = Usize.numBits) :
    let seen := w.history (xs ++ [.enqueue 0])
    let run := slotWrite w.host state queue item
    ∃ next, (∃ v, queue.push item = ok v ∧ run = ok (.Ok (),next,v) ∧
        w.live next seen ∧ Passed w.machine seen) ∨
      (∃ reason, run = ok (.Err reason,next,queue) ∧ WriteStop w.machine seen reason) := by
  have observed := (obs xs (.enqueue 0) (List.prefix_refl _)).2 queue count state
  rw [history_child,← count]
  simp only [BinderRequest.empty,freshEvents,ite_true,List.append_nil] at observed ⊢
  exact checked_slot (observed here passed) item here passed width space

theorem root (item : Pending) (obs : w.Observed [.enqueue 0]) (state : M)
    (here : w.live state w.prior) (passed : Passed w.machine w.prior)
    (width : w.machine.bits = Usize.numBits) :
    let seen := w.history [.enqueue 0]
    let queue := alloc.vec.Vec.new Pending
    let run := ReportBuffer.Blanket.pending w.host state queue item
    ∃ next, (∃ v, queue.push item = ok v ∧ run = ok (.Ok (),next,v) ∧
        w.live next seen ∧ Passed w.machine seen) ∨
      (∃ reason, run = ok (.Err reason,next,queue) ∧ WriteStop w.machine seen reason) := by
  exact transfer (xs := []) (alloc.vec.Vec.new Pending) item
    (by simp [alloc.vec.Vec.new]; scalar_tac) rfl obs state
    (by simpa [history,events] using here) (by simpa [history,events] using passed) width

end DiscoveryWriter
end Lemma.Link.SC
