module
public import Proofs.Plan.RankingBasics
public import Proofs.Heap.Slots
public import Proofs.Reasons.TypingHistory
public import Proofs.Plan.InferenceBinder
public import Proofs.Reasons.ScopeAdd
public import Proofs.Heap.Bind
public import Proofs.Steps.Replay

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open HeapSpec DiscoveryWrite plan.typing_reasons plan.reports

variable {M α β : Type} {w : DiscoveryWriter M}

abbrev Output (α M : Type) := core.result.Result α eval.storage.Stop × M × PendingQueue

def writes (types : List Ir.Ty) (items : List Pending) : List DiscoveryWrite :=
  items.map fun item => .enqueue item.path.val.length 0 ⟨types,item.scope.binders.val.length⟩

variable {types : List Ir.Ty}

theorem count_writes (xs : List DiscoveryWrite) (items : List Pending) :
    pendingCount (xs ++ writes types items) = pendingCount xs + items.length := by
  rw [pending_append]
  have h := pending_enqueue (fun item : Pending => item.path.val.length) (fun _ => 0) (fun item => ⟨types,item.scope.binders.val.length⟩) items []
  simp only [List.append_nil,pendingCount,Nat.add_zero] at h
  rw [writes,h]

/-- Erasing the temporary inference requests gives exactly the writes of the
semantic traversal. Each erased request has its own layout proof. -/
structure Interleaves (trace expected : List DiscoveryWrite) : Prop where
  erase : slots trace = expected
  room : ∀ req, infer req ∈ trace → ∀ s : InferenceLayout, s.Fits → ∀ prior, Addressable 64 (req s prior)

namespace Interleaves

variable {xs ys a b : List DiscoveryWrite}

theorem append (left : Interleaves xs a) (right : Interleaves ys b) :
    Interleaves (xs ++ ys) (a ++ b) := by
  refine ⟨by rw [slots_append,left.erase,right.erase],?_⟩
  intro req h
  exact (List.mem_append.mp h).elim (left.room req) (right.room req)

theorem pending (h : Interleaves xs a) : pendingCount xs = pendingCount a :=
  (counts_slots xs).1.symm.trans (congrArg pendingCount h.erase)

theorem failed (h : Interleaves xs a) : failureCount xs = failureCount a :=
  (counts_slots xs).2.symm.trans (congrArg failureCount h.erase)

theorem empty : Interleaves [] [] := ⟨rfl,by simp⟩

theorem queued {n k : Nat} {s : BinderRequest} : Interleaves [enqueue n k s] [enqueue n k s] :=
  ⟨rfl,by simp⟩

theorem foundSlot : Interleaves [found] [found] := ⟨rfl,by simp⟩

private theorem split_room {xs ys : List Event} (fit : Addressable 64 (xs ++ ys)) :
    Addressable 64 xs ∧ Addressable 64 ys :=
  ⟨⟨fun n h => fit.1 n (List.mem_append_left _ h),fun n h => fit.2 n (List.mem_append_left _ h)⟩,
   ⟨fun n h => fit.1 n (List.mem_append_right _ h),fun n h => fit.2 n (List.mem_append_right _ h)⟩⟩

private theorem slots_prior (s : DiscoveryStorage) (p f : Nat) (xs : List DiscoveryWrite)
    (prior : List Event) :
    events {s with prior} p f (slots xs) = events s p f (slots xs) := by
  induction xs generalizing s p f prior with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | infer => exact ih s p f prior
    | enqueue n k binder =>
      simp only [slots,events]
      congr 1
      exact ih (s.after _) _ _ (prior ++ _)
    | found =>
      simp only [slots,events]
      congr 1
      exact ih (s.after _) _ _ (prior ++ _)

theorem layout (h : Interleaves xs a) {s : DiscoveryStorage} {p f : Nat}
    (bounds : Addressable 64 (events s p f a)) : Addressable 64 (events s p f xs) := by
  obtain ⟨rfl,safe⟩ := h
  induction xs generalizing s p f with
  | nil => exact bounds
  | cons x xs ih =>
    have step {s : DiscoveryStorage} {p f : Nat} := ih (s := s) (p := p) (f := f) (fun req mem => safe req (List.mem_cons_of_mem _ mem))
    cases x with
    | infer req =>
      rw [events]
      refine (safe req List.mem_cons_self _ s.inference.property s.prior).append (step ?_)
      exact (slots_prior s p f xs _).symm ▸ bounds
    | enqueue n k binder =>
      simp only [slots,events] at bounds
      rw [events]
      exact (split_room bounds).1.append (step (split_room bounds).2)
    | found =>
      simp only [slots,events] at bounds
      rw [events]
      exact (split_room bounds).1.append (step (split_room bounds).2)

end Interleaves

theorem Checks.scratch {run : ReadCall α} {x : α} (call : Checks run x)
    (writer : DiscoveryWriter M) (Entry Failure : Type) :
    ∃ trace, Interleaves trace [] ∧
    ∀ xs, writer.ObservedFor Entry Failure (xs ++ trace) →
      ∀ state, writer.live state (writer.history xs) → Passed writer.machine (writer.history xs) →
      (CopyTrace.checked writer.machine writer.live).Returns (writer.history (xs ++ trace))
        (run (ReportBuffer.Blanket writer.host) state) x := by
  obtain ⟨req,room,execute⟩ := call.scheduled.requests
    (fun p => call.observed p.toObservedHost (fun _ => p)) writer.host writer.machine writer.live
  refine ⟨[.infer req],⟨rfl,?_⟩,?_⟩
  · intro f h
    obtain rfl : f = req := by simpa using h
    exact room
  intro xs obs state here passed
  have physical : ReadStorage writer.host writer.machine writer.live writer.inference.val :=
    obs xs (.infer req) ⟨[],by simp⟩
  rw [show writer.history (xs ++ [.infer req]) = writer.history xs ++ req writer.inference.val (writer.history xs) by
    simp [history,events_append,events,DiscoveryStorage.after,storage]]
  exact execute _ _ physical state here passed

/-- A successful direct call determines which paths are newly owned. A stop
retains the allocation prefix even when its local queue will be dropped. -/
def Pushes (w : DiscoveryWriter M) (types : List Ir.Ty) (queue : PendingQueue)
    (direct : Result (Output α Unit)) (run : M → Result (Output α M)) : Prop :=
  ∀ r final, direct = ok (r,(),final) →
    ∃ value items, r = .Ok value ∧ final.val = queue.val ++ items ∧
    ∃ trace, Interleaves trace (writes types items) ∧
    ∀ xs, queue.val.length = pendingCount xs →
      w.Observed (xs ++ trace) →
      ∀ state, w.live state (w.history xs) → Passed w.machine (w.history xs) →
      let events := w.history (xs ++ trace)
      ∃ next, (run state = ok (.Ok value,next,final) ∧ w.live next events ∧ Passed w.machine events) ∨
        ∃ reason buffer, run state = ok (.Err reason,next,buffer) ∧ WriteStop w.machine events reason

variable {q : PendingQueue}
theorem Pushes.inference {rp : ir.program.Program} {members : eval.table.KeyTable}
    {env : plan.typing.Scope} {head : Option ir.syntax.Ty} {expr : Usize}
    {left : core.result.Result (Option ir.syntax.Ty) eval.storage.Stop × Unit → Result (Output α Unit)}
    {right : core.result.Result (Option ir.syntax.Ty) eval.storage.Stop × M → Result (Output α M)}
    (walk : ∀ o, plan.typing.least_in (some members) rp env head expr = ok o →
      PlanRoom.InputWrites (some members) rp env head expr o)
    (stop : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s,q))
    (tail : ∀ o, plan.typing.least_in (some members) rp env head expr = ok o →
       w.Pushes types q (left (.Ok o,())) (fun s => right (.Ok o,s))) :
    w.Pushes types q (Std.bind (directReports.infer () members rp env head expr) left)
      (fun state => Std.bind ((ReportBuffer.Blanket w.host).infer state members rp env head expr) right) := by
  intro r final direct
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,
    Std.bind_assoc,bind_ok] at direct
  obtain ⟨o,typed,more⟩ := (bind_eq_ok ..).mp direct
  obtain ⟨value,items,eq,append,rest,layout,go⟩ := tail o typed _ final more
  have writes := walk o typed
  obtain ⟨req,room,run⟩ := ScheduledRead.requests
    (run := fun inst s => inst.infer s members rp env head expr) (x := o)
    writes.scheduled (fun p => fun h okStart => writes.observed p h okStart) w.host w.machine w.live
  have scratch : Interleaves [.infer req] [] := by
    refine ⟨rfl,?_⟩
    intro f h
    obtain rfl : f = req := by simpa using h
    exact room
  refine ⟨value,items,eq,append,[.infer req] ++ rest,scratch.append layout,?_⟩
  intro xs count obs state here passed
  rw [← List.append_assoc] at obs ⊢
  have physical : ReadStorage w.host w.machine w.live w.inference.val :=
    obs xs (.infer req) ⟨rest,rfl⟩
  have trace : w.history (xs ++ [.infer req]) = w.history xs ++ req w.inference.val (w.history xs) := by
    simp [history,events_append,events,DiscoveryStorage.after,storage]
  obtain ⟨next,⟨call,alive,success⟩ | ⟨reason,call,failed⟩⟩ := run _ _ physical state here passed
  · change ReportBuffer.Blanket.infer w.host state members rp env head expr = _ at call
    rw [← trace] at alive success
    simp only [call,bind_ok]
    exact go _ (by simp [pending_append,pendingCount,count]) obs next alive success
  · change ReportBuffer.Blanket.infer w.host state members rp env head expr = _ at call
    obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ [.infer req])
      (ys := (xs ++ [.infer req]) ++ rest) ⟨_,rfl⟩
    rw [← trace] at failed
    exact ⟨next,.inr ⟨reason,q,by simp only [call,bind_ok,stop],history ▸ failed.append suffix⟩⟩


theorem Pushes.read {x : Result β} {left : β → Result (Output α Unit)}
    {right : M → β → Result (Output α M)}
    (tail : ∀ a, x = ok a → w.Pushes types q (left a) (fun s => right s a)) :
    w.Pushes types q (Std.bind x left) (fun s => Std.bind x (right s)) := by
  intro r final direct
  obtain ⟨a,step,more⟩ := (bind_eq_ok ..).mp direct
  simp only [step,bind_ok]
  exact tail a step r final more

theorem stay (w : DiscoveryWriter M) (q : PendingQueue) (value : α) :
    w.Pushes types q (ok (.Ok value,(),q)) (fun s => ok (.Ok value,s,q)) := by
  intro r final direct
  cases ok_injective direct
  refine ⟨value,[],rfl,by simp,[],Interleaves.empty,?_⟩
  intro xs count obs state here passed
  simp only [List.append_nil]
  exact ⟨state,.inl ⟨rfl,here,passed⟩⟩

theorem Pushes.bind {op : Result (Output β Unit)} {run : M → Result (Output β M)}
    {left : Output β Unit → Result (Output α Unit)} {right : Output β M → Result (Output α M)}
    (first : w.Pushes types q op run)
    (stop : ∀ reason s buffer, right (.Err reason,s,buffer) = ok (.Err reason,s,buffer))
    (tail : ∀ v mid, op = ok (.Ok v,(),mid) →
       w.Pushes types mid (left (.Ok v,(),mid)) (fun s => right (.Ok v,s,mid))) :
    w.Pushes types q (Std.bind op left) (fun s => Std.bind (run s) right) := by
  intro r final direct
  obtain ⟨⟨a,⟨⟩,mid⟩,step,more⟩ := (bind_eq_ok ..).mp direct
  obtain ⟨value,items,rfl,eq,trace,one,go⟩ := first a mid step
  obtain ⟨last,rest,rfl,eq',moreTrace,two,after⟩ := tail value mid step _ final more
  refine ⟨last,items ++ rest,rfl,by rw [eq',eq,List.append_assoc],trace ++ moreTrace,?_,?_⟩
  · simpa only [writes,List.map_append] using one.append two
  intro xs count obs state here passed
  rw [← List.append_assoc] at obs ⊢
  obtain ⟨next,⟨made,alive,pass⟩ | ⟨reason,buffer,denied,failed⟩⟩ :=
    go xs count (obs.prefix ⟨_,rfl⟩) state here passed
  · simp only [made,bind_ok]
    exact after _ (by
      rw [eq,List.length_append,count,pending_append,one.pending,← pending_append,count_writes]) obs next alive pass
  · obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ trace)
      (ys := (xs ++ trace) ++ moreTrace) ⟨_,rfl⟩
    exact ⟨next,.inr ⟨reason,buffer,by simp only [denied,bind_ok,stop],
      history ▸ failed.append suffix⟩⟩

theorem pushes_child (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (q : PendingQueue)
    (parent index expr : Usize) (head : Option ir.syntax.Ty) (alive : Bool)
    {source : Pending} (hit : q.val[parent.val]? = some source)
    (rep : List.Forall₂ TyRep source.scope.binders.val types)
    (room : source.scope.binders.val.length < Usize.max) :
    w.Pushes types q (push_child directReports () q parent index expr head alive)
      (fun state => push_child (ReportBuffer.Blanket w.host) state q parent index expr head alive) := by
  intro result final direct
  have cap : (head.toList ++ source.scope.binders.val).length ≤ Usize.max := by
    cases head <;> simp; omega
  let bs := alloc.vec.Vec.from (head.toList ++ source.scope.binders.val) cap
  have binders : bs.val = head.toList ++ source.scope.binders.val := by simp [bs]
  let scope : plan.typing.Scope := ⟨source.scope.definition,bs⟩
  have made : plan.scope.direct_scope source.scope head = ok scope :=
    direct_scope_eq source.scope head bs binders
  simp only [push_child,alloc.vec.Vec.index_slice_index,vec_idx parent hit,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_scope,made,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at direct
  obtain ⟨v,copy,contents⟩ := Lemma.Proofs.spec_imp_exists (to_vec_usize_spec source.path.deref)
  have same : v = source.path := by
    apply alloc.vec.Vec.ext
    rw [contents,Lemma.Proofs.deref_val]
  subst v
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.child_path,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.pending,copy,Std.bind_assoc,
    uncurry,bind_ok] at direct
  obtain ⟨path,extended,more⟩ := (bind_eq_ok ..).mp direct
  obtain ⟨out,push,eq⟩ := (bind_eq_ok ..).mp more
  cases ok_injective eq
  have items := Replay.vec_push_ok_val push
  have copied := Replay.vec_push_ok_val extended
  have size := final.property
  have depth := path.property
  rw [items,List.length_append,List.length_singleton] at size
  rw [copied,List.length_append,List.length_singleton] at depth
  refine ⟨(),_,rfl,items,writes types [⟨expr,scope,path,alive⟩],Interleaves.queued,?_⟩
  intro xs count obs state here passed
  simp only [writes,List.map_cons,List.map_nil,copied,List.length_append,List.length_singleton] at obs ⊢
  obtain ⟨next,⟨p,v,ext,put,success,live,pass⟩ | ⟨reason,denied,stop⟩⟩ :=
    child physical q parent index expr scope head alive source hit rep rfl binders (by omega) (by omega)
      count obs state here passed width
  · rw [extended,ok.injEq] at ext
    subst p
    rw [push,ok.injEq] at put
    subst v
    exact ⟨next,.inl ⟨success,live,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,q,denied,stop⟩⟩

end Lemma.Link.SC.DiscoveryWriter
