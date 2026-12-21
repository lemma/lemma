module
public import Proofs.Plan.TypeBody
public import Proofs.Reasons.ReportSlots
public import Proofs.Reasons.PositionHistory
public import Proofs.Reasons.TypingHistory
public import Proofs.Reasons.DiagnosticTrace
public import Proofs.Reasons.ScopeStorage
public import Proofs.Reasons.ScopeAdd
import Proofs.Steps.Replay
import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

abbrev ReportsVec := alloc.vec.Vec plan.reports.Report
abbrev Emission (M : Type) := Result (core.result.Result ReportsVec eval.storage.Stop × M)

structure Writer (M : Type) where
  host : eval.storage.Storage M
  machine : Machine
  live : M → List Event → Prop
  prior : List Event
  word : Usize
  stride : Usize
  growth : Growth
  position : Usize
  queues : List Event → Growth
  entry : DiscoveryKind → Usize
  failure : DiscoveryKind → Usize
  pending : DiscoveryKind → List Event → Growth
  failures : DiscoveryKind → List Event → Growth
  merged : List Event → Growth
  binding : List Event → Growth
  binders : BinderLayout
  inference : List Event → {s : InferenceLayout // s.Fits}
  invalid : Prop
  allow : List plan.scope_reasons.AnnPos → Prop

namespace Writer

variable {M : Type} (w : Writer M)

open DiagnosticAction

def queue (base : List Event) (g : Growth) : PositionWriter M :=
  ⟨w.host,w.machine,w.live,base,w.word,w.position,g⟩

def discoveryWriter (kind : DiscoveryKind) (base : List Event) : DiscoveryWriter M :=
  ⟨w.host,w.machine,w.live,base,w.word,w.entry kind,w.failure kind,w.pending kind base,w.failures kind base,w.binders,w.inference base⟩

def history (base : List Event) (n : Nat) (trace : List DiagnosticAction) : List Event :=
  base ++ events w.growth w.word.val w.stride.val w.position.val n trace

def slotType : DiagnosticSlot → Type
  | .merge => plan.ranking_reasons.Found
  | .binder => ir.syntax.Ty

def slotSize : DiagnosticSlot → Usize
  | .merge => w.failure .ranking
  | .binder => Usize.ofNatCore w.binders.sizes.binder (by have := w.binders.binder; scalar_tac)

def slotGrowth : DiagnosticSlot → List Event → Growth
  | .merge => w.merged
  | .binder => w.binding

def slotLimit : DiagnosticSlot → Nat
  | .merge => 2 * nodeLimit
  | .binder => nodeLimit

/-- At each step the observed capacity is taken from the actual prefix, including
earlier traversals whose positions did not produce any new report. -/
def ObservedAt : List Event → List plan.reports.Report → List DiagnosticAction → Prop
  | _, _, [] => True
  | base, occupied, .emit r :: tail =>
    (∀ out : ReportsVec, out.val.map occupiedReport = occupied →
      ∀ next, let seen := base ++ freshEvents (reasonPath r.reason).length w.word.val
              w.live next seen → w.growth.At w.host w.machine w.live w.stride next seen out) ∧
    ObservedAt (w.history base occupied.length [.emit r]) (occupied ++ [occupiedReport r]) tail
  | base, occupied, .inference req :: tail =>
    ReadStorage w.host w.machine w.live (w.inference base).val ∧
    ObservedAt (w.history base occupied.length [.inference req]) occupied tail
  | base, occupied, .slot kind g stride count :: tail =>
    (∀ v : alloc.vec.Vec (slotType kind), v.val.length = count →
      ∀ state, w.live state base → Passed w.machine base →
        g.At w.host w.machine w.live (w.slotSize kind) state base v) ∧
    ObservedAt (w.history base occupied.length [.slot kind g stride count]) occupied tail
  | base, occupied, .discovery kind s writes :: tail =>
    (w.discoveryWriter kind base).ObservedFor kind.Entry kind.Failure writes ∧
    ObservedAt (w.history base occupied.length [.discovery kind s writes]) occupied tail
  | base, occupied, .positions g ps :: tail =>
    (∀ q : Positions, q.val = ps → (w.queue base g).Observed q) ∧
    ObservedAt (w.history base occupied.length [.positions g ps]) occupied tail

theorem ObservedAt.split {w : Writer M} {xs ys : List DiagnosticAction}
    {base : List Event} {occupied : List plan.reports.Report}
    (seen : w.ObservedAt base occupied (xs ++ ys)) :
    w.ObservedAt base occupied xs ∧
    w.ObservedAt (w.history base occupied.length xs)
      (occupied ++ (reports xs).map occupiedReport) ys := by
  induction xs generalizing base occupied with
  | nil => simpa [ObservedAt,history,events,reports] using seen
  | cons step xs ih =>
    cases step with
    | inference _ | positions _ _ | discovery _ _ _ | slot _ _ _ _ =>
      rw [List.cons_append,ObservedAt.eq_def] at seen
      obtain ⟨first,last⟩ := ih seen.2
      refine ⟨⟨seen.1,first⟩,?_⟩
      simpa only [history,events,reports,List.append_nil,List.append_assoc] using last
    | emit r =>
      rw [List.cons_append,ObservedAt] at seen
      obtain ⟨first,last⟩ := ih seen.2
      refine ⟨⟨seen.1,first⟩,?_⟩
      simpa only [history,events,reports,List.map_cons,List.append_nil,List.append_assoc,
        List.length_append,List.length_singleton,List.nil_append,List.cons_append] using last

def Arrives (history : List Event) (out : ReportsVec) (run : Emission M) : Prop :=
  ∃ next, (run = ok (.Ok out,next) ∧ w.live next history ∧ Passed w.machine history) ∨
    ∃ reason, run = ok (.Err reason,next) ∧ WriteStop w.machine history reason

def Allows (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (expr : Usize) (ann : plan.AnnRef) : Prop :=
  ∀ ps : Positions, plan.scope_reasons.ann_positions directReports rp ra expr ann () =
    ok (.Ok ps,()) → w.allow ps.val ∧ w.invalid ∧
      ∀ (fit : Bool) prepared,
        (if fit then ok ps else plan.scope_reasons.mark_children rp ra ps) = ok prepared →
          ∀ pos ∈ prepared.val, pos.path.val.length < nodeLimit

def Covers (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) : Prop :=
  ¬ Accepted P A → w.invalid ∧ ∀ {expr : Usize} {ann e a}, P.HasExpr e →
    ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra ann a → w.Allows rp ra expr ann

/-- Each new queue uses the policy selected at its actual starting history. -/
def Scheduled : List Event → Nat → List DiagnosticAction → Prop
  | _, _, [] => True
  | base, n, .inference req :: xs =>
    Addressable 64 req ∧ Scheduled (w.history base n [.inference req]) n xs
  | base, n, .slot kind g stride count :: xs =>
    (g = w.slotGrowth kind base ∧ w.invalid ∧ stride = (w.slotSize kind).val ∧ count < slotLimit kind) ∧
      Scheduled (w.history base n [.slot kind g stride count]) n xs
  | base, n, .discovery kind s writes :: xs =>
    (s = (w.discoveryWriter kind base).storage ∧ w.invalid ∧
      (s.word ≤ 8 → s.entry ≤ 128 → s.failure ≤ 128 →
        Addressable 64 (DiscoveryWrite.events s 0 0 writes))) ∧
      Scheduled (w.history base n [.discovery kind s writes]) n xs
  | base, n, .positions g ps :: xs =>
    g = w.queues base ∧ Scheduled (w.history base n [.positions g ps]) n xs
  | base, n, .emit r :: xs => Scheduled (w.history base n [.emit r]) (n+1) xs

theorem Scheduled.append {w : Writer M} {xs ys : List DiagnosticAction}
    {base : List Event} {n : Nat}
    (first : w.Scheduled base n xs)
    (last : w.Scheduled (w.history base n xs) (n + (reports xs).length) ys) :
    w.Scheduled base n (xs ++ ys) := by
  induction xs generalizing base n with
  | nil => simpa [history,events,reports] using last
  | cons head tail ih =>
    cases head with
    | inference _ | positions _ _ | discovery _ _ _ | slot _ _ _ _ =>
      refine ⟨first.1,ih first.2 ?_⟩
      simpa only [history,events,reports,List.append_nil,List.append_assoc] using last
    | emit r =>
      apply ih first
      simpa only [history,events,reports,List.append_nil,List.append_assoc,List.length_cons,
        show n + ((reports tail).length + 1) = n + 1 + (reports tail).length by omega] using last

theorem Scheduled.inference_layout {w : Writer M} {xs : List DiagnosticAction}
    {base : List Event} {n : Nat} (schedule : w.Scheduled base n xs)
    (req : List Event) (mem : DiagnosticAction.inference req ∈ xs) : Addressable 64 req := by
  induction xs generalizing base n with
  | nil => cases mem
  | cons step xs ih =>
    cases step with
    | inference events =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        exact schedule.1
      · exact ih schedule.2 tail
    | discovery _ _ _ | positions _ _ | slot _ _ _ _ =>
      exact ih schedule.2 ((List.mem_cons.mp mem).resolve_left (by simp))
    | emit r => exact ih schedule ((List.mem_cons.mp mem).resolve_left (by simp))

theorem Scheduled.slot_layout {w : Writer M} {xs : List DiagnosticAction}
    {base : List Event} {n : Nat} (schedule : w.Scheduled base n xs)
    (small : (w.failure .ranking).val ≤ 128)
    (kind : DiagnosticSlot) (g : Growth) (stride count : Nat) (mem : slot kind g stride count ∈ xs) :
    Addressable 64 (g.push stride count) := by
  induction xs generalizing base n with
  | nil => cases mem
  | cons step xs ih =>
    cases step with
    | slot k policy width occupied =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        obtain ⟨_,_,size,bound⟩ := schedule.1
        have lim : stride ≤ 128 ∧ count < 2 * nodeLimit := by
          rw [size]
          cases kind with
          | merge => exact ⟨small,bound⟩
          | binder => exact ⟨w.binders.binder,by change count < nodeLimit at bound; omega⟩
        apply Growth.push_layout
        have cap : nodeLimit ≤ 4294967296 := min_le_left _ _
        exact lt_of_le_of_lt (Nat.mul_le_mul (show count + 1 ≤ 2 * 4294967296 by omega)
          (show stride ≤ 128 by omega)) (by decide)
      · exact ih schedule.2 tail
    | discovery _ _ _ | positions _ _ | inference _ => exact ih schedule.2 ((List.mem_cons.mp mem).resolve_left (by simp))
    | emit r => exact ih schedule ((List.mem_cons.mp mem).resolve_left (by simp))

theorem Scheduled.layout {w : Writer M} {xs : List DiagnosticAction}
    {base : List Event} {n : Nat} (schedule : w.Scheduled base n xs)
    (word : w.word.val ≤ 8) (kind : DiscoveryKind)
    (entry : (w.entry kind).val ≤ 128) (failure : (w.failure kind).val ≤ 128)
    (s : DiscoveryStorage) (writes : List DiscoveryWrite) (mem : discovery kind s writes ∈ xs) :
    Addressable 64 (DiscoveryWrite.events s 0 0 writes) := by
  induction xs generalizing base n with
  | nil => cases mem
  | cons step xs ih =>
    cases step with
    | discovery k storage actions =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        obtain ⟨eq,_,bound⟩ := schedule.1
        subst s
        exact bound word entry failure
      · exact ih schedule.2 tail
    | slot _ _ _ _ | positions _ _ | inference _ => exact ih schedule.2 ((List.mem_cons.mp mem).resolve_left (by simp))
    | emit r => exact ih schedule ((List.mem_cons.mp mem).resolve_left (by simp))

def Follows (out v : ReportsVec) (run : M → Emission M) : Prop :=
  ∀ base, ∃ trace, Spans trace out.val v.val ∧
    (∀ g ps, .positions g ps ∈ trace → w.allow ps) ∧
    w.Scheduled base out.val.length trace ∧
    ∀ state, w.ObservedAt base (out.val.map occupiedReport) trace → w.live state base →
      Passed w.machine base → w.Arrives (w.history base out.val.length trace) v (run state)

theorem noWrite {out v : ReportsVec} (same : v.val.map occupiedReport = out.val.map occupiedReport) :
    w.Follows out v (fun s => ok (.Ok v,s)) := by
  intro base
  refine ⟨[],by simpa [Spans,reports] using same,by simp,by trivial,?_⟩
  intro state obs here passed
  simp only [history,events,List.append_nil]
  exact ⟨state,.inl ⟨rfl,here,passed⟩⟩

theorem stays (out : ReportsVec) : w.Follows out out (fun s => ok (.Ok out,s)) :=
  w.noWrite rfl

variable {w : Writer M}

theorem Follows.thenRun {out mid v : ReportsVec} {first rest run : M → Emission M}
    (before : w.Follows out mid first) (after : w.Follows mid v rest)
    (continued : ∀ s next, first s = ok (.Ok mid,next) → run s = rest next)
    (stopped : ∀ s next reason, first s = ok (.Err reason,next) → run s = ok (.Err reason,next)) :
    w.Follows out v run := by
  intro base
  obtain ⟨xs,start,early,firstSchedule,firstRun⟩ := before base
  obtain ⟨ys,finish,late,lastSchedule,lastRun⟩ := after (w.history base out.val.length xs)
  refine ⟨xs ++ ys,start.thenSteps finish,?_,?_,?_⟩
  · intro g ps atQueue
    exact (List.mem_append.mp atQueue).elim (early g ps) (late g ps)
  · exact firstSchedule.append (by rw [← start.length]; exact lastSchedule)
  intro state obs here passed
  obtain ⟨one,two⟩ := ObservedAt.split obs
  rw [List.length_map,← List.map_append,← start] at two
  unfold history
  rw [events_append,← List.append_assoc,← start.length]
  obtain ⟨next,⟨step,alive,pass⟩ | ⟨reason,step,failed⟩⟩ := firstRun state one here passed
  · rw [continued state next step]
    exact lastRun next two alive pass
  · exact ⟨next,.inr ⟨reason,stopped state next reason step,failed.append _⟩⟩

theorem single {out v : ReportsVec} {r : plan.reports.Report} {run : M → Emission M}
    (contents : v.val = out.val ++ [r])
    (perform : ∀ base state,
      (∀ next, let seen := base ++ freshEvents (reasonPath r.reason).length w.word.val
               w.live next seen → w.growth.At w.host w.machine w.live w.stride next seen out) →
      w.live state base → Passed w.machine base →
        w.Arrives (base ++ diagnosticEvents w.growth w.word.val w.stride.val out.val.length
          true false (reasonPath r.reason)) v (run state)) :
    w.Follows out v run := by
  intro base
  refine ⟨[.emit r],by rw [Spans,contents]; rfl,by simp,by trivial,?_⟩
  intro state obs here passed
  simp only [history,events,List.append_nil]
  exact perform base state (obs.1 out rfl) here passed

theorem follows_add (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    {out : ReportsVec} {spot : plan.reports.Spot} {start : Usize} {holds : Bool}
    {fault : plan.scope_reasons.Fault} {path : alloc.vec.Vec Usize} {result}
    (direct : plan.scope_reasons.add directReports ((),out) (spot,start) holds fault path.deref =
      ok (result,())) :
    ∃ v, result = .Ok v ∧ w.Follows out v (fun s =>
      plan.scope_reasons.add (plan.reports.ReportBuffer.Blanket w.host)
        (s,out) (spot,start) holds fault path.deref) := by
  obtain ⟨reason,tag,pathEq⟩ : ∃ reason, plan.scope_reasons.at_path fault path = ok reason ∧
      reasonPath reason = path.val := by cases fault <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨b,seen⟩ : ∃ b, holds = true →
      plan.scope_reasons.present out.deref start fault path.deref = ok b := by
    cases holds
    · exact ⟨false,by simp⟩
    simp only [plan.scope_reasons.add,uncurry,ite_true] at direct
    obtain ⟨b,call,_⟩ := (HeapSpec.bind_eq_ok ..).mp direct
    exact ⟨b,fun _ => call⟩
  rw [diagnostic_add out spot start holds b fault path reason tag seen] at direct
  by_cases emit : holds = true ∧ b = false
  · obtain ⟨rfl,rfl⟩ := emit
    simp only [diagnosticPath,Bool.not_false,Bool.and_self,ite_true] at direct
    obtain ⟨v,push,eq⟩ := (HeapSpec.bind_eq_ok ..).mp direct
    have contents := Replay.vec_push_ok_val push
    have small := v.property
    rw [contents,List.length_append,List.length_singleton] at small
    refine ⟨v,(congrArg Prod.fst (ok_injective eq)).symm,single contents ?_⟩
    intro base state atWrite here passed
    dsimp only at atWrite
    rw [pathEq] at atWrite
    obtain ⟨next,wrote | stopped⟩ := checked_add out spot start true false fault path reason tag seen
      physical atWrite here passed width (fun _ _ => small)
    unfold Arrives
    simp only [pathEq]
    · obtain ⟨v',call,alive,pass,eq'⟩ := wrote
      have same : v' = v := by
        apply alloc.vec.Vec.ext
        simpa [diagnosticPath,contents] using eq'
      subst v'
      exact ⟨next,.inl ⟨call,alive,pass⟩⟩
    · unfold Arrives
      simp only [pathEq]
      exact ⟨next,.inr stopped⟩
  · have no : diagnosticPath holds b path.val = none := by
      cases holds <;> cases b <;> simp_all [diagnosticPath]
    rw [no] at direct
    refine ⟨out,(congrArg Prod.fst (ok_injective direct)).symm,?_⟩
    cases holds
    · exact w.stays out
    have repeated : b = true := by simpa using emit
    have present := seen rfl
    simp only [plan.scope_reasons.add,uncurry,ite_true,present,bind_ok,repeated]
    exact w.stays out

end Writer
end Lemma.Link.SC
