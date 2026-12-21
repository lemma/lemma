module
public import Proofs.Reasons.ScopeDelivery
public import Proofs.Reasons.ScopeQueueStorage

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

open DiagnosticAction

structure DiagnosticBuffers where
  size : Usize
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
  entrySize : ∀ k, (entry k).val ≤ 128
  failureSize : ∀ k, (failure k).val ≤ 128

variable {M : Type}

def diagnosticWriter (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (base : List Event) (word : Usize)
    (b : DiagnosticBuffers) (P : Program) (A : Annotations) : Writer M :=
  ⟨host,m,live,base,word,b.size,b.growth,b.position,b.queues,b.entry,b.failure,
    b.pending,b.failures,b.merged,b.binding,b.binders,b.inference,¬ Accepted P A,fun ps =>
    ¬ Accepted P A ∧ ∀ g word stride, word ≤ 8 → stride ≤ Usize.numBits →
      Addressable Usize.numBits (positionEvents g word stride 0 ps)⟩

namespace Writer

variable (w : Writer M) (rp : ir.program.Program) (ra : ir.annotations.Annotations)

/-- A traversal for the actual shared tables, from the caller's prior history. -/
def Delivery (rs : ReportsVec) (steps : List DiagnosticAction) : Prop :=
  Spans steps [] rs.val ∧
  (∀ g ps, .positions g ps ∈ steps → w.allow ps) ∧
  w.Scheduled w.prior 0 steps ∧
  ∀ sh all, plan.Shared.new rp ra = ok sh →
    plan.spots rp sh.members (alloc.vec.Vec.new plan.reports.Spot) = ok all →
    ∀ state, w.ObservedAt w.prior [] steps → w.live state w.prior → Passed w.machine w.prior →
      w.Arrives (w.history w.prior 0 steps) rs
        (plan.reports_into (plan.reports.ReportBuffer.Blanket w.host) rp ra sh all state)

/-- The ordinary traversal supplies the intermediate queue writes that are
absent from the returned vector. Type inference also runs on successful admission. -/
noncomputable def transcript (rs : ReportsVec) : List DiagnosticAction := by
  classical
  exact match okOpt (plan.room.room rp ra) with
  | some (.Ok _) => if h : ∃ steps, w.Delivery rp ra rs steps then h.choose else []
  | _ => []

noncomputable def diagnosticStorage (rs : ReportsVec) : List Event :=
  events w.growth w.word.val w.stride.val w.position.val 0 (w.transcript rp ra rs)

def Observed (rs : ReportsVec) : Prop := w.ObservedAt w.prior [] (w.transcript rp ra rs)

theorem storage_stop {s : eval.storage.Stop} (stop : plan.room.room rp ra = ok (.Err s))
    (rs : ReportsVec) : w.diagnosticStorage rp ra rs = [] := by
  simp [diagnosticStorage,transcript,stop,okOpt,events]

/-- Admission may infer types, but cannot emit a report or start a diagnostic walk. -/
theorem accepted_layout (valid : ¬ w.invalid) (unused : ∀ ps, ¬ w.allow ps) :
    Addressable 64 (w.diagnosticStorage rp ra (alloc.vec.Vec.new plan.reports.Report)) := by
  classical
  have empty : Addressable 64 [] := by simp [Addressable]
  unfold diagnosticStorage transcript
  split
  · split
    · next h =>
      have delivery := h.choose_spec
      have len := delivery.1.length
      have noReports : reports h.choose = [] := by simpa [alloc.vec.Vec.new] using len.symm
      suffices ∀ (xs : List DiagnosticAction) (base : List Event), reports xs = [] →
          (∀ g ps, .positions g ps ∈ xs → w.allow ps) → w.Scheduled base 0 xs →
          Addressable 64 (events w.growth w.word.val w.stride.val w.position.val 0 xs) from
        this _ _ noReports delivery.2.1 delivery.2.2.1
      intro xs
      induction xs with
      | nil => exact fun _ _ _ _ => empty
      | cons action rest ih =>
        intro base none allowed schedule
        cases action with
        | emit r => cases none
        | positions g ps => exact absurd (allowed g ps (by simp)) (unused ps)
        | slot _ _ _ _ | discovery _ _ _ => exact absurd schedule.1.2.1 valid
        | inference req =>
          exact schedule.1.append (ih _ none (fun g ps mem =>
            allowed g ps (List.mem_cons_of_mem _ mem)) schedule.2)
    · exact empty
  · exact empty

end Writer

theorem diagnostic_delivery {d : PlanData} {P : Program} {A : Annotations}
    {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word : Usize} (base : List Event) (buffers : DiagnosticBuffers)
    (physical : FreshHost Usize host m live word) (width : m.bits = Usize.numBits)
    (rep : PlanRep d P A) (inputs : PlanInputs d.program d.annotations P A)
    (room : plan.room.room d.program d.annotations = ok (.Ok ()))
    {rs : ReportsVec} (ordinary : plan.reports d.program d.annotations = ok rs) :
    let w := diagnosticWriter host m live base word buffers P A
    w.Delivery d.program d.annotations rs (w.transcript d.program d.annotations rs) := by
  classical
  let w := diagnosticWriter host m live base word buffers P A
  have covers : w.Covers d.program d.annotations P A := by
    intro rejected
    refine ⟨rejected,?_⟩
    intro expr ann e a inside node evidence ps run
    exact ⟨⟨rejected,fun g _ _ small stride =>
      positions_layout inputs inside node evidence run (List.prefix_refl _) g small stride⟩,
      rejected,position_lengths inputs inside node evidence run⟩
  obtain ⟨v,run,_,_,_,sh,all,created,listed,written⟩ :=
    reports_checked d P A rep inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2
  rw [ordinary,ok.injEq] at run
  subst v
  obtain ⟨steps,span,valid,scheduled,follow⟩ := written w covers physical width base
  have delivered : w.Delivery d.program d.annotations rs steps := by
    refine ⟨span,valid,scheduled,?_⟩
    intro sh' all' make spots
    rw [created,ok.injEq] at make
    subst sh'
    rw [listed,ok.injEq] at spots
    subst all'
    exact follow
  change w.Delivery _ _ _ (w.transcript _ _ _)
  simp only [Writer.transcript,room,okOpt]
  have existsSteps : ∃ xs, w.Delivery d.program d.annotations rs xs := ⟨steps,delivered⟩
  rw [dite_eq_left existsSteps]
  exact existsSteps.choose_spec

end Lemma.Link.SC
