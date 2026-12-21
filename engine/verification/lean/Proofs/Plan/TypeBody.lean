module
public import Proofs.Plan.TypeLaunch
public import Proofs.Plan.TypingRustBasic
public import Specification.Link.InferenceStorage
public import Proofs.Plan.CheckedStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {s : InferenceLayout}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {t : Typer} {rp : ir.program.Program} {ty : ir.syntax.Ty} {base : Option ir.syntax.Elem}

theorem base_checked (physical : ReadHost host m live s)
    (here : live state prior) (passed : Passed m prior) (direct : directBase t rp ty () = ok (.Ok base,())) :
    (checked m live).Returns (prior ++ s.listBase ty)
      (Typer.try_list_base (TableBuffer.Blanket Usize host)
        (TableBuffer.Blanket (Usize × I64) host) t rp ty state) base := by
  have width := physical.width
  obtain ⟨_,i,ids⟩ := physical.copies.ids
  obtain ⟨_,d,dimensions⟩ := physical.copies.dimensions
  cases ty with
  | Elem e =>
    have eq : none = base := by simpa [directBase,Typer.try_list_base] using direct
    subst base
    simpa [InferenceLayout.listBase,Typer.try_list_base] using
      (done (c := checked m live) (state := state) (prior := prior)
        (none : Option ir.syntax.Elem) ⟨here,passed⟩)
  | List e =>
    rw [list_base_element] at direct
    cases ok_injective direct
    apply (element (c := checked m live) (state := state) (prior := prior) (s := s.copies.sizes)
      (by rw [← d]; exact checked_fresh dimensions width)
      (by rw [← i]; exact checked_fresh ids width) ⟨here,passed⟩ e).map
    · intro next call
      simp [Typer.try_list_base,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [Typer.try_list_base,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Keyed v ps =>
    rw [list_base_keyed] at direct
    obtain ⟨valid,wf,eq⟩ := (bind_eq_ok ..).mp direct
    cases ok_injective eq
    apply (slice core.marker.CopyUsize (c := checked m live) (state := state) (prior := prior)
      (stride := s.copies.sizes.word) (slot := TableBuffer.Blanket Usize host)
      (by rw [← i]; exact checked_fresh ids width) ⟨here,passed⟩ v).map
    · intro next call
      cases valid <;> simp [Typer.try_list_base,call,wf,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [Typer.try_list_base,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

abbrev StepCall := ∀ (M : Type), InferenceBuffer M → Slot M ScopeNode → TableBuffer M Usize →
  TableBuffer M (Usize × I64) → TableBuffer M ir.syntax.KeyPart → M → Result (core.result.Result Step eval.storage.Stop × Typer × M)

abbrev decideStep (t : Typer) (index : Option eval.table.KeyTable)
    (rp : ir.program.Program) (f : Frame) : StepCall :=
  fun _ buffer nodes ids dims keys state => Typer.try_step buffer nodes ids dims keys t index rp f state

open Direct.Insts in
abbrev directStep (call : StepCall) :=
  call Unit Lemma_irPlanTypingInferenceBuffer (Lemma_irPlanTypingSlot ScopeNode) (Lemma_irPlanPremisesTableBuffer Usize)
    (Lemma_irPlanPremisesTableBuffer (Usize × I64)) (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart) ()

structure StepWrites (call : StepCall) (step : Step) (out : Typer) : Prop where
  scheduled : ∀ s : InferenceLayout, ∃ events : List Event,
    (s.Fits → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    InferenceHost host m live s → live state prior → Passed m prior →
    let run := call M (InferenceBuffer.Blanket host) (Slot.Blanket ScopeNode host) (TableBuffer.Blanket Usize host)
      (TableBuffer.Blanket (Usize × I64) host) (TableBuffer.Blanket ir.syntax.KeyPart host) state
    ∃ next, (run = ok (.Ok step,out,next) ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', run = ok (.Err reason,t',next) ∧ SC.WriteStop m (prior ++ events) reason
  observed : ∀ {s : InferenceLayout} {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    StepHost host m live s → live state prior → Passed m prior →
    ∃ events : List Event, (s.Fits → Addressable 64 events) ∧
    let run := call M (InferenceBuffer.Blanket host) (Slot.Blanket ScopeNode host) (TableBuffer.Blanket Usize host)
      (TableBuffer.Blanket (Usize × I64) host) (TableBuffer.Blanket ir.syntax.KeyPart host) state
    ∃ next, (run = ok (.Ok step,out,next) ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', run = ok (.Err reason,t',next) ∧ SC.WriteStop m (prior ++ events) reason

theorem StepWrites.fixed {call : StepCall} {step : Step} {out : Typer}
    (write : ∀ s : InferenceLayout, ∃ events : List Event,
    (s.Fits → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    ReadHost host m live s → live state prior → Passed m prior →
    let run := call M (InferenceBuffer.Blanket host) (Slot.Blanket ScopeNode host) (TableBuffer.Blanket Usize host)
      (TableBuffer.Blanket (Usize × I64) host) (TableBuffer.Blanket ir.syntax.KeyPart host) state
    ∃ next, (run = ok (.Ok step,out,next) ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', run = ok (.Err reason,t',next) ∧ SC.WriteStop m (prior ++ events) reason) : StepWrites call step out := by
  constructor
  · intro s
    obtain ⟨events,fit,run⟩ := write s
    exact ⟨events,fit,fun physical => run physical.toReadHost⟩
  · intro s M host m live state prior physical here passed
    obtain ⟨events,fit,run⟩ := write s
    exact ⟨events,fit,run physical.toReadHost here passed⟩

def StepSpec (call : StepCall) (post : Step → Typer → Prop) : Prop :=
  ∃ step out, directStep call = ok (.Ok step,out,()) ∧ StepWrites call step out ∧ post step out

theorem step_ready {post : Step → Typer → Prop} {step : Step} {out : Typer} (valid : post step out) :
    StepSpec (fun _ _ _ _ _ _ state => ok (.Ok step,out,state)) post := by
  refine ⟨step,out,rfl,?_,valid⟩
  apply StepWrites.fixed
  intro s
  refine ⟨[],by simp [Addressable],?_⟩
  intro M host m live state prior physical here passed
  exact ⟨state,.inl ⟨rfl,by simpa using here,by simpa using passed⟩⟩

end Lemma.Link.PlanRoom
