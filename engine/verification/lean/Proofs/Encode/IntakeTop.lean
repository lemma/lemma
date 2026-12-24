module
public import Proofs.Encode.IntakeFinal
public import Proofs.Encode.IntakeBounds

/-! `intake` and `IntakeRefines`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir Lemma.Link.PathsSpec

/-- No facts are held at first. -/
theorem paths_new_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} :
    eval.paths.Paths.new ctx.program.root ⦃ paths => PathsInv ctx heap c paths [] ⦄ := by
  unfold eval.paths.Paths.new
  refine spec_bind ix_new ?_
  intro pi hpi
  simp only [spec_ok]
  exact ⟨rfl, hpi, by simp [alloc.vec.Vec.new], fun h => absurd rfl h,
    fun i p f hi => by simp at hi, fun p hp => by simp at hp, fun p hp => by simp at hp⟩

theorem check_spec_bounded {M : Type} {ops : eval.paths.PathBuffer M} {limit : Nat} (model : PathModel ops limit)
    {state : M} (active : model.live state)
    {nodes : List ir.program.Node} (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    {c : Ctx} (E : PEnv nodes ctx heap c) (bound : heap.cells.val.length ≤ limit) :
    eval.intake.check ops ctx heap state ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2 reason
      | .Ok accepted => model.live r.2 ∧ (accepted = true ↔ c.Intake) ⦄ := by
  unfold eval.intake.check
  refine spec_bind (paths_new_spec (heap := heap) (c := c)) ?_
  intro paths I
  refine spec_mono (intake_loop_spec_bounded model active ctx heap E paths [] I bound) ?_
  rintro ⟨decision,next⟩ result
  cases decision with
  | Err => exact result
  | Ok b =>
    obtain ⟨alive,hT,hF⟩ := result
    refine ⟨alive,?_⟩
    rw [← intake_iff E.hw E.req]
    cases b with
    | true => exact ⟨fun _ => hT rfl, fun _ => rfl⟩
    | false => exact ⟨fun h => by simp at h, fun h => absurd h (hF rfl)⟩

theorem check_spec {M : Type} {ops : eval.paths.PathBuffer M} (model : PathModel ops)
    {state : M} (active : model.live state)
    {nodes : List ir.program.Node} (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    {c : Ctx} (E : PEnv nodes ctx heap c) :
    eval.intake.check ops ctx heap state ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2 reason
      | .Ok accepted => model.live r.2 ∧ (accepted = true ↔ c.Intake) ⦄ :=
  check_spec_bounded model active ctx heap E heap.cells.property

theorem intake_spec {nodes : List ir.program.Node} (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    {c : Ctx} (E : PEnv nodes ctx heap c) :
    eval.intake ctx heap ⦃ r => r = true ↔ c.Intake ⦄ := by
  unfold eval.intake eval.intake.intake
  refine spec_bind (check_spec directPaths (state := ()) trivial ctx heap E) ?_
  rintro ⟨result,next⟩ post
  cases result with
  | Err => exact False.elim post
  | Ok accepted => exact (spec_ok _).mpr post.2

/-- `intake` accepts exactly the requests that belong to the plan, for a planned program. -/
theorem intake_preserves {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hplan : Planned c.prog c.ann) :
    ∃ b, eval.intake ctx heap = .ok b ∧ (b = true ↔ c.Intake) := by
  obtain ⟨hprog, hann, hreq, _⟩ := hrep
  obtain ⟨hwp, hwa, hwh, hwr, hwt⟩ := hwf
  have hca : CtxAgree ctx c.prog c.ann :=
    ⟨hprog, hwt, hplan.hshaped, hplan.hscope.1, Encode.partsBelow_of_wf hwp.1⟩
  obtain ⟨b, heq, hb⟩ := spec_imp_exists (intake_spec ctx heap ⟨hwh, hca, hreq⟩)
  exact ⟨b, heq, hb⟩

theorem intakeRefines : IntakeRefines :=
  fun _ _ _ hrep hwf _ hplan => intake_preserves hrep hwf hplan

end Lemma.Link.Encode
