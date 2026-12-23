module
public import Proofs.Query.FirstWay
public import Proofs.Query.WorldBegin
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable eval.query.ways eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride dense : Usize} {bound : Nat}

/-- The two query modes share initialization. The accepting caller supplies
    the empty request. A refusal keeps exactly the preceding reservations. -/
theorem RecordHost.first_world (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (slots : SlotsAt Way host m live stride) (bytes : stride.val < 2 ^ (m.bits - 1))
    (entries : FreshHost outcome.Entry host m live dense)
    (ctx : eval.context.Ctx) (kind : eval.query.world.Kind) (hk : kind = .Accepting → ctx.request.entries.val = [])
    (here : live state prior) (paid : Passed m prior) :
    World.try_new (table.IndexBuffer.Blanket host) (stacks.VisitBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) ctx kind state ⦃ r =>
      WorldEnded m live prior id (do let w ← World.new ctx kind; ok (.Ok w,())) (r.1,(),r.2) ⦄ := by
  have gate : (if decide (Kind.read_discriminant kind = Kind.read_discriminant .Accepting) then do
      let empty ← alloc.vec.Vec.is_empty ctx.request.entries
      massert empty
      ok ctx.request
    else ok ctx.request) = ok ctx.request := by
    cases kind <;> simp [Kind.read_discriminant,alloc.vec.Vec.is_empty,massert,hk]
  unfold World.new World.try_new
  simp only [Kind.Insts.CoreCmpPartialEqKind.eq,bind_ok,gate]
  obtain ⟨xs,a,t,⟨dst,run,h1,p1,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.empty_places (bound := bound) b.width here paid
  case inr =>
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid (a.layout layout.cells layout.start) stop rfl
  simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes (a.layout layout.cells layout.start) paid ?_
  obtain ⟨xs,a,t,⟨dst,run,h2,p2,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.start_run (bound := bound) b.width h1 p1
  case inr =>
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 (a.layout layout.cells layout.start) stop rfl
  simp only [run,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes (a.layout layout.cells layout.start) p1 ?_
  obtain ⟨xs,a,t,⟨dst,run,h3,p3,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.world_memo (bound := bound) b.width entries h2 p2
  case inr =>
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p2 (a.layout layout.cells layout.start) stop rfl
  simp only [run,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes (a.layout layout.cells layout.start) p2 ?_
  obtain ⟨xs,a,t,⟨dst,run,h4,p4,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.first_way layout slots bytes h3 p3
  case inr =>
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p3 a stop rfl
  simp only [run,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes a p3 ?_
  obtain ⟨xs,a,t,⟨dst,run,h5,p5,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.world_index (bound := bound) b.width h4 p4
  case inr =>
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p4 (a.layout layout.cells layout.start) stop rfl
  simp only [run,direct,uncurry,bind_ok]
  simp only [NeedStack.new,eval.paths.Paths.new,eval.paths.NamedPaths.new,
    eval.paths.PathIndex.new,uncurry,bind_ok,spec_ok,plan.types.copied]
  exact WorldEnded.granted (a.layout layout.cells layout.start) h5 p5 rfl

end Lemma.Ir.Execution
