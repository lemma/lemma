module
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.DirectRun

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open QuerySearch eval.query.astep plan.occurrences.Direct.Insts

/-- Compare the two returned buffers and the answer, retaining the host for the next call. -/
def ReadEnded {α β : Type} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result α Halt × eval.query.world.World × β × Unit))
    (r : core.result.Result α Halt × eval.query.world.World × β × M) : Prop :=
  WorldEnded m live prior Halt.Stop
    (do let (out,t,buf,_) ← direct; ok (out,t,buf))
    (r.1,(r.2.1,r.2.2.1),r.2.2.2)

/-- The stored record is copied first. Only a finished record can require
    a further allocation in the table of supplied operands. -/
theorem RecordHost.checked_give (b : RecordHost host m live word entry place flag record row)
    {stride : Usize} (slots : SlotsAt Rep host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps) (hp : PlaceRep nodes h p ρ)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (budget : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some true →
      ∀ src, W.table.records.val[i]? = some src → recSize src (R ρ) ≤ bound)
    {rr : ReadReps} {gs : List Place} (seen : ReadRepsRep nodes h rr gs R)
    (fresh : ρ ∉ gs) (len : gs.length < bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    W.try_give_rep (ReadBuffer.Blanket host) p rr state ⦃ r =>
      ReadEnded m live prior (W.try_give_rep Lemma_irEvalQueryWorldReadBuffer p rr ()) r ⦄ := by
  rw [provide_eq]
  unfold eval.query.world.World.try_give_rep
  refine spec_bind (b.checked_recall here paid A hp few layout budget) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  unfold ReadEnded
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,spec_ok]
    exact .stopped paid space stop rfl
  simp only [Lemma.Link.WorldStorage.directRep,same,bind_ok,uncurry]
  cases result with
  | Err err =>
    cases err <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,
      uncurry,spec_ok] <;> exact .granted space active pass rfl
  | Ok src =>
    have hn : WfExprs nodes := by rw [← A.core.nodesEq]; exact A.core.wfCtx.1.1
    obtain ⟨ys,room,last,run⟩ := b.merge.give_read b.places slots b.width active pass hn A.wf
      seen hp fresh src.rep len layout.room layout.cells layout.start layout.places bytes
    simp only [ReadBuffer.Blanket.provide]
    rcases run with ⟨dst,give,done,through,copy⟩ | ⟨reason,discard,give,stop⟩
    · simp only [give,bind_ok,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        copy,lift,spec_ok]
      exact .prepend (.granted room done through rfl) space paid
    · simp only [give,bind_ok,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        from_halt,spec_ok]
      exact .prepend (.stopped pass room stop rfl) space paid

end Lemma.Ir.Execution
