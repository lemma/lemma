module

public import Proofs.ExecutionFindExit
public import Proofs.Query.FindResultLoop
public import Proofs.Query.RustLists1FindSpec

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists WorldEnsure
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}
    {h : heap.Heap} {g : Gathered} {a : lists.At} {c : Ctx} {Φ : Frame}
    {rs : List Place} {C : ARep} {any : Bool}

theorem StrictHost.find_failure (b : StrictHost host m live)
    (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep a.ctx h c) (wf : WfCtx a.ctx h) (delta : c.δ = δRust)
    (frame : FrameRep a.ctx.program.exprs.nodes.val h a.place.frame.val Φ)
    (small : CellsSmall h) (hg : GatheredRep a.ctx.program.exprs.nodes.val h g C rs any)
    (space : 6 * (h.cells.val.length + 3) ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1)) :
    findFailure (steps_lists.FindBuffer.Blanket host) (table.IndexBuffer.Blanket host) h a g state
      ⦃ ListEnded m live prior (fun r => findFailure Lemma_irEvalSteps_listsFindBuffer directIds h a g () =
        ok (r.1,r.2.1,r.2.2,())) ⦄ := by
  have req : Lists.RequirementRep a.ctx.program.exprs.nodes.val h
      (heap.Requirement.Match (alloc.vec.Vec.new Usize)) (.match_ []) := by
    simp [Lists.RequirementRep,ids,alloc.vec.Vec.new]
  have raiseEnv : RaiseEnv a.ctx c := ⟨env.1,wf.1,delta,wf.2.2.2.2⟩
  obtain ⟨o,h1,raised,ext,len,_,valid,rep⟩ := raise_one raiseEnv wf.2.2.1 small (by omega) frame req
    (by simp [HeapSpec.ReqSmall,HeapSpec.reqValueLens])
  obtain ⟨xs,cost,s,attempt⟩ := b.no_match (place := a.place) (limit := bound) width here paid
    env wf frame (by omega) raised
  have layout := cost.layout (by omega) le_rfl cells items
  unfold findFailure
  simp only [Lemma_irEvalSteps_listsFindBuffer.no_match,
    raised,bind_ok,uncurry]
  rcases attempt with ⟨write,active,grants⟩ | ⟨reason,discarded,write,_,_,stop⟩
  case inr =>
    simp only [write,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact ListEnded.refused layout paid stop
  refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := xs) done layout paid)
  simp only [write,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok']
  obtain ⟨ys,bill,t,action⟩ := merge.outcome (bound := bound) width valid rep (by omega) (by omega) active grants
  have copies : (bound + 1) * 96 < 2 ^ (m.bits - 1) := by omega
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  have fits := bill.layout copies start
  rcases action with ⟨dst,call,active1,pass,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [call,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact ListEnded.refused fits grants stop
  refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := ys) done fits grants)
  have spec := rep_of_outcome_spec valid rep
  simp only [query.table.Rep.of_outcome,direct,uncurry,bind_ok,plan.types.copied,spec_ok] at spec
  have current := gatheredRep_mono ext hg
  have cap : C.size + (ARep.ofOutcome (c.raise Φ (.match_ []))).size ≤ bound := by
    have := repRep_size current.1
    have := repRep_size spec
    omega
  simp only [call,direct,uncurry,bind_ok,QueryWorld.branch_ok']
  refine GatherResult.then_list (h := h1)
    (merge.gather_rep width active1 pass current spec cap room copies start) pass ?_ ?_
  · intros; simp only [uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err']
  intro g1 u zs active2 pass2 joined
  simp only [direct_join,joined,bind_ok,uncurry,QueryWorld.branch_ok',spec_ok]
  exact ListEnded.now active2 pass2 rfl

end Lemma.Ir.Execution
