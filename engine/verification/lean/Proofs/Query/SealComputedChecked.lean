module
public import Proofs.Query.WorldCompute
public import Proofs.Query.FamilyChecked
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

open Record

open RecordJoin QueryDepthW.Family
/-- The suffix after element discovery. The record is returned only after
the family insert and the last size check, in that order. -/
def sealComputed (buf : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (pi : outcome.Place) (rep : eval.query.table.Rep)
    (el : Elems) (reads ways : IdSet) (global shared : Bool) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let (r,g,d,s) ← W.add_family buf.astepSupplyBufferInst.stepsApplicationBufferInst
    buf.ProjectionBufferInst.tableIndexBufferInst h id pi rep el state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let room ← W.room g
    let cf' ← core.result.Result.Insts.CoreOpsTry.branch room
    match cf' with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (.Ok ⟨rep,d.elems,d.families,reads,ways,global,shared⟩,W,g,s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.table.Record (core.convert.FromSame Halt) residual
      ok (failed,W,g,s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.table.Record (core.convert.FromSame Halt) residual
    ok (failed,W,g,s)

theorem RecordHost.seal_computed (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 64) (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {rep : eval.query.table.Rep} {D : ARep} (hD : RepRep nodes h rep D)
    {el : Elems} {F : Place → Prop} (hel : PlacesOf ps el.families F)
    (space : held W h < bound) (reads ways : IdSet) (global shared : Bool) :
    sealComputed (RoundBuffer.Blanket host) W h id pi rep el reads ways global shared state ⦃ r =>
      ReadEnded m live prior
        (sealComputed Lemma_irEvalQueryWorldRoundBuffer W h id pi rep el reads ways global shared ()) r ⦄ := by
  have len := hel.length
  have plen := A.known.core.table.1.length_eq
  unfold held at space
  obtain ⟨xs,hs,-⟩ := show PlacesOf ps el.families F from hel
  rw [idSetRep_length hs] at len
  obtain ⟨top,test,-⟩ := spec_imp_exists (rep_is_top_spec hD)
  have rows : top = true → ∃ answer dst, W.rows_given Lemma_irEvalStepsApplicationBuffer h pi () =
      ok (.Ok answer,dst,()) := by
    intro ht
    obtain ⟨⟨out,g,⟨⟩⟩,run,⟨answer,eq,-⟩,-⟩ := spec_imp_exists (rows_given_spec hS A fit)
    exact ⟨answer,g,by rw [run]; exact congrArg (fun r => ok (r,g,())) eq⟩
  unfold sealComputed ReadEnded
  refine spec_bind (strict.family b.merge b.width here paid (by omega) layout.room layout.cells
    items (el := el) hs (by omega) test rows id) ?_
  rintro ⟨out,g,d,s⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ay stop rfl
  obtain ⟨⟨res,dst,t,⟨⟩⟩,call,eq,⟨ext,wf,-,small⟩,-⟩ := spec_imp_exists
    (self_family_spec hS A fit hD isTop_eq_true_iff.symm hel)
  rw [call,bind_ok] at same
  cases ok_injective same
  dsimp only at eq ext wf small
  subst out
  obtain ⟨-,A1⟩ := A.grow ext wf (small A.known.core.small)
  obtain ⟨r,testRoom,-⟩ := spec_imp_exists (world_room_spec A1.known.core)
  cases r <;> simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    testRoom,from_halt,spec_ok] <;> exact .granted ay active pass rfl

end Lemma.Ir.Execution
