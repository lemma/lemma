module
public import Proofs.Query.FinishRulesChecked
public import Proofs.Query.GivenRulesChecked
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
variable {cell item header size stride : Usize}

open Lemma.Ir.AbsStep

open Lemma.Ir.QuerySimGiven

def supplyRecord (buf : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (pi : outcome.Place) (step rep : eval.query.table.Rep)
    (el : Elems) (reads ways : IdSet) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let (r,t,g,a,d,s) ← W.given_rules buf.pathsPathBufferInst buf.plantypingSlotSelfKnownPathInst
    buf.plantypingSlotSelfUsizeInst buf.contextSearchBufferInst buf.contextDimensionBufferInst
    buf.astepSupplyBufferInst buf.steps_listsMapBufferInst.cellsRowBufferInst
    buf.ProjectionBufferInst.tableIndexBufferInst
    buf.ProjectionBufferInst.RunBufferInst.ReadBufferInst.RecordBufferInst h pi step rep el state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue global =>
    let room ← t.room g
    let cf' ← core.result.Result.Insts.CoreOpsTry.branch room
    match cf' with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      finishRules buf t g id pi a d reads ways global s
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.table.Record (core.convert.FromSame Halt) residual
      ok (failed,t,g,s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.table.Record (core.convert.FromSame Halt) residual
    ok (failed,t,g,s)

theorem RecordHost.supply_record (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    {pair : Usize} (pairs : SlotsAt (Usize × Option outcome.Place) host m live pair)
    (fresh : FreshHost outcome.Place host m live place)
    (pairBytes : bound * pair.val < 2 ^ (m.bits - 1))
    {value : Usize} (outcomes : SlotsAt outcome.Outcome host m live value)
    {limit : Nat} (bytesOf : SupplyLayout m bound limit value)
    (program : planWork c.prog c.ann ≤ limit)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (hrep : c.Fits) (hδ : c.δ = δRust)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 0) (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {w₀ : Lemma.Ir.World} {S : Start} {P I N width L K : Nat}
    (seen : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    (hm : Late.MadeP w c.ann S π)
    {rep : eval.query.table.Rep} {D : ARep} {sr : List Place}
    (step : StepHyp w π D sr) {raw : eval.query.table.Rep}
    (rawRep : RepRep nodes h raw D) (meaning : RepOf nodes h rep D)
    {reads : IdSet} (hr : PlacesOf ps reads (· ∈ sr))
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (enough : 3 * (held W h + 18 + L) ≤ bound)
    (space : 6 * (held W h + givenRules C + ruleLen C +
      elementRules C (reads.items.val.length + ruleLen C) + 1) ≤ bound)
    (ways : IdSet) :
    supplyRecord (RoundBuffer.Blanket host) W h id pi raw rep el reads ways state ⦃ r =>
      ReadEnded m live prior
        (supplyRecord Lemma_irEvalQueryWorldRoundBuffer W h id pi raw rep el reads ways ()) r ⦄ := by
  unfold ReadEnded supplyRecord
  have heldCtx : Held C W.ctx W h := by rw [caps.same]; exact caps
  refine spec_bind (b.given_rules strict here paid layout outcomes bytesOf enough budget program
    supply hS hrep hδ seen B A hm fit rawRep step meaning hel heldCtx) ?_
  rintro ⟨result,t,g,a,d,s⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨out,t',g',a',d',⟨⟩⟩,call,post⟩ := spec_imp_exists
    (given_rules_spec hS hrep hδ A fit rawRep step meaning hel)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok global =>
  simp only [bind_ok]
  obtain ⟨qs,n,move,known,-,rep1,el1,-⟩ := post
  dsimp only at move known rep1 el1
  have cap := ((given_rules_size hS hrep hδ seen B hC A hm fit rawRep step meaning hel caps).out call).2
  have cost := cap.size
  dsimp only at cost
  obtain ⟨test,roomCall,room⟩ := spec_imp_exists (world_room_spec known.core)
  simp only [roomCall,bind_ok]
  cases test with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    simp only [bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact b.finish_rules strict rows slots pairs fresh pairBytes active pass hS (A.next move known)
      room.1 layout items bytes (budget.move A.known.core move) (fun hc => (previous hc).move move)
      cap.caps seen B hC hm step rep1 (hr.mono move.step.places) el1 (by omega) ways global

end Lemma.Ir.Execution
