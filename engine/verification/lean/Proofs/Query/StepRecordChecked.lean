module
public import Proofs.Bounds.Retry
public import Proofs.Query.RecordAfterStep
public import Proofs.Query.RuleInputs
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


def stepAndRecord (buf : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (pi : outcome.Place) (followed : paths.Followed)
    (ways : IdSet) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let (r,t,g,s) ← try_step_of buf.ProjectionBufferInst W h id pi followed state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue a =>
    let room ← t.room g
    let pass ← core.result.Result.Insts.CoreOpsTry.branch room
    match pass with
    | core.ops.control_flow.ControlFlow.Continue _ => recordAfterStep buf t g id pi a ways s
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.table.Record (core.convert.FromSame Halt) residual
      ok (failed,t,g,s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.table.Record (core.convert.FromSame Halt) residual
    ok (failed,t,g,s)

theorem RecordHost.step_and_record_priced (mode : RetryMode) (b : RecordHost host m live word entry place flag record row)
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
    (paid : Passed m prior)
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
    {e : Nat} (he : NodesWithin nodes c.prog junctionLen e)
    (made : MadeAll w c.ann S W ps)
    {followed : paths.Followed} (hk : KnownOk nodes h w π followed)
    (access : try_step_of (ProjectionBuffer.Blanket host) W h id pi followed state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directStep W h id pi followed)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄)
    (enough : ∀ d, askedAt W id.val + d ≤ (w₀.asked c.ann S π).ncard →
      3 * (held W h + (stepOfLen C e P N + d * mode.rate w₀ c.ann S C e P N π) + (P + C.insts + 1) + 18 + L) ≤ bound)
    (space : ∀ d, askedAt W id.val + d ≤ (w₀.asked c.ann S π).ncard →
      6 * (held W h + (stepOfLen C e P N + d * mode.rate w₀ c.ann S C e P N π) + (P + C.insts + 1) +
        givenRules C + ruleLen C + elementRules C (P + C.insts + 1 + ruleLen C) + 1) ≤ bound)
    (ways : IdSet) :
    stepAndRecord (RoundBuffer.Blanket host) W h id pi followed ways state ⦃ r =>
      ReadEnded m live prior
        (stepAndRecord Lemma_irEvalQueryWorldRoundBuffer W h id pi followed ways ()) r ⦄ := by
  unfold ReadEnded stepAndRecord
  refine spec_bind access ?_
  rintro ⟨result,t,g,s⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  have post := step_of_spec hS hrep hδ A fit hk
  rw [same,spec_ok] at post
  simp only [try_step_eq,same,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok a =>
  obtain ⟨qs,n,move,known,D,sr,hD,hsr,hst⟩ := post
  obtain ⟨⟨d,d1,⟨-,cap⟩,-⟩,len⟩ := (step_of_size_priced hS hrep hδ seen B hC he A hm made fit hk
    (known_met hS seen B hm.1 hk) caps ⟨mode.rate w₀ c.ann S C e P N π,mode.floor hC B e π⟩).out same
  dsimp only at cap
  have size := cap.size
  have len : a.reads.val.length ≤ P + C.insts + 1 := len
  have cost := elementRules_mono (C := C) (Nat.add_le_add_right len (ruleLen C))
  have small := enough d d1
  have big := space d d1
  obtain ⟨test,roomCall,room⟩ := spec_imp_exists (world_room_spec known.core)
  simp only [roomCall,bind_ok]
  cases test with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    simp only [bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact b.record_after_step strict rows slots pairs fresh pairBytes outcomes bytesOf program supply
      hrep hδ active pass hS (A.next move known) room.1 layout items bytes
      (budget.move A.known.core move) (fun hc => (previous hc).move move)
      cap.caps seen B hC hm hD hsr hst (by dsimp only; omega) (by dsimp only; omega) ways

theorem RecordHost.step_and_record (b : RecordHost host m live word entry place flag record row)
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
    (paid : Passed m prior)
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
    {e : Nat} (he : NodesWithin nodes c.prog junctionLen e)
    (made : MadeAll w c.ann S W ps)
    {followed : paths.Followed} (hk : KnownOk nodes h w π followed)
    (access : try_step_of (ProjectionBuffer.Blanket host) W h id pi followed state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directStep W h id pi followed)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄)
    (enough : ∀ d, askedAt W id.val + d ≤ (w₀.asked c.ann S π).ncard →
      3 * (held W h + (stepOfLen C e P N + d * runLen C e P N) + (P + C.insts + 1) + 18 + L) ≤ bound)
    (space : ∀ d, askedAt W id.val + d ≤ (w₀.asked c.ann S π).ncard →
      6 * (held W h + (stepOfLen C e P N + d * runLen C e P N) + (P + C.insts + 1) +
        givenRules C + ruleLen C + elementRules C (P + C.insts + 1 + ruleLen C) + 1) ≤ bound)
    (ways : IdSet) :
    stepAndRecord (RoundBuffer.Blanket host) W h id pi followed ways state ⦃ r =>
      ReadEnded m live prior
        (stepAndRecord Lemma_irEvalQueryWorldRoundBuffer W h id pi followed ways ()) r ⦄ :=
  RecordHost.step_and_record_priced .uniform b strict rows slots pairs fresh pairBytes outcomes bytesOf program supply
    hrep hδ paid hS A fit layout items bytes budget previous caps seen B hC hm he made hk access enough space ways

end Lemma.Ir.Execution
