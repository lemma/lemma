module
public import Proofs.Query.SupplyRecordChecked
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

def recordAfterStep (buf : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (pi : outcome.Place) (a : eval.query.astep.AResult)
    (ways : IdSet) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let (r,t,s) ← try_rule_inputs buf.ProjectionBufferInst.RunBufferInst.ReadBufferInst.RecordBufferInst
    buf.ProjectionBufferInst.tableIndexBufferInst W a state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (rep,reads,el) := val
    supplyRecord buf t h id pi a.rep rep el reads ways s
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.table.Record (core.convert.FromSame Halt) residual
    ok (failed,t,h,s)

theorem RecordHost.record_after_step (b : RecordHost host m live word entry place flag record row)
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
    {a : eval.query.astep.AResult} {D : ARep} {sr : List Place}
    (meaning : RepRep nodes h a.rep D)
    (reads : List.Forall₂ (PlaceRep nodes h) a.reads.val sr)
    (step : StepHyp w π D sr)
    (enough : 3 * (held W h + a.reads.val.length + 18 + L) ≤ bound)
    (space : 6 * (held W h + a.reads.val.length + givenRules C + ruleLen C +
      elementRules C (a.reads.val.length + ruleLen C) + 1) ≤ bound)
    (ways : IdSet) :
    recordAfterStep (RoundBuffer.Blanket host) W h id pi a ways state ⦃ r =>
      ReadEnded m live prior
        (recordAfterStep Lemma_irEvalQueryWorldRoundBuffer W h id pi a ways ()) r ⦄ := by
  have limit : D.size ≤ bound := by
    have := repRep_size meaning
    unfold held at enough
    omega
  have few : ps.length + sr.length ≤ bound := by
    have := A.known.core.table.1.length_eq
    have := reads.length_eq
    unfold held at enough
    omega
  unfold ReadEnded recordAfterStep
  refine spec_bind (b.checked_rule_inputs here paid A layout meaning reads limit few) ?_
  rintro ⟨result,t,s⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨rep,cp,copy⟩ := spec_imp_exists (rep_copy_spec meaning (by have := layout.room; omega))
  obtain ⟨empty,ns,ids⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨⟨out,t',dst,⟨⟩⟩,call,post⟩ := spec_imp_exists
    (insert_ids_spec A (qs := alloc.vec.Vec.deref a.reads)
      (by simpa [alloc.vec.Vec.deref] using reads) (PlacesOf.empty ids))
  simp only [inputs_eq _ _ cp ns,call,uncurry,bind_ok] at same ⊢
  cases out with
  | Err err =>
    simp only [bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    simp only [bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain ⟨qs,n,move,known,readSet⟩ := post
    dsimp only at move known readSet
    obtain ⟨⟨-,cap⟩,len⟩ := (eval_query_world_World_insert_ids caps
      (alloc.vec.Vec.deref a.reads) empty).out call
    have size := cap.size
    have init := eval_query_table_IdSet_new
    rw [ns,post_ok] at init
    simp only [deref_val,init,List.length_nil,Nat.zero_add] at len size
    have cost := elementRules_mono (C := C) (Nat.add_le_add_right len (ruleLen C))
    refine WorldEnded.after_writes ax paid ?_
    exact b.supply_record strict rows slots pairs fresh pairBytes outcomes bytesOf program supply
      hrep hδ active pass hS (A.next move known) fit layout items bytes
      (budget.move A.known.core move) (fun hc => (previous hc).move move) cap.caps seen B hC hm
      step meaning ⟨D,copy,ARep.Same.refl _⟩ (readSet.congr fun σ => by simp)
      (T := fun _ => False) (F := fun _ => False) ⟨ThunksOf.empty ids,PlacesOf.empty ids⟩
      (by omega) (by omega) ways

end Lemma.Ir.Execution
