module
public import Proofs.Query.SizeCompute
public import Proofs.Query.AssembleChecked
public import Proofs.Query.BodyRulesChecked
public import Proofs.Query.KeyRulesChecked
public import Proofs.Query.ElementRulesChecked
public import Proofs.Query.PickRulesChecked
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

/-- After the supplied-value rule, each rule works on the previous rule's
world, returning the new record only after the final size check. -/
def finishRules (buf : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (pi : outcome.Place) (rep : eval.query.table.Rep)
    (el : Elems) (reads ways : IdSet) (global : Bool) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let (r,t1,g1,a1,d1,s1) ← W.element_rules buf.ProjectionBufferInst.RunBufferInst
    buf.ProjectionBufferInst.tableIndexBufferInst h pi rep reads state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r,t2,g2,a2,d2,s2) ← t1.pick_rules buf.ProjectionBufferInst.RunBufferInst
      buf.ProjectionBufferInst.tableIndexBufferInst g1 pi a1 d1 s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r,t3,g3,a3,d3,el3,s3) ← t2.body_rules buf.ProjectionBufferInst.RunBufferInst.ReadBufferInst.RecordBufferInst
        buf.ProjectionBufferInst.tableIndexBufferInst buf.steps_listsMapBufferInst g2 pi a2 d2 el s2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r,t4,g4,d4,s4) ← t3.key_rules buf.ProjectionBufferInst.RunBufferInst
          buf.ProjectionBufferInst.cellsFrameBufferInst buf.plantypingSlotSelfUsizeInst
          buf.plantypingSlotSelfPairUsizeOptionPlaceInst g3 pi d3 s3
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r ← t4.room g4
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            assembleRecord buf t4 g4 id pi a3 el3 d4 ways global s4
          | core.ops.control_flow.ControlFlow.Break residual =>
            let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              eval.query.table.Record (core.convert.FromSame Halt) residual
            ok (failed,t4,g4,s4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.table.Record (core.convert.FromSame Halt) residual
          ok (failed,t4,g4,s4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          eval.query.table.Record (core.convert.FromSame Halt) residual
        ok (failed,t3,g3,s3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.table.Record (core.convert.FromSame Halt) residual
      ok (failed,t2,g2,s2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.table.Record (core.convert.FromSame Halt) residual
    ok (failed,t1,g1,s1)

set_option maxHeartbeats 4800000 in
theorem RecordHost.finish_rules (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    {pair : Usize} (pairs : SlotsAt (Usize × Option outcome.Place) host m live pair)
    (fresh : FreshHost outcome.Place host m live place)
    (pairBytes : bound * pair.val < 2 ^ (m.bits - 1))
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
    (step : StepHyp w π D sr) (meaning : RepOf nodes h rep (givenRep w π D))
    {reads : IdSet} (hr : PlacesOf ps reads (· ∈ sr))
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 6 * (held W h + ruleLen C + elementRules C (reads.items.val.length + ruleLen C) + 1) ≤ bound)
    (ways : IdSet) (global : Bool) :
    finishRules (RoundBuffer.Blanket host) W h id pi rep el reads ways global state ⦃ r =>
      ReadEnded m live prior
        (finishRules Lemma_irEvalQueryWorldRoundBuffer W h id pi rep el reads ways global ()) r ⦄ := by
  unfold ReadEnded finishRules
  have length : ruleLen C = 7 * C.elems + keyRules C + 10 := rfl
  have small : h.cells.val.length ≤ held W h := by unfold held; omega
  obtain ⟨B1,rep1,-⟩ := show RepOf _ _ _ _ from meaning
  refine spec_bind (b.element_rules fresh here paid hS A fit layout budget
    previous caps rep1 hr (by omega) (by omega)) ?_
  rintro ⟨r1,t1,g1,a1,d1,s1⟩ ⟨xs1,ax1,answer1⟩
  dsimp only at answer1 ⊢
  rcases answer1 with ⟨live1,pass1,same1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax1 stop rfl
  obtain ⟨⟨out,t,g,a,d,⟨⟩⟩,call1,eq1,post1⟩ := spec_imp_exists
    (element_rules_spec hS A fit meaning hr)
  rw [call1,bind_ok] at same1
  cases ok_injective same1
  dsimp only at eq1 post1
  subst g1
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax1 live1 pass1 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps1,n1,move1,known1,meaning1,hr1,u1,u2⟩ := post1
  obtain ⟨⟨-,cap1⟩,len1⟩ := (eval_query_world_World_element_rules caps pi rep reads).out call1
  have cost1 := cap1.size
  dsimp only at cost1 len1
  have caps1 := cap1.caps
  have A1 := A.next move1 known1
  have budget1 := budget.move A.known.core move1
  have previous1 := fun hc => (previous hc).move move1
  refine WorldEnded.after_writes ax1 paid ?_
  obtain ⟨B2,rep2,-⟩ := show RepOf _ _ _ _ from meaning1
  refine spec_bind (b.pick_rules fresh live1 pass1 hS A1 fit layout budget1
    previous1 caps1 rep2 hr1 (by omega) (by omega)) ?_
  rintro ⟨r2,t2,g2,a2,d2,s2⟩ ⟨xs2,ax2,answer2⟩
  dsimp only at answer2 ⊢
  rcases answer2 with ⟨live2,pass2,same2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ax2 stop rfl
  obtain ⟨⟨out,t,g,a,d,⟨⟩⟩,call2,eq2,post2⟩ := spec_imp_exists
    (pick_rules_spec hS A1 fit meaning1 hr1)
  rw [call2,bind_ok] at same2
  cases ok_injective same2
  dsimp only at eq2 post2
  subst g2
  simp only [call2,uncurry,bind_ok]
  cases r2 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax2 live2 pass2 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps2,n2,move2,known2,meaning2,hr2,u3,u4⟩ := post2
  obtain ⟨⟨-,cap2⟩,len2⟩ := (eval_query_world_World_pick_rules caps1 pi a1 d1).out call2
  have cost2 := cap2.size
  dsimp only at cost2 len2
  have caps2 := cap2.caps
  have A2 := A1.next move2 known2
  have budget2 := budget1.move A1.known.core move2
  have previous2 := fun hc => (previous1 hc).move move2
  refine WorldEnded.after_writes ax2 pass1 ?_
  obtain ⟨B3,rep3,-⟩ := show RepOf _ _ _ _ from meaning2
  have elements := hel.mono (heapExtends_refl _) (move1.step.places.trans move2.step.places)
  refine spec_bind (b.body_rules rows live2 pass2 hS A2 layout items budget2 caps2
    (by omega) (by omega) rep3 hr2 elements.1) ?_
  rintro ⟨r3,t3,g3,a3,d3,el3,s3⟩ ⟨xs3,ax3,answer3⟩
  dsimp only at answer3 ⊢
  rcases answer3 with ⟨live3,pass3,same3⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass2 ax3 stop rfl
  obtain ⟨⟨out,t,g,a,d,e,⟨⟩⟩,call3,post3⟩ := spec_imp_exists
    (body_rules_spec hS A2 fit meaning2 hr2 elements)
  rw [call3,bind_ok] at same3
  cases ok_injective same3
  simp only [call3,uncurry,bind_ok]
  cases r3 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax3 live3 pass3 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps3,n3,move3,known3,fit3,meaning3,hr3,elOut,u5,u6⟩ := post3
  dsimp only at move3 known3 hr3
  obtain ⟨⟨-,cap3⟩,len3⟩ := (eval_query_world_World_body_rules caps2 pi a2 d2 el).out call3
  have cost3 := cap3.size
  dsimp only at cost3 len3
  have caps3 := cap3.caps
  have A3 := A2.next move3 known3
  have budget3 := budget2.move A2.known.core move3
  have previous3 := fun hc => (previous2 hc).move move3
  refine WorldEnded.after_writes ax3 pass2 ?_
  refine spec_bind (b.key_rules strict pairs fresh live3 pass3 hS A3 fit3 layout items pairBytes
    budget3 caps3 hr3 (by omega)) ?_
  rintro ⟨r4,t4,g4,d4,s4⟩ ⟨xs4,ax4,answer4⟩
  dsimp only at answer4 ⊢
  rcases answer4 with ⟨live4,pass4,same4⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass3 ax4 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call4,post4⟩ := spec_imp_exists
    (key_rules_spec hS A3 fit3 hr3)
  rw [call4,bind_ok] at same4
  cases ok_injective same4
  simp only [call4,uncurry,bind_ok]
  cases r4 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax4 live4 pass4 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps4,n4,move4,known4,hr4,u7,u8⟩ := post4
  dsimp only at move4 known4 hr4
  obtain ⟨⟨-,cap4⟩,len4⟩ := (eval_query_world_World_key_rules caps3 pi d3).out call4
  have cost4 := cap4.size
  dsimp only at cost4 len4
  have caps4 := cap4.caps
  have A4 := A3.next move4 known4
  have budget4 := budget3.move A3.known.core move4
  have previous4 := fun hc => (previous3 hc).move move4
  refine WorldEnded.after_writes ax4 pass3 ?_
  obtain ⟨test,roomCall,room⟩ := spec_imp_exists (world_room_spec known4.core)
  simp only [roomCall,bind_ok]
  cases test with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using live4)
      (by simpa using pass4) rfl
  | Ok _ =>
  simp only [bind_ok]
  have uses : UsesL w R π := ⟨u1,u2,u3,u4,u5,u6,u7,u8⟩
  have hex := compute_rep_exact hS A.good step uses known4.table
  have limit : RepCap C g4.cells.val a3 := by
    unfold RepCap
    rw [hC.lists, ← hC.len, ← hC.insts]
    exact exact_caps hS.fam seen B known4.wf hm hex (meaning3.mono move4.step.heap)
  have readSet : PlacesOf ps4 d4 (· ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++
      Record.keyReads w R π) :=
    hr4.congr fun σ => by simp only [List.mem_append, or_assoc]
  have cost := elementRules_mono (C := C)
    (show d4.items.val.length ≤ reads.items.val.length + ruleLen C by omega)
  exact b.assemble strict rows slots live4 pass4 hS A4 room.1 layout items bytes budget4 previous4
    caps4 (meaning3.mono move4.step.heap) hex limit readSet
    (fun ρ hρ => stepReads_may hS A.good step uses hρ) u4
    (elOut.mono move4.step.heap move4.step.places) (by omega) ways global

end Lemma.Ir.Execution
