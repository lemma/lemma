module
public import Proofs.Query.RuleElements
public import Proofs.Query.ListElementsChecked
public import Proofs.Query.PassElementsChecked
public import Proofs.Query.MemberElementsChecked
public import Proofs.Query.PickedElementsChecked
public import Proofs.Query.EndVisitChecked
public import Proofs.Query.FindVisitChecked
public import Proofs.Query.LateTraversalChecked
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

set_option maxHeartbeats 4500000 in
theorem RecordHost.elements (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 0) (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {rep : eval.query.table.Rep} {D : ARep} (hD : RepRep nodes h rep D)
    (limit : RepCap C h.cells.val rep)
    {reads : IdSet} {rd : List Place} (hr : PlacesOf ps reads (· ∈ rd))
    (hrd : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    (hpick : ¬ w.cut → ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame,l⟩ →
      ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame,l⟩).elems → Late.ARec.Rep w ⟨Ψ,e⟩ (R ⟨Ψ,e⟩))
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 6 * (held W h + elementRules C reads.items.val.length + 1) ≤ bound) :
    W.elements (ProjectionBuffer.Blanket host) (steps_lists.MapBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) h pi rep reads el state ⦃ r =>
      ElementCheck m live prior
        (W.elements Lemma_irEvalQueryWorldProjectionBuffer Lemma_irEvalSteps_listsMapBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h pi rep reads el ()) r ⦄ := by
  unfold ElementCheck eval.query.world.World.elements
  unfold elementRules at space
  refine spec_bind (b.merge.add_list_elements rows b.width layout.room layout.cells items here paid
    A.known.wf hel.1 hD limit (by unfold held at space; omega)) ?_
  rintro ⟨r1,g1,d1,s1⟩ ⟨xs1,ax1,answer1⟩
  dsimp only at answer1 ⊢
  rcases answer1 with ⟨live1,pass1,same1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax1 stop rfl
  obtain ⟨⟨out,g,d,⟨⟩⟩,call1,post1⟩ := spec_imp_exists (add_list_elements_spec A.known.wf hD hel.1)
  rw [call1,bind_ok] at same1
  cases ok_injective same1
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax1 live1 pass1 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨hext,hwf1,hsm1,hfits,hfam,hels⟩ := post1
  dsimp only at hext hwf1 hsm1 hfits hfam hels
  obtain ⟨M1,A1⟩ := A.grow hext hwf1 (hsm1 A.known.core.small)
  have fit1 := hfits 1024 (by omega) (fit.mono (by omega))
  have hel1 : ElemsOf nodes g1 ps d1 (fun t => T t ∨ t ∈ elemsOfVals (listsOf D)) F :=
    ⟨hels,hfam ▸ hel.2⟩
  have grow := ((eval_query_world_add_list_elements h rep el limit).out call1).2.size
  dsimp only at grow
  have cost1 : held W g1 ≤ held W h + C.lists * (2 * C.len) := by unfold held; omega
  have caps1 := caps.mono hext.1
  have budget1 := budget.move A.known.core M1
  refine WorldEnded.after_writes ax1 paid ?_
  refine spec_bind (b.pass_elements live1 pass1 hS A1 fit1 layout budget1 caps1 hr hrd
    hel1 (by omega)) ?_
  rintro ⟨r2,t2,g2,d2,s2⟩ ⟨xs2,ax2,answer2⟩
  dsimp only at answer2 ⊢
  rcases answer2 with ⟨live2,pass2,same2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ax2 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call2,eq2,post2⟩ := spec_imp_exists
    (pass_elements_spec hS A1 fit1 hr hrd hel1)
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
  obtain ⟨ps2,n2,M2,K2,hel2,-⟩ := post2
  have cap2 := ((eval_query_world_World_pass_elements caps1 pi reads d1).out call2).2
  have cost2 := cap2.size
  dsimp only at cost2
  have caps2 := cap2.caps
  have gsmall : g1.cells.val.length ≤ held t2 g1 := by unfold held; omega
  have A2 := A1.next M2 K2
  have budget2 := budget1.move A1.known.core M2
  refine WorldEnded.after_writes ax2 pass1 ?_
  obtain ⟨check,test,room2⟩ := spec_imp_exists (world_room_spec K2.core)
  simp only [test,bind_ok]
  cases check with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using live2)
      (by simpa using pass2) rfl
  | Ok _ =>
  simp only [bind_ok]
  refine spec_bind (b.member_elements strict live2 pass2 hS A2 layout items budget2 caps2 (hr.mono M2.step.places) hrd
    hel2 (by omega)) ?_
  rintro ⟨r3,t3,g3,d3,s3⟩ ⟨xs3,ax3,answer3⟩
  dsimp only at answer3 ⊢
  rcases answer3 with ⟨live3,pass3,same3⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass2 ax3 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call3,post3⟩ := spec_imp_exists
    (member_elements_spec hS A2 (room2.1.mono (by omega)) (hr.mono M2.step.places) hrd hel2)
  rw [call3,bind_ok] at same3
  cases ok_injective same3
  simp only [call3,uncurry,bind_ok]
  cases r3 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax3 live3 pass3 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps3,n3,M3,K3,fit3,hel3,-⟩ := post3
  dsimp only at M3 K3 hel3
  have cap3 := ((eval_query_world_World_member_elements caps2 pi reads d2).out call3).2
  have cost3 := cap3.size
  dsimp only at cost3
  have caps3 := cap3.caps
  have A3 := A2.next M3 K3
  have budget3 := budget2.move A2.known.core M3
  refine WorldEnded.after_writes ax3 pass2 ?_
  refine spec_bind (b.picked_elements live3 pass3 hS A3 (fit3.mono (by omega)) layout budget3 caps3
    hel3 (by omega)) ?_
  rintro ⟨r4,t4,g4,d4,s4⟩ ⟨xs4,ax4,answer4⟩
  dsimp only at answer4 ⊢
  rcases answer4 with ⟨live4,pass4,same4⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass3 ax4 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call4,eq4,post4⟩ := spec_imp_exists
    (picked_elements_spec hS A3 (fit3.mono (by omega)) hpick hel3)
  rw [call4,bind_ok] at same4
  cases ok_injective same4
  dsimp only at eq4 post4
  subst g4
  simp only [call4,uncurry,bind_ok]
  cases r4 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax4 live4 pass4 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps4,n4,M4,K4,hel4⟩ := post4
  have cap4 := ((eval_query_world_World_picked_elements caps3 pi d3).out call4).2
  have cost4 := cap4.size
  dsimp only at cost4
  have caps4 := cap4.caps
  have A4 := A3.next M4 K4
  have budget4 := budget3.move A3.known.core M4
  refine WorldEnded.after_writes ax4 pass3 ?_
  obtain ⟨check,test,room4⟩ := spec_imp_exists (world_room_spec K4.core)
  simp only [test,bind_ok]
  cases check with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using live4)
      (by simpa using pass4) rfl
  | Ok _ =>
  simp only [bind_ok]
  refine spec_bind (b.end_elements rows live4 pass4 hS A4 (room4.1.mono (by omega)) layout items budget4 caps4
    hel4 (by omega)) ?_
  rintro ⟨r5,t5,g5,d5,s5⟩ ⟨xs5,ax5,answer5⟩
  dsimp only at answer5 ⊢
  rcases answer5 with ⟨live5,pass5,same5⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass4 ax5 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call5,post5⟩ := spec_imp_exists
    (end_elements_spec hS A4 (room4.1.mono (by omega)) hel4)
  rw [call5,bind_ok] at same5
  cases ok_injective same5
  simp only [call5,uncurry,bind_ok]
  cases r5 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax5 live5 pass5 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps5,n5,M5,K5,fit5,hel5,-⟩ := post5
  dsimp only at M5 K5 hel5
  have cap5 := ((eval_query_world_World_end_elements caps4 pi d4).out call5).2
  have cost5 := cap5.size
  dsimp only at cost5
  have caps5 := cap5.caps
  have A5 := A4.next M5 K5
  have budget5 := budget4.move A4.known.core M5
  refine WorldEnded.after_writes ax5 pass4 ?_
  refine spec_bind (b.find_elements rows slots live5 pass5 hS A5 fit5 layout items bytes budget5 caps5
    hel5 (by omega)) ?_
  rintro ⟨r6,t6,g6,d6,s6⟩ ⟨xs6,ax6,answer6⟩
  dsimp only at answer6 ⊢
  rcases answer6 with ⟨live6,pass6,same6⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass5 ax6 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call6,post6⟩ := spec_imp_exists
    (find_elements_spec hS A5 fit5 hel5)
  rw [call6,bind_ok] at same6
  cases ok_injective same6
  simp only [call6,uncurry,bind_ok]
  cases r6 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax6 live6 pass6 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps6,n6,M6,K6,fit6,hel6,-⟩ := post6
  dsimp only at M6 K6 hel6
  have cap6 := ((eval_query_world_World_find_elements caps5 pi d5).out call6).2
  have cost6 := cap6.size
  dsimp only at cost6
  have caps6 := cap6.caps
  have A6 := A5.next M6 K6
  have budget6 := budget5.move A5.known.core M6
  refine WorldEnded.after_writes ax6 pass5 ?_
  obtain ⟨check,test,room6⟩ := spec_imp_exists (world_room_spec K6.core)
  simp only [test,bind_ok]
  cases check with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using live6)
      (by simpa using pass6) rfl
  | Ok _ =>
  simp only [bind_ok]
  have total := ((((M1.trans M2).trans M3).trans M4).trans M5).trans M6
  exact b.late_sources strict live6 pass6 hS A6 layout items budget6 (room6.1.mono (by omega))
    (fun cut => (previous cut).move total) caps6 hel6 (by
      have small : g6.cells.val.length ≤ held t6 g6 := by unfold held; omega
      omega)

end Lemma.Ir.Execution
