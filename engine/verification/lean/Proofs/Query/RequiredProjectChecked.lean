module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredMember

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


open Classical
variable {z : Sizes}

set_option maxHeartbeats 4500000 in
theorem RequiredHost.project_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    (T : St (some z) nodes c dp S ms W heap ps)
    {frame e l : Usize} {Φ : Frame} {x : Expr} {ln : Nat} {ds : Finset Nat} {ty : Ty}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes e.val x) (hl : NatRep l ln)
    (hg : Gd c dp ⟨Φ, .project x ln ds ty⟩) (hm : z.G ⟨Φ, .project x ln ds ty⟩) (hs : Sorted Φ)
    (hw : ∀ σ, NG c dp ⟨Φ, .project x ln ds ty⟩ σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place}
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    (records : OperandCalls host m live bound nodes c dp z W heap ps)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_project_set (RequiredBuffer.Blanket host) W heap ⟨frame,e⟩ l wanted state ⦃
      RuleEnded m live prior
        (ms.try_project_set Lemma_irEvalQueryMachineRequiredBuffer W heap ⟨frame,e⟩ l wanted ()) ⦄ := by
  have hop : NG c dp ⟨Φ, .project x ln ds ty⟩ ⟨Φ, x⟩ :=
    ng_of T.world hg hs .operand fun _ _ _ _ _ h => by cases h; rfl
  have hq : PlaceRep nodes heap { frame, expr := e } ⟨Φ, x⟩ := ⟨hΦ, hx⟩
  have room := b.layout.room
  unfold RuleEnded Requireds.try_project_set
  obtain ⟨xs,ax,ms1,s1,ans⟩ := b.read_key T hq (hw _ hop) places cells active pass
  rcases ans with ⟨r,checked,direct,here,paid,T1,hs1,got⟩ | ⟨reason,checked,stop⟩
  case inr =>
    simp only [checked,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped pass ax stop rfl
  simp only [checked,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax pass ?_
  cases r
  case Err h =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  case Ok k1 =>
  obtain ⟨hk1,-⟩ := got
  simp only [bind_ok]
  obtain ⟨⟨⟨w,hSt,hc,hW,hC,hsz⟩,hwf⟩,hM⟩ := T1
  obtain ⟨R,hG⟩ := hsz z rfl
  have hmo := needs_made (c := c) hSt.fam R.table (by rw [hSt.ctx]) (hG _ hm) .operand
  obtain ⟨⟨r,W2,heap2,s2⟩,run,⟨xs2,ax2,ans2⟩,budget⟩ :=
    spec_imp_exists (records hSt hc hC R hq hmo here paid)
  dsimp only at ans2 budget
  rcases ans2 with ⟨here2,paid2,call2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [run,uncurry,bind_ok,spec_ok]
    exact .stopped paid ax2 stop rfl
  have hr := (post_spec (record_sz hSt hc hrep hδ hZ hW hC hwf hsz hq
    ((WState.good hSt hC hc _).mpr hop.good) (fun u eq => by cases eq; exact hmo))).out call2
  simp only [direct_record,call2,run,uncurry,bind_ok]
  refine WorldEnded.after_writes ax2 paid ?_
  cases r
  case Err h =>
    simp only [bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  case Ok rc =>
  have size := budget rc rfl
  unfold Lemma.Size.held at size
  dsimp only at hr
  obtain ⟨w2, ps2, a, hSt2, hN2, hW2, hC2, hst2, hd, hrc, hex, -, hsz2⟩ := hr
  have hc2 : w2.cut ↔ dp.isSome = true := by
    refine ⟨fun h => hc.mp ?_,fun h => hN2.2.1 (hc.mpr h)⟩
    by_contra no
    rw [hN2.1 no] at h
    exact no h
  have T2 : St (some z) nodes c dp S ms1 W2 heap2 ps2 :=
    ⟨⟨⟨w2, hSt2, hc2, hW2, hC2, hsz2⟩, hst2.wf⟩, hM.world hst2.heap hst2.places hW2.table.2.1⟩
  have hs2 : Stp nodes ms W heap ps ms1 W2 heap2 ps2 := hs1.trans ⟨hst2, .refl _⟩
  have len := hW2.table.1.length_eq
  obtain ⟨xsI,bill,mid,answer⟩ := b.records.merge.instances_run b.records.width (bound := bound)
    (by omega) hrc.1 (by omega) here2 paid2
  have axI := bill.layout b.layout.cells b.layout.start
  rcases answer with ⟨js,runI,hereI,paidI,callI⟩ | ⟨reason,runI,stop⟩
  case inr =>
    simp only [runI,uncurry,bind_ok,query.astep.lists.allocated,
      from_halt,spec_ok]
    exact .stopped paid2 axI stop rfl
  obtain ⟨js',run',hjs,hjslen⟩ := spec_imp_exists (WorldEnsure.insts_of_spec hrc.1)
  have read := direct_copy_result (call := eval.query.world.try_insts_of
    (Lemma_irPlanTypingSlot _) heap2 rc.rep ()) run'
  rw [callI] at read
  cases ok_injective read
  simp only [runI,callI,uncurry,bind_ok,query.astep.lists.allocated]
  refine WorldEnded.after_writes axI paid2 ?_
  have hR : ∀ J, J ∈ a.rep.parts.insts ↔ Rc c dp ⟨Φ, x⟩ J := fun J =>
    (hex.insts J).symm.trans (done_insts hSt2 hc2 hC2 hd J)
  have hneeds : ∀ σ, Needs c (Rc c dp) ⟨Φ, .project x ln ds ty⟩ σ → NG c dp ⟨Φ, .project x ln ds ty⟩ σ := by
    intro σ hn
    refine needs_ng hSt2 hc2 hC2 hg hs (needs_map (fun Φ' e' l' ds' ty' j h hj => ?_) hn) hn
    cases h
    exact (done_insts hSt2 hc2 hC2 hd j).mpr hj
  have members := member_places_spec T2.world (js := alloc.vec.Vec.deref js)
    (by simpa [alloc.vec.Vec.deref] using hjs) hl
  obtain ⟨xs3,ax3,heap3,s3,ans3⟩ := WorldEnded.outcome
    (b.member_places_run runtime items T2.world (js := alloc.vec.Vec.deref js)
      (by simpa [alloc.vec.Vec.deref] using hjs) hl (by rw [deref_val]; omega) hereI paidI) members
  rcases ans3 with ⟨r,run3,call3,here3,paid3,hr3⟩ | ⟨reason,run3,stop⟩
  case inr =>
    simp only [run3,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paidI ax3 stop rfl
  simp only [run3,call3,uncurry,bind_ok]
  refine WorldEnded.after_writes ax3 paidI ?_
  obtain ⟨-,few,grew⟩ := (Lemma.Size.eval_query_machine_member_places _ heap2 _ _).out call3
  dsimp only at few grew
  have grow := grew.size
  rw [deref_val] at grow
  cases r
  case Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here3) (by simpa using paid3) rfl
  case Ok qs =>
  dsimp only at hr3
  have qlen : qs.val.length ≤ js.val.length := by simpa [Lemma.Size.OnOk,deref_val] using few
  obtain ⟨hext3, hwf3, hsm3, ρs, hρ, hmem⟩ := hr3
  obtain ⟨T3, hs3⟩ := T2.grow hext3 hwf3 hsm3
  have hs3 := hs2.trans hs3
  simp only [bind_ok]
  have hmem' : ∀ σ, σ ∈ ρs ↔ ∃ J, Rc c dp ⟨Φ, x⟩ J ∧ MemberAt c.prog ln J σ := fun σ => by
    rw [hmem σ]
    exact exists_congr fun J => and_congr_left fun _ => hR J
  have hmn : ∀ σ ∈ ρs, Needs c (Rc c dp) ⟨Φ, .project x ln ds ty⟩ σ := fun σ h => by
    obtain ⟨J, hJ, D, m, hD, hm, rfl⟩ := (hmem' σ).mp h
    exact .member hJ hD hm
  obtain ⟨status,test,-⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap3.cells))
  simp only [test,bind_ok]
  cases status
  case Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here3) (by simpa using paid3) rfl
  case Ok u =>
  simp only [bind_ok]
  have hroom3 : 2 * heap3.cells.val.length + 2 ≤ Usize.max := by omega
  have hw3 : ∀ σ ∈ ρs, Wait ms1 ps2 σ → AtRow σ := fun σ h h' =>
    hw σ (hneeds σ (hmn σ h)) ((hs3.wait T σ).mp h')
  have list : List.Forall₂ (PlaceRep nodes heap3) (alloc.vec.Vec.deref qs).val ρs := by
    simpa [alloc.vec.Vec.deref] using hρ
  obtain ⟨xs4,ax4,ms4,W4,s4,ans4⟩ := WorldEnded.outcome_pair
    (b.lacking T3 list hw3 (by omega) (by omega) (by rw [deref_val]; omega) here3 paid3)
    (lacking_spec T3 hroom3 list hw3)
  rcases ans4 with ⟨r,run4,call4,here4,paid4,hr4⟩ | ⟨reason,run4,stop⟩
  case inr =>
    simp only [run4,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid3 ax4 stop rfl
  simp only [run4,call4,uncurry,bind_ok]
  refine WorldEnded.after_writes ax4 paid3 ?_
  cases r
  case Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here4) (by simpa using paid4) rfl
  case Ok out =>
  dsimp only at hr4
  obtain ⟨ps4,T4,hs4,-⟩ := hr4
  have eq : W4 = W2 := ((Lemma.Size.lacking_read _ _ _).out call4).2
  have len4 := T4.world.table.1.length_eq
  rw [eq] at len4
  simp only [bind_ok]
  rw [show alloc.vec.Vec.is_empty out = ok (decide (out.length = 0)) from rfl,bind_ok,bind_ok]
  by_cases ho : out.val = []
  case neg =>
    have hb : decide (out.length = 0) = false := by simp [alloc.vec.Vec.length,ho]
    obtain ⟨q,l',ho'⟩ := List.exists_cons_of_ne_nil ho
    have hq0 : out.val[(0#usize : Usize).val]? = some q := by simp [ho']
    simp only [hb,Bool.false_eq_true,↓reduceIte,vec_index_ok hq0,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here4) (by simpa using paid4) rfl
  have hb : decide (out.length = 0) = true := by simp [alloc.vec.Vec.length,ho]
  simp only [hb,↓reduceIte]
  have wait4 : ∀ σ ∈ ρs, Wait ms4 ps4 σ → AtRow σ := fun σ h h' => hw3 σ h ((hs4.wait T3 σ).mp h')
  obtain ⟨xs5,ax5,ms5,W5,s5,ans5⟩ := WorldEnded.outcome_pair
    (b.inter_of T4 list wait4 (by omega) (by omega) here4 paid4)
    (inter_of_spec T4 hroom3 list wait4)
  rcases ans5 with ⟨r,run5,call5,here5,paid5,hr5⟩ | ⟨reason,run5,stop⟩
  case inr =>
    simp only [run5,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid4 ax5 stop rfl
  simp only [run5,call5,uncurry,bind_ok]
  refine WorldEnded.after_writes ax5 paid4 ?_
  cases r
  case Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here5) (by simpa using paid5) rfl
  case Ok k2 =>
  dsimp only at hr5
  obtain ⟨ps5,T5,hs5,hk2,-⟩ := hr5
  rw [(hs3.trans hs4).requireds.mode] at hk2
  obtain ⟨xs6,bill6,s6,ans6⟩ := b.records.merge.required_union b.records.width
    (Tracks.mono (heapExtends_trans hst2.heap hext3) hk1) hk2 (by omega) room here5 paid5
  have ax6 := bill6.layout b.layout.cells b.layout.start
  rcases ans6 with ⟨dst,run6,here6,paid6,call6⟩ | ⟨reason,run6,stop⟩
  · simp only [run6,call6,uncurry,bind_ok,spec_ok]
    exact .granted ax6 here6 paid6 rfl
  · simp only [run6,uncurry,bind_ok,spec_ok]
    exact .stopped paid5 ax6 stop rfl

end Lemma.Ir.Execution
