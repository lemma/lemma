module
public import Proofs.Query.GlobalVisitChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

open Globals

theorem VisitEnded.run {α β : Type}
    {direct : Result (core.result.Result α Halt × eval.query.world.World × eval.heap.Heap × β × Unit)}
    {r : core.result.Result α Halt} {v : β}
    (result : VisitEnded m live prior direct (r,W,heap,v,state)) :
    ∃ writes, Addressable m.bits writes ∧
      (live state (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ direct = ok (r,W,heap,v,()) ∨
       ∃ reason, r = .Err (.Stop reason) ∧ GrowthStop m (prior ++ writes) reason) := by
  obtain ⟨xs,ax,run⟩ := result
  refine ⟨xs,ax,?_⟩
  rcases run with ⟨active,pass,same⟩ | ⟨reason,eq,stop,_⟩
  · obtain ⟨⟨r1,t,g,dst,⟨⟩⟩,call,last⟩ := (bind_eq_ok ..).mp same
    cases ok_injective last
    exact .inl ⟨active,pass,call⟩
  · exact .inr ⟨reason,eq,stop⟩

/-- Site sizes, applications and member rows run consecutively in the same
    world. Each completed scan supplies the state and space for the next. -/
theorem WalkHost.global_children (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {i : Usize} (hI : InstanceRep nodes heap i.val I)
    {d l : Nat} {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    {mine : IdSet} (hm : PlacesOf ps mine fun _ => False)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (budget : ReadBudget W ps R bound) (layout : WalkLayout m place flag record slot stride pair way bound)
    (space : held W heap + globalChildren C units.val.length ≤ bound) :
    W.try_global_children (RoundBuffer.Blanket host) heap i units leads mine state ⦃ r =>
      VisitEnded m live prior (W.try_global_children Lemma_irEvalQueryWorldRoundBuffer
        heap i units leads mine ()) r ⦄ := by
  have big := usize_big
  unfold globalChildren at space
  obtain ⟨D,hD⟩ : ∃ D, c.prog.definitions[I.definition]? = some D := by
    have hlt := site_def_lt hS.planned.toAccepted
      (Walk.ainst_site (planned_of hS) hS.intake hi)
    exact ⟨_,List.getElem?_eq_getElem hlt⟩
  obtain ⟨r0,room,h0⟩ := spec_imp_exists (world_room_spec A.known.core)
  unfold VisitEnded eval.query.world.World.try_global_children
  simp only [room,bind_ok]
  cases r0 with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  obtain ⟨sd,get,hsd⟩ := spec_imp_exists (gv_instance_definition hI)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,get]
  refine spec_bind (b.records.site_sizes b.runtime here paid hS hrep A hw (sd := sd)
    hI hu hm layout.arrays layout.items 0#usize (by simp; omega)) ?_
  rintro ⟨res1,w1,h1,s1,u1⟩ end1
  obtain ⟨xs,ax,answer⟩ := end1.run
  rcases answer with ⟨live1,pass1,run1⟩ | ⟨reason,rfl,stop⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  change W.site_sizes Lemma_irEvalQueryWorldRoundBuffer heap i sd units mine () = _ at run1
  simp only [run1,uncurry,bind_ok]
  cases res1 with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted ax live1 pass1 rfl
  | Ok _ =>
  refine WorldEnded.after_writes ax paid ?_
  have step1 := site_sizes_spec hS hrep A hI hsd.1 hu hm
  rw [run1,spec_ok] at step1
  obtain ⟨ps1,n1,M1,K1,own⟩ := step1
  dsimp only at M1 K1 own
  have A1 := A.next M1 K1
  have cap1 := (post_iff.mp (eval_query_world_World_site_sizes hw i sd units mine) _ run1).1.2
  have g1 : held w1 h1 ≤ held W heap + units.val.length * 2 := cap1.size
  have init := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u2,⟨empty,new,live2,pass2,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width live1 pass1
  case inr =>
    simp only [new,uncurry,bind_ok,query.astep.lists.allocated,from_halt,spec_ok]
    exact WorldEnded.stopped pass1 init stop rfl
  refine WorldEnded.after_writes init pass1 ?_
  have fresh := idSet_new_spec
  rw [direct,spec_ok] at fresh
  simp only [new,direct_new_ids,direct,uncurry,bind_ok,query.astep.lists.allocated]
  let src : eval.query.world.Reached := ⟨i,empty⟩
  have hi1 := heapExtends_instance M1.step.heap hI
  refine spec_bind (b.app_scan live2 pass2 hS hrep A1 hnl hi (s := src) hi1 (PlacesOf.empty fresh)
    hsd.1 hL cap1.caps (budget.move A.known.core M1) layout (by omega)) ?_
  rintro ⟨res2,w2,h2,apps,u3⟩ end2
  obtain ⟨ys,ay,answer⟩ := end2.run
  rcases answer with ⟨live3,pass3,run2⟩ | ⟨reason,rfl,stop⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass2 ay stop rfl
  simp only [src] at run2
  simp only [run2,uncurry,bind_ok]
  cases res2 with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted ay live3 pass3 rfl
  | Ok _ =>
  refine WorldEnded.after_writes ay pass2 ?_
  have step2 := global_apps_spec hS hrep A1 hnl hi (s := ⟨i,empty⟩) hi1
    (PlacesOf.empty fresh) hsd.1 hL
  rw [run2,spec_ok] at step2
  obtain ⟨ps2,n2,M2,K2,_,len2⟩ := step2
  dsimp only at M2 K2 len2
  have A2 := A1.next M2 K2
  have cap2 := post_iff.mp (eval_query_world_World_global_apps cap1.caps sd src leads) _ run2
  have g2 : held w2 h2 ≤ held w1 h1 + globalApps C := cap2.1.2.size
  have appsLen : apps.val.length ≤ globalApps C := cap2.2
  have M12 := M1.trans M2
  have hi2 := heapExtends_instance M12.step.heap hI
  simp only [bind_ok]
  refine spec_bind (b.row_scan live3 pass3 hS hrep A2 hnl hi hi2 hsd.1 hD hL
    (own.mono M2.step.places) cap2.1.2.caps (budget.move A.known.core M12) layout (by omega)) ?_
  rintro ⟨res3,w3,h3,s3,u4⟩ end3
  obtain ⟨zs,az,answer⟩ := end3.run
  rcases answer with ⟨live4,pass4,run3⟩ | ⟨reason,rfl,stop⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass3 az stop rfl
  simp only [run3,uncurry,bind_ok]
  cases res3 with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted az live4 pass4 rfl
  | Ok rows =>
  refine WorldEnded.after_writes az pass3 ?_
  have step3 := global_member_rows_spec hS hrep A2 hnl hi hi2 hsd.1 hD hL (own.mono M2.step.places)
  rw [run3,spec_ok] at step3
  obtain ⟨ps3,n3,M3,K3,_,kids,len3⟩ := step3
  dsimp only at M3 K3 kids len3
  have cap3 := post_iff.mp (eval_query_world_World_global_member_rows cap2.1.2.caps i sd leads s1) _ run3
  have g3 : held w3 h3 ≤ held w2 h2 + globalRows C := cap3.1.2.size
  have rowsLen : rows.val.length ≤ globalRows C := cap3.2.1
  have len := K3.core.table.1.length_eq
  have g : held w3 h3 ≤ bound := by omega
  have few : ps3.length ≤ bound := by unfold held at g; omega
  unfold KidsRoom at len2 len3
  simp only [bind_ok]
  refine spec_bind (b.append_children layout live4 pass4 apps kids few K3.core.placesRoom
    (by omega) (by omega)) ?_
  rintro ⟨res,dst,lastHost⟩ ⟨⟨us,au,finish⟩,_⟩
  dsimp only at finish ⊢
  rcases finish with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [_root_.id,uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass4 au stop rfl
  obtain ⟨v,push,eq⟩ := (bind_eq_ok ..).mp same
  cases ok_injective eq
  simp only [Lemma.Size.direct_push_reached,push,bind_ok,uncurry,spec_ok]
  exact WorldEnded.granted au active pass rfl

end Lemma.Ir.Execution
