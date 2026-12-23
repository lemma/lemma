module
public import Proofs.Query.GlobalRowsChecked
public import Proofs.Query.GlobalAppendChecked
public import Proofs.Query.GlobalChildren
public import Proofs.Query.SizeGlobal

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

/-- The scan uses the original application index even after the world grows. -/
abbrev appScan {B : Type} (buf : RoundBuffer B) (ctx : context.Ctx)
    (w : eval.query.world.World) (h : eval.heap.Heap) (sd : Usize) (s : eval.query.world.Reached)
    (leads : Slice Bool) (out : alloc.vec.Vec eval.query.world.Reached) (st : B) (j : Usize) :=
  w.global_apps_loop buf h sd s leads out st ctx.program ctx.annotations
    ctx.tables.members ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
    ctx.tables.application_of.entries ctx.tables.application_of.slots ctx.tables.applications
    ctx.tables.member_anns ctx.tables.unit_ranks ctx.request
    (alloc.vec.Vec.len ctx.tables.application_of.entries) j

theorem WalkHost.applications {state : M} {prior : List Event}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {s : eval.query.world.Reached} (hs : InstanceRep nodes heap s.«instance».val I)
    (hr : PlacesOf ps s.reads fun _ => False) {sd : Usize} (hsd : sd.val = I.definition)
    {d l : Nat} {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (budget : ReadBudget W ps R bound) (layout : WalkLayout m place flag record slot stride pair way bound)
    (j : Usize)
    (out : alloc.vec.Vec eval.query.world.Reached)
    (space : held W heap + (ctx.tables.application_of.entries.val.length - j.val) * (C.insts + 4) ≤ bound)
    (copies : out.val.length + (ctx.tables.application_of.entries.val.length - j.val) * (C.insts + 4) ≤ bound) :
    appScan (RoundBuffer.Blanket host) ctx W heap sd s leads out state j ⦃ r =>
      VisitEnded m live prior (appScan Lemma_irEvalQueryWorldRoundBuffer ctx W heap sd s leads out () j) r ⦄ := by
  let es := ctx.tables.application_of.entries
  have max := alloc.vec.Vec.len_ineq es
  have len : (alloc.vec.Vec.len es).val = es.val.length := by simp
  change held W heap + (es.val.length - j.val) * (C.insts + 4) ≤ bound at space
  change out.val.length + (es.val.length - j.val) * (C.insts + 4) ≤ bound at copies
  unfold VisitEnded appScan eval.query.world.World.global_apps_loop
  rw [loop.eq_1]
  conv in (loop _ (W,heap,out,(),j)) => rw [loop.eq_1]
  simp only [eval.query.world.World.global_apps_loop.body]
  by_cases lt : j < alloc.vec.Vec.len es
  case neg =>
    simp only [show ¬ j < alloc.vec.Vec.len ctx.tables.application_of.entries from lt,
      ite_false,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hj : j.val < es.val.length := by simpa using lt
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
  have hk : k.val = j.val + 1 := by simpa using step
  rw [show es.val.length - j.val = (es.val.length - k.val) + 1 by omega,Nat.succ_mul] at space copies
  obtain ⟨e,he⟩ : ∃ e, ctx.tables.application_of.entries.val[j.val]? = some e :=
    ⟨_,List.getElem?_eq_getElem hj⟩
  simp only [show j < alloc.vec.Vec.len ctx.tables.application_of.entries from lt,
    ite_true,vec_index_ok he,bind_ok]
  rcases hkey : e.key with ⟨k1,k2,k3⟩
  simp only [uncurry]
  by_cases matchDef : k1 = sd
  case neg =>
    simp only [matchDef,ite_false,inc,bind_ok]
    exact b.applications here paid hS hrep A hnl hi hs hr hsd hL hw budget layout k out
      (by change held W heap + (es.val.length - k.val) * _ ≤ _; omega)
      (by change out.val.length + (es.val.length - k.val) * _ ≤ _; omega)
  have hacc := hS.planned.toAccepted
  have hctx : CtxRep W.ctx heap c := A.known.core.ctx
  have view := RoomUnit.vEnv_of_rep hctx A.known.core.wfCtx hrep hS.planned.hshaped
  obtain ⟨lead,call,hb⟩ := spec_imp_exists (applies_lead_spec view.app sd k2 leads (by
    intro la f args hap
    rw [hL.1]
    exact siteEdge_lt hacc (Or.inl ⟨k2.val,la,args,rfl,hap⟩)))
  rw [appliesLead_iff hacc hL,hsd] at hb
  rw [hw.same] at call
  simp only [matchDef,ite_true,call,bind_ok]
  cases lead with
  | false =>
    simp only [Bool.false_eq_true,ite_false,inc,bind_ok]
    exact b.applications here paid hS hrep A hnl hi hs hr hsd hL hw budget layout k out
      (by change held W heap + (es.val.length - k.val) * _ ≤ _; omega)
      (by change out.val.length + (es.val.length - k.val) * _ ≤ _; omega)
  | true =>
  have hk2 : NatRep k2 k2.val := by
    obtain ⟨f,edge,_⟩ := hb.mp rfl
    rcases edge with ⟨n,la,args,e,h⟩ | ⟨_,_,_,e,_⟩
    · cases e
      exact ⟨rfl,app_name_lt hacc.hshaped hrep h⟩
    · cases e
  obtain ⟨r0,room,h0⟩ := spec_imp_exists (world_room_spec A.known.core)
  simp only [ite_true,room,bind_ok]
  cases r0 with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  obtain ⟨r1,room1,h1⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len out))
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,room1]
  cases r1 with
  | Err reason =>
    simp only [bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have outCap : out.val.length ≤ heapRoom := by simpa using h1
  simp only [bind_ok,Std.bind_assoc,uncurry]
  have few := A.known.core.table.1.length_eq
  have small := space
  unfold held at small
  refine spec_bind (b.records.walk_app_children b.runtime b.reached here paid hS hrep A
    (h0.1.mono (by omega)) hnl hi hs hr hk2 (by omega) (by omega) layout.arrays budget
    layout.items layout.reached) ?_
  rintro ⟨decision,t,h,u⟩ ⟨xs,cx,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid cx stop rfl
  obtain ⟨⟨r,w2,h2,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run,bind_ok]
  cases decision with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted cx active pass rfl
  | Ok children =>
  refine WorldEnded.after_writes cx paid ?_
  have ordinary : directApps W heap s k2 = ok (.Ok children,t,h) := by
    simp only [directApps,run,uncurry,bind_ok]
  have sem := app_children_spec hS hrep A (h0.1.mono (by omega)) hnl hi hs hr hk2
  rw [ordinary,spec_ok] at sem
  obtain ⟨ps2,n,move,known,_,_,kids,cap⟩ := sem
  dsimp only at move known kids cap
  have costs := post_iff.mp (Link_WorldStorage_directApps hw s k2) _ ordinary
  have len := known.core.table.1.length_eq
  have growth : held t h ≤ held W heap + 4 := costs.1.2.size
  have few : ps2.length ≤ bound := by unfold held at growth space; omega
  have short : children.val.length ≤ C.insts := costs.2
  have big := usize_big
  simp only [bind_ok,Std.bind_assoc]
  refine spec_bind (b.append_children layout active pass out kids few known.core.placesRoom
    (by omega) (by omega)) ?_
  rintro ⟨res,dst,lastHost⟩ ⟨⟨ys,cy,finish⟩,ordered⟩
  dsimp only at finish ordered ⊢
  rcases finish with ⟨active2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [_root_.id,uncurry,query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass cy stop rfl
  obtain ⟨v,push,eq⟩ := (bind_eq_ok ..).mp same
  cases ok_injective eq
  obtain ⟨added,combine,rel⟩ := ordered rfl
  have size := rel.length_eq
  have enough : dst.val.length + (es.val.length - k.val) * (C.insts + 4) ≤ bound := by
    rw [combine,List.length_append]
    omega
  simp only [Lemma.Size.direct_push_reached,push,query.astep.lists.allocated,bind_ok,uncurry,inc]
  refine spec_mono (b.applications active2 pass2 hS hrep (A.next move known) hnl hi
    (heapExtends_instance move.step.heap hs) (hr.mono move.step.places) hsd hL costs.1.2.caps
    (budget.move A.known.core move) layout k dst
    (by change held t h + (es.val.length - k.val) * _ ≤ _; omega) enough) ?_
  exact fun _ h => WorldEnded.prepend h cy pass
termination_by ctx.tables.application_of.entries.val.length - j.val
decreasing_by all_goals change es.val.length - k.val < es.val.length - j.val; omega

end Lemma.Ir.Execution
