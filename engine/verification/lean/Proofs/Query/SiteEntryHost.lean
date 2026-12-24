module
public import Proofs.Query.SiteAdjacencyHost
public import Proofs.Query.SiteWalkLang

import all Aeneas.Data.List.List
import all Aeneas.Std.Core.Core
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable QueryGraph HeapSpec TableSpec eval.query.graph
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge pair : Usize} {bound : Nat} {state : M} {prior : List Event}

open Closure

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
    {ends : Ends} {root : Nat} {sel : Nat → Nat → Prop} {g0 : GraphBuilder}

open RoomUnit QueryWorld Lemma.Machine

set_option maxHeartbeats 2600000 in
theorem GraphHost.site_walk (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound)
    {header seg : Usize} (sites : SiteHost host m live word entry header seg)
    (small : bound ≤ heapRoom) (limit : bound + 8 ≤ Usize.max / 2)
    (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {c : Ctx} (env : VEnv ctx c.prog c.ann)
    (ann : Annotations.Fits c.prog c.ann) (hS : Setup c c.ann)
    {heap : heap.Heap} {g : GraphBuilder} {keys : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap g keys cnt) {targets : alloc.vec.Vec Bool}
    (target : targets.val.length = c.prog.definitions.length) (last : Ends)
    (space : max g.nodes.val (max g.edges.val.length g.pats.val.length) + 3 * (ctx.tables.members.entries.val.length +
      ctx.tables.application_of.entries.val.length) * (c.prog.definitions.length + 1) + 1 ≤ bound) :
    try_site_walk (graphOps host) (plan.typing.Slot.Blanket _ host)
      (SiteEdges.Blanket host) ctx g 0#usize targets last state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,_) ← try_site_walk Lemma_irEvalQueryGraphEdgeBuffer
              (Lemma_irPlanTypingSlot _) Lemma_irEvalQueryGraphSiteEdges ctx g 0#usize targets last ()
            ok (a,t)) r ⦄ := by
  have hp := env.prog
  have hTb := env.tables
  have hA := env.app
  have hAc := hS.planned.toAccepted
  have hrootv : ctx.program.root.val = c.prog.root := hp.2.2.1
  have hrootl : c.prog.root < c.prog.definitions.length := hS.planned.htyped.1
  unfold try_site_walk
  obtain ⟨hit,test,-⟩ := spec_imp_exists (any_target_spec (alloc.vec.Vec.deref targets))
  simp only [test,bind_ok]
  cases hit
  · simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [↓reduceIte]
  obtain ⟨r1,check1,hr1⟩ := spec_imp_exists (step_room_spec (alloc.vec.Vec.len ctx.program.definitions))
  simp only [check1,bind_ok]
  cases r1
  case Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  obtain ⟨r2,check2,hr2⟩ := spec_imp_exists (step_room_spec (alloc.vec.Vec.len ctx.tables.members.entries))
  simp only [check2,bind_ok]
  cases r2
  case Err reason =>
    simp only [WorldId.from_err,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [bind_ok]
  obtain ⟨r3,check3,hr3⟩ := spec_imp_exists (step_room_spec (alloc.vec.Vec.len ctx.tables.application_of.entries))
  simp only [check3,bind_ok]
  cases r3
  case Err reason =>
    simp only [WorldId.from_err,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [bind_ok]
  simp only at hr1 hr2 hr3
  rw [alloc.vec.Vec.len_val] at hr1 hr2 hr3
  simp only [alloc.vec.Vec.length] at hr1 hr2 hr3
  have hmem := memBefore_le_members hp hTb
    (fun d D hD => (hS.planned.htyped.2.2 d D hD).1.1)
  obtain ⟨Ew, hE1, hel, hok, hall, -, hcnt2, happ, hlab⟩ := spec_imp_exists
    (QueryGraphKnown.site_edges_seg_spec ctx c.prog c.ann hTb hp hA (by omega))
  obtain ⟨⟨a,t⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (sites.adjacency here paid env ann hAc.hshaped hE1)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fit stop rfl
  change ok (.Ok Ew,()) = (ok (a,()) : Result (core.result.Result EdgeTable storage.Stop × Unit)) at same
  have eq : a = .Ok Ew := by simp only [ok.injEq,Prod.mk.injEq] at same; exact same.1.symm
  subst a
  simp only [run,Lemma_irEvalQueryGraphSiteEdges.adjacency,
    hE1,bind_ok,uncurry]
  refine WorldEnded.after_writes fit paid ?_
  have hEl : ∀ (d : Nat) v, (alloc.vec.Vec.deref Ew).val[d]? = some v →
      ∀ x ∈ v.val, x.2.val < (alloc.vec.Vec.deref Ew).val.length := by
    intro d v hv x hx
    rw [Proofs.deref_val] at hv ⊢
    rw [hel]
    exact siteEdge_lt hAc.hshaped hAc.hscope hAc.htyped (edgeOk_siteEdge (hok d v hv x hx))
  obtain ⟨lv, hL1, hll, hleads⟩ := spec_imp_exists (leads_to_spec (alloc.vec.Vec.deref Ew)
    targets (by rw [Proofs.deref_val, hel]; exact target) hEl)
  simp only [hL1, bind_ok]
  simp only [Proofs.deref_val] at hll hleads
  obtain ⟨br, hbr⟩ : ∃ br, lv.val[ctx.program.root.val]? = some br :=
    ⟨_, List.getElem?_eq_getElem (by rw [hll, hel, hrootv]; exact hrootl)⟩
  simp only [vec_index_ok hbr, bind_ok]
  cases br
  · simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [↓reduceIte]
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
  obtain ⟨ys,ay,t2,⟨dst,first,h2,p2,direct⟩ | ⟨reason,first,stop⟩⟩ :=
    b.merge.world_index (bound := bound) b.width h1 p1
  case inr =>
    simp only [first,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 (ay.layout b.cells b.start) stop rfl
  simp only [Lemma_irEvalTableIndexBuffer.index,hkt,bind_ok,ok.injEq,Prod.mk.injEq,
    core.result.Result.Ok.injEq,and_true] at direct
  subst dst
  simp only [first,Lemma_irEvalQueryGraphEdgeBuffer,Lemma_irEvalTableIndexBuffer,
    Lemma_irEvalTableIndexBuffer.index,hkt,uncurry,bind_ok]
  refine WorldEnded.after_writes (ay.layout b.cells b.start) p1 ?_
  obtain ⟨zs,az,t3,⟨dst,second,h3,p3,direct⟩ | ⟨reason,second,stop⟩⟩ :=
    b.merge.world_index (bound := bound) b.width h2 p2
  case inr =>
    simp only [second,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p2 (az.layout b.cells b.start) stop rfl
  simp only [Lemma_irEvalTableIndexBuffer.index,hkt,bind_ok,ok.injEq,Prod.mk.injEq,
    core.result.Result.Ok.injEq,and_true] at direct
  subst dst
  simp only [second,uncurry,bind_ok]
  refine WorldEnded.after_writes (az.layout b.cells b.start) p2 ?_
  obtain ⟨us,au,t4,⟨st,store,push,h4,p4⟩ | ⟨reason,store,stop⟩⟩ :=
    SlotsAt.write_bounded stack.slots b.width h3 p3 (v := alloc.vec.Vec.new _)
      (ctx.program.root,0#usize) (by simp; omega) b.room stack.bytes
  case inr =>
    simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p3 au stop rfl
  simp only [store,Lemma_irPlanTypingSlot,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
  refine WorldEnded.after_writes au p3 ?_
  have hstl : st.val = [(ctx.program.root,0#usize)] := by
    have post := alloc.vec.Vec.push_spec (alloc.vec.Vec.new (Usize × Usize))
      (ctx.program.root,0#usize) (by simp; scalar_tac)
    rw [push,spec_ok] at post
    simpa using post
  have hE : ∀ v ∈ Ew.val, v.val.length ≤ ctx.tables.members.entries.val.length +
        ctx.tables.application_of.entries.val.length ∧
      ∀ e ∈ v.val, e.2.val < Ew.val.length ∧ ∀ k, e.1 ≠ .Position k := by
    intro v hv
    obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hv
    refine ⟨?_, fun e he => ⟨?_, fun k hk => ?_⟩⟩
    · have : v.val.length ≤ edgeCount Ew.val := by
        unfold edgeCount
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
      omega
    · have := hEl d v (by rw [Proofs.deref_val]; exact hd) e he
      simpa using this
    · rcases hok d v hd e he with ⟨nm, h1, -⟩ | ⟨lab, D, mm, h1, -⟩ <;>
        rw [h1] at hk <;> cases hk
  obtain ⟨initial,cov⟩ := site_initial (ctx := ctx) (c := c) hb Ew lv last hkte hktw hstl
  have budget := b.site_run stack small limit hp hTb (endsSel_iff c last)
    (by omega) hE (by rw [hll]) hb.start (by rw [hel,hrootv]; exact hrootl)
    (c.prog.definitions.length + 1) _ g
    (by simp [hkte,hstl,hel,Nat.add_comm]) initial (by omega) (by omega) (by omega) h4 p4
  unfold SiteWalk.try_run
  refine spec_bind budget ?_
  rintro ⟨a,w1,g1,host1⟩ ⟨ws,fit1,⟨active,pass,equal⟩ | ⟨reason,eq,stop,-⟩⟩
  · simp only [uncurry,spec_ok]
    refine WorldEnded.granted fit1 active pass ?_
    obtain ⟨⟨r,w,t,⟨⟩⟩,call,-⟩ := spec_imp_exists (run_spec hp hTb (endsSel_iff c last)
      (by omega) hE (by rw [hll]) hb.start (by rw [hel,hrootv]; exact hrootl) initial cov)
    unfold SiteWalk.try_run at call
    simp only [call,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at equal ⊢
    exact ⟨equal.1,equal.2.2⟩
  · simp only [uncurry,spec_ok]
    exact WorldEnded.stopped p4 fit1 stop eq

end Lemma.Ir.Execution
