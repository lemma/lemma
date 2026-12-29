module
public import Proofs.Query.ClosureWays
public import Proofs.Query.ClosureGiven
public import Proofs.Query.GlobalCallChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop
open AbsStep

variable {stride : Usize} {U : Nat}

/-- All bounds here are on individual buffers. The history is shared by
    record evaluation, the given key and stack, and every nested global call. -/
structure ClosureHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry place flag record row stride : Usize) (bound : Nat) where
  records : RecordHost host m live word entry place flag record row
  layout : RecordLayout m place flag record row bound
  strict : StrictHost host m live
  givens : SlotsAt query.machine.GivenAt host m live stride
  bytes : bound * stride.val < 2 ^ (m.bits - 1)
  cells : (bound + 3) * 96 < 2 ^ (m.bits - 1)
  items : 65536 * 8 < 2 ^ (m.bits - 1)

def ClosureGlobals (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (fee U bound : Nat) : Prop :=
  ∀ {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {state : M}
    {prior : List Event} {i d l : Usize} {Φ : Frame} {fb : Option Expr},
    Rest C ctx nodes c S W heap ps → W.kind = .Widening →
    ps[i.val]? = some ⟨Φ, .given l.val fb⟩ → Late.MadeP (wide c) c.ann S ⟨Φ, .given l.val fb⟩ →
    Φ.instance.definition = d.val →
    (∃ D x, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some x) →
    18 * (owed c S P rt (fee + walkAdds C U) W heap ps + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound →
    live state prior → Passed m prior →
    globalCall host W heap d l state ⦃ globalResult m live prior W heap d l ⦄

def ClosureSeen (mach : query.machine.Machine) (W : eval.query.world.World) : Prop :=
  ∃ fs, FolRep mach.followed fs ∧ ∀ a ∈ fs, a < W.ways.ways.val.length

theorem ClosureSeen.next {t : query.machine.Machine} {w : eval.query.world.World}
    (seen : ClosureSeen mach W) (eq : t.followed = mach.followed) (le : W.ways.ways.val.length ≤ w.ways.ways.val.length) :
    ClosureSeen t w := by
  obtain ⟨fs,rep,lt⟩ := seen
  exact ⟨fs,by rw [eq]; exact rep,fun a ha => (lt a ha).trans_le le⟩

def ClosureEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result Unit storage.Stop × query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap))
    (r : core.result.Result Unit storage.Stop × query.machine.Machine × eval.query.world.World ×
      eval.heap.Heap × M) : Prop :=
  WorldEnded m live prior id direct (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ∧
  (r.1 = .Ok () → ClosureSeen r.2.1 r.2.2.1)

theorem ClosureEnded.after {writes : List Event} {direct}
    {call : Result (core.result.Result Unit storage.Stop × query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap × M)}
    (fit : Addressable m.bits writes) (paid : Passed m prior)
    (rest : call ⦃ ClosureEnded m live (prior ++ writes) direct ⦄) :
    call ⦃ ClosureEnded m live prior direct ⦄ :=
  spec_mono rest fun _ h => ⟨h.1.prepend fit paid,h.2⟩

set_option maxHeartbeats 4500000 in
theorem ClosureHost.visit (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening) (K : Keyed c W)
    {v : Nat} (met : Lemma.Size.Met c S ps v mach) (seen : ClosureSeen mach W)
    (hv : mach.out.givens.val.length + 1 ≤ v) (hi : ps[i.val]? = some π)
    (hm : Late.MadeP (wide c) c.ann S π)
    (space : 18 * (owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps +
      2 + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.visit (query.machine.ClosureBuffer.Blanket host) W heap i state ⦃ ClosureEnded m live prior
      (dropClosureHost (mach.visit Lemma_irEvalQueryMachineClosureBuffer W heap i ())) ⦄ := by
  have V' := V.mono (Nat.le_add_right fee (walkAdds C U))
  obtain ⟨p,placeEq,hp⟩ := spec_imp_exists (QueryGraph.place_of_table R.rep.table hi)
  unfold dropClosureHost query.machine.Machine.visit
  simp only [placeEq,bind_ok]
  refine spec_bind (b.records.closure_dependencies b.layout V' calls R hp hm
    (by unfold owes at space; omega) active pass) ?_
  rintro ⟨result,W1,heap1,state1⟩ ⟨xs1,ax1,a1⟩
  dsimp only at a1 ⊢
  rcases a1 with ⟨here1,paid1,same1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax1 stop rfl,fun h => by cases h⟩
  obtain ⟨⟨r,t,g⟩,call1,-⟩ := spec_imp_exists (record_wide_spec V.setup V.rep V.step R.rep R.wf hp
    (Late.goodP_whole.mp hm.1))
  have deps := dependencies_eq call1
  simp only [call1,uncurry,bind_ok] at deps
  simp only [deps,ok.injEq,Prod.mk.injEq] at same1
  obtain ⟨rfl,ht,hg,-⟩ := same1
  subst t g
  simp only [deps,uncurry,bind_ok]
  refine ClosureEnded.after ax1 pass ?_
  cases r with
  | Err err =>
    simp only [dependencies,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using here1)
      (by simpa using paid1) rfl,fun h => by cases h⟩
  | Ok rc =>
  simp only [dependencies,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have h0 := (post_spec (record_wide_spec V.setup V.rep V.step R.rep R.wf hp
    (Late.goodP_whole.mp hm.1))).out call1
  obtain ⟨ps1,R1,hsz1,hst1⟩ := ((record_owed V' R hp hm).out call1).2 rc rfl
  obtain ⟨ps1',a,hW1,-,-,hrr,ha,hwl⟩ := h0
  obtain rfl := places_unique R1.rep.table hW1.table
  have g1 : Goes C ctx nodes c S P rt (fee + walkAdds C U) (readsAdds C U) 0 W heap ps W1 heap1 ps1' :=
    hst1.goes R1 hsz1
  obtain ⟨-,-,-,⟨rs,ys,hrs,hys,hrsl,hreads⟩,hglob⟩ := hrr
  have hmade : ∀ ρ', MayRead' (c.widening c.ann) π ρ' → Late.MadeP (wide c) c.ann S ρ' := fun ρ' hr =>
    (Late.kept_of (stage_wide V.setup).fam.ranked V.table).read hm ((Late.mayRead_whole _).mpr hr)
  have s1 := g1.size
  obtain ⟨r1,room,hr1⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len heap1.cells))
  simp only [room,bind_ok]
  cases r1 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using here1)
      (by simpa using paid1) rfl,fun h => by cases h⟩
  | Ok u =>
  simp only [bind_ok]
  have hcl : heap1.cells.val.length ≤ heapRoom := by simpa using hr1
  have kind1 := hst1.kind.trans kind
  have cap := held_le_owes (c := c) (S := S) (P := P) (rt := rt) (b := fee + walkAdds C U)
    (a := readsAdds C U) W1 heap1 ps1'
  unfold held at cap
  have short : mach.out.givens.val.length < bound := by
    obtain ⟨xs,hxs,made⟩ := met.places
    have le := nodup_length_le_of_lt hxs.2.1 fun j hj => by
      obtain ⟨ρ,get,-⟩ := made j hj
      exact (List.getElem?_eq_some_iff.mp get).1
    have count := met.count
    rw [← hxs.1,List.length_map] at le
    have count1 := R1.rep.table.1.length_eq
    dsimp only at count1
    have pre : ps.length ≤ ps1'.length := g1.step.places.length_le
    omega
  refine spec_bind (b.strict.closure_given b.records.width here1 paid1 b.givens b.layout.room
    b.bytes b.cells b.items V.setup R1.rep R1.wf kind1 (heapExtends_place hst1.heap hp)
    (by dsimp only;omega) short i) ?_
  rintro ⟨r2,M2,W2,heap2,state2⟩ ⟨xs2,ax2,a2⟩
  dsimp only at a2 ⊢
  rcases a2 with ⟨here2,paid2,call2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped paid1 ax2 stop rfl,fun h => by cases h⟩
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,run2,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp call2
  cases ok_injective endCall
  obtain ⟨eq2,fol2,g2,met2⟩ := (visit_given_goes (gl := readsAdds C U) V' R1 kind1
    (met.mono hst1.places) hv i (heapExtends_place hst1.heap hp) hcl).out run2
  dsimp only at eq2 fol2 g2 met2
  subst r2
  simp only [run2,uncurry,bind_ok]
  refine ClosureEnded.after ax2 paid1 ?_
  have s2 := g2.size
  have hrm : IdsMade c S ps1' (rc.reads.items.val.map (·.val)) := by
    intro j hj
    rw [hrs.1] at hj
    have hρ := List.getElem?_eq_getElem (hrsl j hj)
    exact ⟨_,hρ,hmade _ ((ha.reads _).mpr (.inl ((hreads _).mpr ⟨j,hρ,.inl hj⟩)))⟩
  refine spec_bind (b.records.closure_reads_loop b.layout V' calls g2.rest met2 hrm
    (by unfold owes at s1 s2 space; omega) here2 paid2 0#usize) ?_
  rintro ⟨r3,M3,W3,heap3,state3⟩ ⟨xs3,ax3,a3⟩
  dsimp only at a3 ⊢
  rcases a3 with ⟨here3,paid3,call3⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped paid2 ax3 stop rfl,fun h => by cases h⟩
  change directVisitReads M2 W2 heap2 rc.reads = ok (r3,M3,W3,heap3) at call3
  simp only [direct_reads,call3,uncurry,bind_ok]
  refine ClosureEnded.after ax3 paid2 ?_
  cases r3 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using here3)
      (by simpa using paid3) rfl,fun h => by cases h⟩
  | Ok u3 =>
  simp only [bind_ok]
  obtain ⟨ps3,g3,met3⟩ := ((visit_reads_goes (gl := readsAdds C U) V' g2.rest met2 hrm).out call3).2 u3 rfl
  dsimp only at g3 met3
  have s3 := g3.size
  have hwm : WaysMade c S W1.ways ps1' (rc.ways.items.val.map (·.val)) := by
    intro j hj
    refine ⟨hwl j hj,fun k hk => ?_⟩
    have hρ := List.getElem?_eq_getElem (WorldId.wayReads_lt R1.rep.ways hk)
    exact ⟨_,hρ,hmade _ ((ha.reads _).mpr (.inl ((hreads _).mpr ⟨k,hρ,.inr ⟨j,by rw [← hys.1];exact hj,hk⟩⟩)))⟩
  have follow : M3.followed = M2.followed := reads_followed.out call3
  have seen3 : ClosureSeen M3 W3 := seen.next (follow.trans fol2) ((g1.trans g2).trans g3).step.ways.length_le
  refine spec_bind (b.records.closure_ways b.layout V' calls g3.rest met3 (hwm.goes (g2.trans g3))
    hys seen3 (by unfold owes at s1 s2 s3 space; omega) here3 paid3) ?_
  rintro ⟨r4,M4,W4,heap4,state4⟩ ⟨⟨xs4,ax4,a4⟩,seen4⟩
  dsimp only at a4 seen4 ⊢
  rcases a4 with ⟨here4,paid4,call4⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped paid3 ax4 stop rfl,fun h => by cases h⟩
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,run4,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp call4
  cases ok_injective endCall
  simp only [run4,uncurry,bind_ok]
  refine ClosureEnded.after ax4 paid3 ?_
  cases r4 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using here4)
      (by simpa using paid4) rfl,fun h => by cases h⟩
  | Ok u4 =>
  simp only [bind_ok]
  obtain ⟨ps4,g4,met4⟩ := ((visit_ways_goes (gl := readsAdds C U) V' g3.rest met3
    (hwm.goes (g2.trans g3))).out run4).2 u4 rfl
  dsimp only at g4 met4
  have seen4' : ClosureSeen M4 W4 := ClosureSeen.next (mach := M4) (W := W3) (seen4 rfl) rfl g4.step.ways.length_le
  have s4 := g4.size
  have g14 := ((g1.trans g2).trans g3).trans g4
  cases hgl : rc.global with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using here4)
      (by simpa using paid4) rfl,fun _ => seen4'⟩
  | true =>
  simp only [↓reduceIte]
  obtain ⟨Φ,l,fb,D,mbr,rfl,hb,hD,hm',hsup⟩ := ha.global.mp (hglob ▸ hgl)
  obtain ⟨u,fb',hnd,hu,-⟩ := CloseLoop.exprRep_given hp.2
  have hnd1 : W1.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u fb') := by
    rw [hst1.ctx,R.rep.nodesEq]; exact hnd
  obtain ⟨inst,instEq,hinst⟩ := spec_imp_exists (gv_frame_instance (heapExtends_frame g14.step.heap hp.1))
  obtain ⟨d,defEq,hd⟩ := spec_imp_exists (gv_instance_definition hinst)
  obtain rfl : u.val = l := hu.1
  have hog : OpenGiven (c.widening c.ann) ⟨Φ,.given u.val fb⟩ := ⟨Φ,u.val,fb,D,mbr,rfl,hb,hD,hm',hsup⟩
  simp only [vec_index_ok hnd1,instEq,defEq,bind_ok]
  have member : ∃ D x, c.prog.definitions[d.val]? = some D ∧ D.member u.val = some x :=
    ⟨D,mbr,by rw [hd.1];exact hD,hm'⟩
  refine spec_bind (globals g4.rest (g14.step.kind.trans kind) (QueryWays.pre_get g14.step.places hi)
    hm hd.1.symm member (by unfold owes at s1 s2 s3 s4 space; omega) here4 paid4) ?_
  rintro ⟨r5,W5,heap5,state5⟩ ⟨xs5,ax5,a5⟩
  dsimp only at a5 ⊢
  rcases a5 with ⟨here5,paid5,call5⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped paid4 ax5 stop rfl,fun h => by cases h⟩
  simp only [direct_global_reads,call5,uncurry,bind_ok]
  refine ClosureEnded.after ax5 paid4 ?_
  cases r5 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using here5)
      (by simpa using paid5) rfl,fun h => by cases h⟩
  | Ok gs =>
  simp only [bind_ok]
  obtain ⟨ps5,R5,s5,hst5,_,xs,hxs,hxl,hgr⟩ := ((global_reads_owed hU V g4.rest
    (g14.step.kind.trans kind) (g14.keyed K) (QueryWays.pre_get g14.step.places hi)
    hm hd.1.symm member).out call5).2 gs rfl
  dsimp only at R5 s5 hst5
  have hgm : IdsMade c S ps5 (gs.items.val.map (·.val)) := by
    intro j hj
    rw [hxs.1] at hj
    have hρ := List.getElem?_eq_getElem (hxl j hj)
    refine ⟨_,hρ,hmade _ ((ha.reads _).mpr (.inr ⟨hglob ▸ hgl,(CloseCalls.openRead_iff hog _).mpr ?_⟩))⟩
    rw [← hd.1]
    exact (hgr _).mpr ⟨j,hj,hρ⟩
  refine spec_bind (b.records.closure_reads_loop b.layout V' calls R5 (met4.mono hst5.places) hgm
    (by unfold owes at s1 s2 s3 s4 s5 space; omega) here5 paid5 0#usize) ?_
  rintro ⟨r6,M6,W6,heap6,state6⟩ ⟨xs6,ax6,a6⟩
  dsimp only at a6 ⊢
  rcases a6 with ⟨here6,paid6,call6⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped paid5 ax6 stop rfl,fun h => by cases h⟩
  change directVisitReads M4 W5 heap5 gs = ok (r6,M6,W6,heap6) at call6
  simp only [direct_reads,call6,uncurry,bind_ok]
  cases r6 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted ax6 here6 paid6 rfl,fun h => by cases h⟩
  | Ok u6 =>
    simp only [bind_ok,spec_ok]
    obtain ⟨ps6,g6,-⟩ := ((visit_reads_goes (gl := readsAdds C U) V' R5
      (met4.mono hst5.places) hgm).out call6).2 u6 rfl
    exact ⟨.granted ax6 here6 paid6 rfl,fun _ => seen4'.next (reads_followed.out call6)
      (hst5.ways.length_le.trans g6.step.ways.length_le)⟩

end Lemma.Ir.Execution
