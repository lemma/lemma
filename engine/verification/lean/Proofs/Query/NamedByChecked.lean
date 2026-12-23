module
public import Proofs.Query.NamedDepth

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Size

open Lemma.eval Lemma.Ir Lemma.Ir.Execution PlanRoom WorldEnsure QueryDepthW
open Lemma.Link.QueryTable QueryDepthW.Family RecordJoin QuerySimGiven PathsSpec
open eval.query.table eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word entry place flag record slot stride pair way width factor : Usize}
    {c : Ctx} {w₀ : Ir.World} {w : Late.World} {S : Start} {P I N W L K bound : Nat}
    {nodes : List ir.program.Node} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {wd : eval.query.world.World} {h : heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx}

def namedCall (host : storage.Storage M) (wd : eval.query.world.World) (h : heap.Heap)
    (pi : outcome.Place) (s : M) :=
  eval.query.world.World.try_named_by (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
    (steps.ApplicationBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
    (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
    (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
    (paths.PathBuffer.Blanket host) (stacks.VisitBuffer.Blanket host)
    (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
    (plan.premises.TableBuffer.Blanket _ host) (context.DimensionBuffer.Blanket host)
    (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
    (plan.typing.Slot.Blanket _ host) wd h pi s

set_option maxHeartbeats 4500000 in
theorem named_by_checked (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (factors : SlotsAt NamedUnit host m live factor) (unit : factor.val ≤ 96)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (pathHost : w = wide c → PathStorage host m live (wide c) c.ann bound P)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (A : At nodes c w R E id.val π pi wd h ps) (hfit : WorldEnsure.Fit h 0)
    (hw : Held C ctx wd h)
    (small : held wd h ≤ bound)
    (space : w = wide c → held wd h + 2 + 3 * c.requestPaths +
      (P + 1 - wd.met.entries.val.length) * metLen W K + unitWays C ≤ bound)
    (weight : w = wide c → W * (c.prog.maxKey + 1) ≤ bound)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (budget : ReadBudget wd ps R bound)
    (here : live state prior) (paid : Passed m prior) :
    namedCall host wd h pi state ⦃ r => WorldEnded m live prior Halt.Stop
      (directNamed wd h pi) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have init := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨s,⟨dst,new,ready,pass,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width here paid
  case inr =>
    simp only [namedCall,eval.query.world.World.try_named_by,new,uncurry,
      query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid init stop rfl
  refine WorldEnded.after_writes init paid ?_
  have hN := A.known.core.nodesEq
  obtain ⟨k,hk,-⟩ := Lemma.Machine.KnownBase.new (c := c) (heap := h)
  have empty : paths.Followed.new = ok ⟨k, alloc.vec.Vec.new _⟩ := by
    unfold paths.Followed.new
    rw [hk, bind_ok]
  obtain ⟨Φ,x⟩ := π
  rcases given_node A.rep.2 with ⟨u,j,l,fb,hnode,rfl,⟨hul,hlt⟩,hj⟩ | ⟨n,hn,hG,hx⟩
  swap
  · rw [named_by_other (hN ▸ hn) hG]
    simp only [namedCall,eval.query.world.World.try_named_by,new,direct,uncurry,
      query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      vec_index_ok (hN ▸ hn),empty]
    cases n <;> first
      | exact absurd rfl (hG _ _)
      | simp only [spec_ok]; exact WorldEnded.granted (writes := [])
          (by simp [Addressable]) (by simpa using ready) (by simpa using pass) rfl
  subst hul
  unfold namedCall directNamed eval.query.world.World.try_named_by
  simp only [new,direct_new_ids,direct,uncurry,query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,vec_index_ok (hN ▸ hnode),Std.bind_assoc]
  obtain ⟨i,inst,hi⟩ := spec_imp_exists (gv_frame_instance A.rep.1)
  obtain ⟨o,arg,ho⟩ := spec_imp_exists (gv_instance_argument hi u)
  simp only [inst,arg,bind_ok]
  cases o with
  | some t =>
    simp only [core.option.Option.is_some,Option.isSome_some,↓reduceIte,empty,bind_ok,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using ready) (by simpa using pass) rfl
  | none =>
  have hb : Φ.instance.argument u.val = none := ho
  obtain ⟨path,base,hpath⟩ := spec_imp_exists (gv_instance_path hi)
  have hbig := usize_big
  obtain ⟨⟨key,h1⟩,push,hg1,hkey⟩ := spec_imp_exists
    (Apply.path_push_grew (Machine.gvInternAt_of A.exprs) (s := .Label u)
      (g := .label u.val) A.known.wf (hfit.room (by omega)) hpath ⟨rfl,hlt⟩)
  have few : h.cells.val.length ≤ bound := by unfold held at small; omega
  obtain ⟨xs,bill,s1,ans⟩ := b.runtime.collect.single (length := 0)
    (d := .PathPush path (.Label u)) b.records.width ready pass trivial
    (by have := layout.arrays.room; omega) few push
  have fit := bill.layout layout.arrays.cells layout.items
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,base,
    Lemma_irEvalStepsApplicationBuffer.extend,steps.ApplicationBuffer.Blanket.extend,
    eval.heap.Heap.try_path_push,Std.bind_assoc,uncurry,bind_ok,push]
  rcases ans with ⟨write,active,grants⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass fit stop rfl
  refine WorldEnded.after_writes fit pass ?_
  dsimp only at hg1 hkey
  obtain ⟨_,A1⟩ := A.grew hg1
  obtain ⟨o,lookup,meaning⟩ := spec_imp_exists (given_request_lookup hg1.2.1 (A1.env hS).req hkey)
  simp only [write,lookup,bind_ok]
  rcases meaning with ⟨rfl,hnone⟩ | ⟨rv,RV,rfl,hRV,hreq⟩
  · simp only [empty,bind_ok,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using active) (by simpa using grants) rfl
  obtain ⟨D,decl,hD,hm⟩ := given_member_of_good hS A.good
  obtain ⟨rfl,hfollow⟩ := A1.follow hS hrep hδ rfl hb hRV hreq hD hm
  have room := space rfl
  have grow := post_iff.mp (eval_cells_path_push _ _ _) _ push
  have len := grow.size
  dsimp only at len
  have fspace : h1.cells.val.length + 3 * c.requestPaths + 1 +
      (P + 1 - wd.met.entries.val.length) * metLen W K ≤ bound := by
    unfold held at room
    omega
  simp only [WorldStorage.try_follow_eq,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind (follow_at (pathHost rfl) hS hrep hδ hs B A1 hb hRV hreq hD hm
    (supply _ _ hreq) fspace (weight rfl) (.start active grants)) ?_
  rintro ⟨res,h2,np,mm,s2⟩ (⟨run,ys,ay,live2,pass2⟩ | ⟨reason,rfl,ys,ay,stop⟩)
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped grants ay stop rfl
  dsimp only at run live2 pass2 ⊢
  refine WorldEnded.after_writes ay grants ?_
  rw [run,spec_ok] at hfollow
  obtain ⟨⟨ext,wf,small2⟩,cost,detail⟩ := hfollow
  simp only [run,uncurry,bind_ok]
  cases res with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using live2) (by simpa using pass2) rfl
  | Ok f =>
  obtain ⟨hne,hr⟩ := detail
  obtain ⟨_,A2⟩ := A1.followed ext wf small2 hne
  obtain ⟨status,test,_⟩ := spec_imp_exists (world_room_spec A2.known.core)
  simp only [test,bind_ok]
  cases status with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using live2) (by simpa using pass2) rfl
  | Ok flag =>
  obtain ⟨_, -, -, -, -, -, hroom, hkn, -⟩ := hr
  have rep2 := heapExtends_reqVal ext hRV
  obtain ⟨src,raw,okShape,hbe,atValue,_,_,inspect,shape⟩ :=
    shape_at hS hrep hδ A2 (heapExtends_frame ext (heapExtends_frame hg1.1 A.rep.1))
      hD hm rep2 hreq hkn
  obtain ⟨zs,az,s3,checked⟩ :=
    inspect.observed b.runtime.dimension (.of_fits hrep.1) hroom live2 pass2
  simp only [hbe,vec_index_ok atValue,inspect.direct,bind_ok,uncurry]
  rcases checked with ⟨checked,live3,pass3⟩ | ⟨reason,checked,stop⟩
  case inr =>
    simp only [checked,uncurry,bind_ok,from_halt,spec_ok]
    apply WorldEnded.stopped pass2 az _ rfl
    rcases stop with ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ <;> exact ⟨bytes,failed⟩
  refine WorldEnded.after_writes az pass2 ?_
  simp only [checked,uncurry,bind_ok]
  cases okShape with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using live3) (by simpa using pass3) rfl
  | true =>
  have hsh := shape.mp rfl
  have hw2 := (hw.mono (grow.cells.trans ext.1)).carry (w' := { wd with named := np, met := mm })
    rfl rfl rfl rfl List.prefix_rfl
  obtain ⟨count,depth⟩ := hw2.named_depth ⟨key,lookup⟩ rep2 hroom
  have enough : held wd h2 + unitWays C ≤ bound := by
    obtain ⟨hmet,fee⟩ := cost
    obtain ⟨lim,total,-⟩ := fee _ _ (met_cost hs B) (met_max hs B)
    dsimp only at hmet total lim
    rw [hS.ctx,Nat.succ_mul] at total
    have le := Nat.mul_le_mul_right (metLen W K)
      (show mm.entries.val.length - wd.met.entries.val.length + 1 ≤ P + 1 - wd.met.entries.val.length by omega)
    rw [Nat.succ_mul] at le
    unfold held at room ⊢
    omega
  have ulen : RV.factorsRead.length ≤ bound := by
    unfold unitWays at enough
    rw [Nat.mul_add] at enough
    omega
  simp only [↓reduceIte,Std.bind_assoc]
  refine spec_bind (b.runtime.named_eq factors b.records.width live3 pass3 wf rep2 hroom
    (by have := supply _ _ hreq; omega)
    (by have := Nat.mul_le_mul ulen unit; omega)) ?_
  rintro ⟨result,s4⟩ (⟨fs,rfl,⟨ws,ax,live4,pass4⟩,same,hfs⟩ | ⟨reason,rfl,ws,ax,stop⟩)
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass3 ax stop rfl
  refine WorldEnded.after_writes ax pass3 ?_
  simp only [same,uncurry,bind_ok,Std.bind_assoc]
  refine spec_bind (b.checked_unit_ways layout slots size cells hS.setup hrep
    (us := RV.factorsRead) (fs := alloc.vec.Vec.deref fs)
    (fun f mem leaf => leaf_names (w := wide c) leaf hD hm hsh (factorsRead_names mem))
    (fun _ mem => unitOk_of_shape hS.setup A2 hsh (factorsRead_names mem))
    depth ulen (by simpa [alloc.vec.Vec.deref] using hfs) A2 hw2
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _) enough)
    budget live4 pass4) ?_
  rintro ⟨out,t,g,s5⟩ ⟨vs,av,endRun⟩
  dsimp only at endRun ⊢
  rcases endRun with ⟨live5,pass5,last⟩ | ⟨reason,rfl,failed,-⟩
  case inr =>
    simp only [uncurry,from_halt,bind_ok,spec_ok]
    exact WorldEnded.stopped pass4 av failed rfl
  change WorldStorage.directUnitWays _ _ _ = ok (out,t,g) at last
  simp only [WorldStorage.try_ways_eq,last,uncurry,bind_ok]
  cases out <;> simp only [from_halt,bind_ok,spec_ok] <;> exact .granted av live5 pass5 rfl

end Lemma.Size
