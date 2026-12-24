module
public import Proofs.Query.ClosureSupply
public import Proofs.Query.ClosureProjection
public import Proofs.Query.SizeClose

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

set_option maxHeartbeats 1300000 in
theorem StrictHost.closure_given (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (active : live state prior) (pass : Passed m prior)
    {stride : Usize} (slots : SlotsAt query.machine.GivenAt host m live stride)
    (room : bound + 2 ≤ Usize.max) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (setup : Setup c c.ann) (rep : WorldRep nodes c (wide c) W heap ps)
    (wf : WfHeap nodes heap) (kind : W.kind = .Widening) (hp : PlaceRep nodes heap pi π)
    (few : heap.cells.val.length < bound) (short : mach.out.givens.val.length < bound) (idp : Usize) :
    mach.try_visit_given (paths.PathBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) W heap idp pi state ⦃ r =>
      WorldEnded m live prior id
        (dropClosureHost (mach.try_visit_given Lemma_irEvalPathsPathBuffer
          Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanTypingSlot _) W heap idp pi ()))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have n := rep.nodesEq
  have hlt : pi.expr.val < nodes.length := Lemma.Link.ExprRep.lt hp.2
  have hx : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some nodes[pi.expr.val] := by
    rw [n]; exact List.getElem?_eq_getElem hlt
  unfold dropClosureHost query.machine.Machine.try_visit_given
  simp only [vec_index_ok hx,bind_ok]
  generalize he : nodes[pi.expr.val] = node
  cases node with
  | Given l fb =>
    obtain ⟨inst,instEq,hinst⟩ := spec_imp_exists (gv_frame_instance hp.1)
    obtain ⟨o,arg,_⟩ := spec_imp_exists (gv_instance_argument hinst l)
    simp only [instEq,arg,bind_ok]
    cases o with
    | some t =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
        uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
    | none =>
      obtain ⟨path,pathEq,hpath⟩ := spec_imp_exists (gv_instance_path hinst)
      have hwe : WfExprs nodes := by rw [← n]; exact rep.wfCtx.1.1
      have hl : NatRep l l.val := by
        obtain ⟨l',fb',_,hl⟩ := Lemma.Machine.exprRep_given_node hp.2
          (by rw [List.getElem?_eq_getElem hlt,he])
        exact ⟨rfl,hl.1 ▸ hl.2⟩
      obtain ⟨⟨key,h⟩,push,⟨ext,wf1,len,sm⟩,keyRep⟩ := spec_imp_exists
        (Apply.path_push_grew (Lemma.Machine.gvInternAt_of hwe) (s := .Label l) (g := .label l.val)
          wf (by omega) hpath hl)
      dsimp only at ext wf1 len sm keyRep
      have rep1 := WorldMono.worldRep_mono rep ext wf1 (sm rep.small)
      have frame := heapExtends_frame ext hp.1
      obtain ⟨⟨opn,w,g⟩,supply,_,step,_⟩ := spec_imp_exists
        (CloseCalls.supplies_spec setup rep1 kind wf1 frame hl (by omega))
      obtain ⟨pps,inv⟩ := QueryGraph.worldRep_pathsInv rep1
      have env := QueryGraph.pEnv_of wf1 (QueryGraph.worldRep_ctx rep1) rep1.wfCtx setup
      obtain ⟨xs,ax,mid,ans⟩ := b.closure_supply width active pass few.le (by omega)
        room cells items env inv frame push supply
      simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte,pathEq,bind_ok]
      rcases ans with ⟨extend,here,paid,read⟩ | ⟨reason,dst,extend,stop⟩
      case inr =>
        simp only [extend,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
        exact .stopped pass ax stop rfl
      simp only [extend,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind read ?_
      rintro ⟨res,w1,g1,last⟩ ⟨ys,ay,answer⟩
      dsimp only at answer ⊢
      rcases answer with ⟨here1,paid1,same⟩ | ⟨reason,rfl,stop,-⟩
      case inr =>
        simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact WorldEnded.prepend (.stopped paid ay stop rfl) ax pass
      cases ok_injective same
      obtain ⟨d,defEq,_⟩ := spec_imp_exists (gv_instance_definition
        (heapExtends_instance (heapExtends_trans ext step.heap) hinst))
      obtain ⟨sup,lookup,_⟩ := spec_imp_exists (given_request_lookup wf1 rep1.ctx.2.2.1 keyRep)
      let given : query.machine.GivenAt :=
        { place := idp, «instance» := path, definition := d, label := l,
          fallback := core.option.Option.is_some fb, supplied := sup, «open» := opn }
      obtain ⟨zs,az,finish,out⟩ := slots.write_bounded width here1 paid1 given short room bytes
      simp only [uncurry,bind_ok,defEq,lookup]
      rcases out with ⟨v,store,append,here2,paid2⟩ | ⟨reason,store,stop⟩
      · unfold given at store append
        simp only [store,uncurry,bind_ok,spec_ok]
        refine WorldEnded.prepend (WorldEnded.prepend (.granted az here2 paid2 ?_) ay paid) ax pass
        simp only [Lemma_irEvalStepsApplicationBuffer.extend,push,supply_return supply,
          Lemma_irPlanTypingSlot.store,append,defEq,lookup,uncurry,bind_ok]
      · unfold given at store
        simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact WorldEnded.prepend (WorldEnded.prepend (.stopped paid1 az stop rfl) ay paid) ax pass
  | _ =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl

end Lemma.Ir.Execution
