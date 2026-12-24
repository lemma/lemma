module
public import Proofs.Query.GraphGivensLoop
public import Proofs.Query.ChosenKeysHost
public import Proofs.Query.RowShapeHost
public import Proofs.Query.RowKeysHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.graph plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}


open Closure QueryWorld QueryHnf Lemma.Machine

/-- All three stages share one allocation history, including shape mismatches
and paths seen during a previous consultation. -/
theorem GraphHost.supplied_rows (hosted : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann)
    (hrep : c.Fits) (hδ : c.δ = δRust) (hcells : heap.cells.val.length ≤ heapRoom)
    (g : eval.query.machine.GivenAt) {Φ : Frame} {fb : Option Expr}
    (hp : ps[g.place.val]? = some ⟨Φ, .given g.label.val fb⟩) {D : Definition} {mm : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member g.label.val = some mm) (rv : Usize) {RV : ReqVal}
    (supplied : g.supplied = some rv) (hreq : c.req (Φ.keyOf g.label.val) = some RV)
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV)
    {b : eval.query.graph.GraphBuilder} {pairs : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b pairs cnt) (seen : eval.paths.PathIndex)
    {ms : List (Usize × Usize)} (hs : IxMap seen ms) (hms : ∀ q ∈ ms, ∃ κ, PathRep heap q.1.val κ)
    (ends : eval.query.graph.Ends)
    (space : 3 * heap.cells.val.length + cnt + 4 ≤ bound) (budget : RV.cost ≤ bound) :
    try_supplied_rows (graphOps host) (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
        (context.DimensionBuffer.Blanket host) W heap b g seen ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,o,i,_) ← try_supplied_rows Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer knownSlot Lemma_irEvalContextSearchBuffer
              Lemma_irEvalContextDimensionBuffer W heap b g seen ends ()
            ok (a,t,o,i)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have hctx := worldRep_ctx hW
  have hnamed : RV.Named := (hrep.2.2.2 _ _ hreq).2
  have small : (bound + 3) * 96 < 2 ^ (m.bits - 1) := by omega
  obtain ⟨pl,place,hfr,-⟩ := spec_imp_exists (place_of_table hW.table hp)
  rw [← hW.nodesEq] at hfr
  simp only [try_supplied_rows,supplied,place,bind_ok]
  refine spec_bind (cache.row_shape hosted.width here paid hW hwf hS hrep hδ
    (by omega) hosted.room cells hfr hD hm hRV hnamed budget) ?_
  rintro ⟨r,w,t⟩ ⟨xs,a,result⟩
  dsimp only at result ⊢
  rcases result with ⟨h1,p1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid a stop rfl
  obtain ⟨⟨d,w1,⟨⟩⟩,plain,meaning,path,eq,hW1⟩ := spec_imp_exists
    (world_shape_spec hW hwf hS (.of_fits hrep) hδ (by have := hosted.room; omega)
      hfr hD hm hRV hnamed)
  dsimp only at eq
  subst w1
  rw [plain,bind_ok] at same
  cases ok_injective same
  simp only [plain,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact .granted a h1 p1 rfl
  | Ok sh =>
    cases sh with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
      exact .granted a h1 p1 rfl
    | true =>
      have hsh : Shape c Φ.instance.definition g.label.val mm.ty RV := meaning.mp rfl
      simp only [bind_ok,ite_true]
      refine WorldEnded.after_writes a paid ?_
      refine spec_bind (hosted.row_keys cache small hwf hcells (by omega) W.ctx
        hW.wfCtx.2.2.2.1.1 hs hms hRV budget h1 p1) ?_
      rintro ⟨r1,s1,t1⟩ ⟨ys,ay,result⟩
      dsimp only at result ⊢
      rcases result with ⟨h2,p2,same⟩ | ⟨reason,rfl,stop,-⟩
      case inr =>
        simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact .stopped p1 ay stop rfl
      obtain ⟨⟨d1,i1,⟨⟩⟩,rows,hout⟩ := spec_imp_exists
        (row_keys_spec hwf W.ctx hW.wfCtx.2.2.2.1.1 hs hms hRV hcells)
      rw [rows,bind_ok] at same
      cases ok_injective same
      simp only [rows,uncurry,bind_ok]
      unfold RowKeysOut at hout
      cases r1 with
      | Err reason =>
        simp only [bind_ok,WorldId.from_err,spec_ok]
        exact .granted ay h2 p2 rfl
      | Ok out =>
        simp only [bind_ok]
        obtain ⟨ms', hix, hms', hlen, hsound, _, _⟩ := hout
        have hnd := hix.nodup
        have hroomms : (ms ++ ms').length ≤ heap.cells.val.length :=
          held_room hnd (fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact hms q hq
            · exact hms' q hq)
        obtain ⟨K, hK, _⟩ := keysRep_of (heap := heap)
          (P := fun k => ReqVal.RowKey RV k) out.val hsound (fun k hk =>
            ⟨no_zero_rowKey hsh hk, by
              obtain ⟨f, -, hpre⟩ := rowKey_iff.mp hk
              exact hpre.ne_nil⟩)
        have E := pEnv_of hwf hctx hW.wfCtx hS
        obtain ⟨pps, I⟩ := worldRep_pathsInv hW1
        have hK' : KeysRep heap (alloc.vec.Vec.deref out).val K := by rw [Lemma.Proofs.deref_val]; exact hK
        have hlenK : (alloc.vec.Vec.deref out).val.length ≤ ms'.length := by
          rw [Lemma.Proofs.deref_val]; exact hlen
        simp only [List.length_append] at hroomms
        refine WorldEnded.after_writes ay p1 ?_
        refine spec_bind (hosted.chosen_keys cache small E I hb (alloc.vec.Vec.deref out)
          hK' ends (by omega) h2 p2) ?_
        rintro ⟨r2,path2,b2,t2⟩ ⟨zs,az,result⟩
        dsimp only at result ⊢
        rcases result with ⟨h3,p3,same⟩ | ⟨reason,rfl,stop,-⟩
        case inr =>
          simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
          exact .stopped p2 az stop rfl
        obtain ⟨⟨d2,i2,g2,⟨⟩⟩,chains,eq,_⟩ := spec_imp_exists
          (chain_keys_spec E I hb (alloc.vec.Vec.deref out) hK' ends
            (by have := hosted.room; omega))
        rw [chains,bind_ok] at same
        cases ok_injective same
        change r2 = .Ok () at eq
        subst r2
        simp only [chains,uncurry,bind_ok,spec_ok]
        exact .granted az h3 p3 rfl

end Lemma.Ir.Execution
