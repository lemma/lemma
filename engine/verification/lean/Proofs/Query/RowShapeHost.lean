module
public import Proofs.Query.GraphGivens
public import Proofs.Query.KnownPathsChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Machine QueryGraph QueryWorld

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat}

/-- Resolve the paths of a supplied value before testing its shape.
A mismatched value can still have requested storage during either scan. -/
theorem StrictHost.row_shape (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W h ps)
    (hwf : WfHeap nodes h) (hS : Setup c c.ann)
    (hrep : c.Fits) (hδ : c.δ = δRust)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    {frame l rv : Usize} {Φ : Frame} {D : Definition} {decl : MemberDecl}
    (hf : FrameRep W.ctx.program.exprs.nodes.val h frame.val Φ)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some decl)
    {RV : ReqVal} (hRV : ReqValRep W.ctx.request.values.val h rv.val RV)
    (hnamed : RV.Named) (supply : RV.cost ≤ bound) :
    W.try_shape (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
      (context.DimensionBuffer.Blanket host) h frame l rv state ⦃ r =>
        WorldEnded m live prior id
          (do let (a,t,_) ← W.try_shape Lemma_irEvalPathsPathBuffer knownSlot amountDirect
                Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer h frame l rv ()
              ok (a,t)) r ⦄ := by
  obtain ⟨memo,hE⟩ := stepEnvCore_world hW hS (StepInput.of_fits hrep) hδ
  have E := pEnv_of hwf (worldRep_ctx hW) hW.wfCtx hS
  obtain ⟨pps,I⟩ := worldRep_pathsInv hW
  have env := E
  rw [← hW.nodesEq] at env
  unfold eval.query.world.World.try_shape
  refine spec_bind (b.known_paths width here paid env I hRV supply few (by omega) cells) ?_
  rintro ⟨out,W2,t2⟩ ⟨zs,az,result⟩
  dsimp only at result ⊢
  rcases result with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid az stop rfl
  obtain ⟨⟨r,w2,⟨⟩⟩,plain,meaning,p1,eq,_⟩ := spec_imp_exists
    (known_paths_direct E I (by omega) hRV)
  dsimp only at eq
  subst w2
  rw [plain,bind_ok] at same
  cases ok_injective same
  simp only [plain,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok]
  cases out with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted az live2 pass2 rfl
  | Ok known =>
    refine WorldEnded.after_writes az paid ?_
    obtain ⟨names,_,fit⟩ := meaning
    obtain ⟨src,raw,okShape,hbe,atValue,_,_,inspect,_⟩ :=
      shape_of_member_checked hE hf rfl hD hm hRV hnamed
        (names.rep (nodes := W.ctx.program.exprs.nodes.val) (M := Memo.ofEntries []) (F := False) id)
    obtain ⟨_,charge,t3,checked⟩ :=
      inspect.observed b.dimension (.of_fits hrep.1) fit live2 pass2
    simp only [hbe,vec_index_ok atValue,inspect.direct,bind_ok,uncurry]
    rcases checked with ⟨checked,live3,pass3⟩ | ⟨reason,checked,stop⟩
    case inr =>
      simp only [checked,uncurry,bind_ok,spec_ok]
      apply WorldEnded.stopped pass2 charge _ rfl
      rcases stop with ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ <;> exact ⟨bytes,failed⟩
    simp only [checked,uncurry,bind_ok,spec_ok]
    exact .granted charge live3 pass3 rfl

end Lemma.Ir.Execution
