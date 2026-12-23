module
public import Proofs.Query.VisitCall
public import Proofs.Query.FollowWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Machine Follow PlanRoom QueryDepthW.TS

/-- A path visits an application or a supplied row list. Its step reads
nothing, so the current memo suffices even before other paths are visited. -/
theorem checked_path_visit {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : context.Ctx} {h dst : heap.Heap} {memo : outcome.Memo} {np cache : paths.NamedPaths}
    {w : Late.World} {A : Annotations} {es : List Entry} {π : Place} {o : Outcome}
    {p : outcome.Place} {r : core.result.Result outcome.Stepped storage.Stop} {W : Nat}
    (width : m.bits = Usize.numBits)
    (env : Follow.Env w A ctx h) (met : MetMemo w A ctx.program.exprs.nodes.val h memo es)
    (inv : NInv ctx w.ctx h (Memo.ofEntries es) np)
    (agree : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (path : MetPlace w.ctx π) (free : StepFree w.ctx π o) (good : Late.GoodP w A π)
    (room : RuleRoomOk es π h)
    (has : w.ctx.prog.HasExpr π.expr ∨ ∃ u v, π.expr = .sizeOf u v)
    (weighted : ∀ q v, Memo.ofEntries es q = some v → v.listLen * (w.ctx.prog.maxKey + 1) ≤ W)
    (budget : h.cells.val.length + suppliedCost w.ctx π + w.ctx.requestPaths ≤ W)
    (index : w.ctx.requestIndex ≤ W) (program : planWork w.ctx.prog w.ctx.ann ≤ W)
    (layout : StepLayout m.bits [⟨π,o,[]⟩] W)
    (physical : StepBuffers host m state prior)
    (strict : StrictHost host m live) (here : live state prior) (paid : Passed m prior)
    (retains : ∀ next n writes, StepAction host m state prior next π n writes none →
      Passed m (prior ++ writes) → live next (prior ++ writes))
    (plain : np.step ctx h memo p (0#usize) true = ok (r,cache,dst)) :
    let run := stacks.VisitBuffer.Blanket.visit host state ctx h memo np ⟨p,0#usize⟩ true
    (∃ next, run = ok (r,next,dst,cache) ∧ ScanActive m live prior next) ∨
    ∃ reason next part held, run = ok (.Err reason,next,part,held) ∧
      HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧ ScanDenied m prior next reason := by
  obtain ⟨stack,_⟩ : ∃ stack, stacks.PlaceStack.new = ok stack := ⟨_,rfl⟩
  have side := met_side env.fam env.rep met env.small path good room has
  obtain ⟨next,call,rfl | ⟨i,writes,le,action,grants⟩⟩ |
      ⟨reason,next,part,held,call,ext,wf,i,writes,le,action,stop⟩ :=
    checked_visit (p := ⟨p,0#usize⟩) physical width paid stack (env.core met) side
      ⟨met.rep,met.nodup⟩ rep room.1 env.small weighted (parts_room env.rep has) (by omega)
      program (fun q eq => (path.no_lit.1 q eq).elim) ⟨_,here,⟨strict⟩⟩
      (free.2.2 (Memo.ofEntries es)) agree inv.1 (fun _ _ h => h) inv.2.1
      (by omega) (by omega) index plain
  · exact .inl ⟨_,visit_of_step call,.start here paid⟩
  · exact .inl ⟨_,visit_of_step call,_,StepAction.layout (e := ⟨π,o,[]⟩) action layout
      (by simp) le,retains _ _ _ action grants,grants⟩
  · exact .inr ⟨_,_,_,_,visit_of_step call,ext,wf,_,StepAction.layout (e := ⟨π,o,[]⟩)
      action layout (by simp) le,stop⟩

end Lemma.Ir.Execution
