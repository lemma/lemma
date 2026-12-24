module
public import Proofs.Query.FollowVisit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Machine Follow PlanRoom PathsSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {w : Late.World} {A : Annotations} {es : List Entry} {W : Nat}
    {am : alloc.vec.Vec Usize} {rvu lu : Usize} {rv : ReqVal}
    {p : outcome.Place} {Φ : Frame} {fb : Option Expr} {D : Definition} {member : MemberDecl}

/-- The query uses the same path cache and flat request as evaluation. -/
theorem checked_path_amounts (b : StrictHost host m live)
    (env : Follow.Env w A ctx h) (met : MetMemo w A ctx.program.exprs.nodes.val h memo es)
    {paths0 dst : paths.Paths} {ps : List Usize} (inv : PathsInv ctx h w.ctx paths0 ps)
    {empty known : given.KnownPaths} (create : given.KnownPaths.new = ok empty)
    (rep : ReqValRep ctx.request.values.val h rvu.val rv) (fit : ReqStepRoom rv)
    (collect : ctx.request.amounts rvu = ok am) (room : HeapStepRoom h)
    (cells : (h.cells.val.length + 4) * 96 < 2 ^ (m.bits - 1))
    (ordinary : paths0.know_amounts ctx h empty (alloc.vec.Vec.deref am) = ok (dst,known))
    (active : ScanActive m live prior state) :
    let run := paths.Paths.try_know_amounts (paths.PathBuffer.Blanket host)
      (plan.typing.Slot.Blanket given.KnownPath host) paths0 ctx h empty (alloc.vec.Vec.deref am) state
    (∃ next, run = ok (.Ok (),dst,known,next) ∧ KnownNamed w.ctx h known rv ∧
      ScanActive m live prior next) ∨ ∃ reason next cache partialPaths,
      run = ok (.Err reason,cache,partialPaths,next) ∧ ScanDenied m prior next reason := by
  obtain ⟨xs,ax,here,paid⟩ := active
  have model := env.core met
  obtain ⟨start,fresh,base⟩ := KnownBase.new (c := w.ctx) (heap := h)
  rw [create] at fresh
  cases ok_injective fresh
  obtain ⟨writes,charge,next,cache,more,walk⟩ := b.resolve_amounts here paid
    ⟨env.wf.2.2.1,gvCtxAgree model,env.ctxRep.2.2.1⟩ inv base
    (by have := room.slack; omega) rep fit collect
  have space := charge.layout (work := h.cells.val.length + 1) le_rfl cells
  rcases walk with ⟨call,plain,names,ready,pass⟩ | ⟨reason,call,stop⟩
  · rw [ordinary] at plain
    cases ok_injective plain
    exact .inl ⟨_,call,names,.extend ax ⟨_,space,ready,pass⟩⟩
  · exact .inr ⟨_,_,_,_,call,ScanDenied.extend ax ⟨_,space,stop⟩⟩

/-- Shape checking precedes route construction even when the member has
no usable value. The checked call preserves the decision and the prefix. -/
theorem checked_path_shape (b : StrictHost host m live)
    (env : Follow.Env w A ctx h) (met : MetMemo w A ctx.program.exprs.nodes.val h memo es)
    (input : Sup w A ctx h p lu rvu Φ fb D member rv)
    {known : given.KnownPaths} (names : KnownNamed w.ctx h known rv) (fit : ReqStepRoom rv)
    {shaped : Bool} (ordinary : given.shape_of_member ctx h p.frame lu rvu known = ok shaped)
    (active : ScanActive m live prior state) :
    ∃ src raw, given.supplied_member ctx h p.frame lu = ok src ∧
      ctx.request.values.val[rvu.val]? = some raw ∧
      let run := given.try_shape_top (context.DimensionBuffer.Blanket host) ctx known src raw state
      (∃ next, run = ok (.Ok shaped,next) ∧ ScanActive m live prior next) ∨
      ∃ reason next, run = ok (.Err reason,next) ∧ ScanDenied m prior next reason := by
  obtain ⟨xs,ax,here,paid⟩ := active
  have model := env.core met
  have named : rv.Named := (model.2.2.1.2.2.1.2 _ _ input.req).2
  obtain ⟨src,raw,valid,read,atIndex,_,_,inspect,_⟩ :=
    shape_of_member_checked model input.rep.1 rfl input.definition input.member input.val named
      (names.rep (F := False) id)
  simp [given.shape_of_member,read,vec_index_ok atIndex,given.shape_top,inspect.direct,
    given.direct_shape,uncurry] at ordinary
  subst shaped
  refine ⟨src,raw,read,atIndex,?_⟩
  obtain ⟨writes,space,next,decision⟩ :=
    inspect.observed b.dimension model.2.2.1.2.2.2.1 fit here paid
  rcases decision with ⟨call,ready,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨_,call,.extend ax ⟨_,space,ready,pass⟩⟩
  · refine .inr ⟨_,_,call,ScanDenied.extend ax ⟨_,space,?_⟩⟩
    rcases stop with ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ <;> exact ⟨bytes,failed⟩

/-- Resolving a supplied route may extend the heap before the walk requests
a missing place. A refusal retains the actual prefix of both structures. -/
theorem checked_path_route (b : StrictHost host m live) (width : m.bits = Usize.numBits)
    {c : Ctx} {np dst : paths.NamedPaths} {out : heap.Heap} {valid : Bool}
    {known : given.KnownPaths} {answer : core.result.Result given.KnownPaths outcome.Place}
    (routes : Routed c h.cells.val.length ctx h memo np valid known answer dst out)
    (bound : h.cells.val.length ≤ W)
    (room : h.cells.val.length + c.requestPaths ≤ W + np.found.val.length)
    (cells : (W + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 (W + 1) * 16 < 2 ^ (m.bits - 1))
    (active : ScanActive m live prior state) :
    let run := paths.NamedPaths.try_known_value (plan.premises.TableBuffer.Blanket outcome.Place host)
      (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket paths.Found host)
      (steps.ApplicationBuffer.Blanket host) (Lemma.eval.cells.FrameBuffer.Blanket host)
      np ctx h memo valid known state
    (∃ next, run = ok (.Ok answer,dst,out,next) ∧ ScanActive m live prior next) ∨
    ∃ reason next held part, run = ok (.Err reason,held,part,next) ∧
      HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧ ScanDenied m prior next reason := by
  obtain ⟨xs,ax,here,paid⟩ := active
  obtain ⟨next,⟨call,writes,charge,ready,pass⟩ | ⟨reason,held,part,call,⟨_,charge,stop⟩,ext,wf⟩⟩ :=
    routes (checkedRoutes b width (prior ++ xs) _ _ bound) (state := state)
      (checkedFind b width _ _ _ bound) bound room
      ⟨[],.empty,by simpa using here,by simpa using paid⟩
  · exact .inl ⟨_,call,.extend ax ⟨_,charge.layout le_rfl cells items,ready,pass⟩⟩
  · exact .inr ⟨_,_,_,_,call,ext,wf,ScanDenied.extend ax ⟨_,charge.layout le_rfl cells items,stop⟩⟩

end Lemma.Ir.Execution
