module
public import Proofs.Query.FollowLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Machine Follow PlanRoom PathsSpec Lemma.Link.Lists
open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.TS
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {w : Late.World} {A : Annotations} {es : List Entry} {W K P : Nat}
    {am : alloc.vec.Vec Usize} {rvu lu : Usize} {rv : ReqVal} {np : paths.NamedPaths}
    {p : outcome.Place} {Φ : Frame} {fb : Option Expr} {D : Definition} {member : MemberDecl}

/-- A supplied value is followed once per newly met place. The returned
entries agree with the direct walk in order as well as in content. -/
theorem checked_follow_alone (b : PathStorage host m live w A W P)
    (env : Follow.Env w A ctx h) (met : MetMemo w A ctx.program.exprs.nodes.val h memo es)
    (inv : NInv ctx w.ctx h (Memo.ofEntries es) np)
    (agree : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann)
    (input : Sup w A ctx h p lu rvu Φ fb D member rv)
    (cost : MetCost w A K) (maxEntries : MetMax w A P) (supply : rv.cost ≤ W)
    (space : h.cells.val.length + 3 * w.ctx.requestPaths + 1 + (P + 1 - es.length) * K ≤ W)
    (weighted : ∀ π o, MetPlace w.ctx π → StepFree w.ctx π o → Late.GoodP w A π →
      Late.Rooted w A π → o.listLen * (w.ctx.prog.maxKey + 1) ≤ W)
    (active : ScanActive m live prior state) :
    paths.try_follow_alone (stacks.VisitBuffer.Blanket host) (paths.PathBuffer.Blanket host)
      (plan.typing.Slot.Blanket given.KnownPath host) (plan.typing.Slot.Blanket paths.Found host)
      (steps.ApplicationBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket outcome.Place host) (context.DimensionBuffer.Blanket host)
      (plan.typing.Slot.Blanket Usize host) (context.SearchBuffer.Blanket host)
      ctx h np memo p (lu,rvu) state ⦃ r =>
        (paths.follow_alone ctx h np memo p (lu,rvu) = ok (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ∧
          ScanActive m live prior r.2.2.2.2) ∨
        ∃ reason, r.1 = .Err reason ∧ ScanDenied m prior r.2.2.2.2 reason ⦄ := by
  obtain ⟨xs,ax,here,paid⟩ := active
  have bytes : W * 8 < 2 ^ (m.bits - 1) := by have := b.cells; omega
  obtain ⟨decision,tree,fit⟩ := spec_imp_exists (tree_room_spec input.val)
  obtain ⟨writes,charge,t,run⟩ := b.strict.tree_room b.width here paid input.val supply tree
  unfold paths.follow_alone paths.try_follow_alone
  rcases run with ⟨checked,alive,passed⟩ | ⟨reason,checked,stop⟩
  case inr =>
    simp only [checked,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,ScanDenied.extend ax ⟨_,charge.layout le_rfl bytes,stop⟩⟩
  unfold request.Request.tree_room at tree
  obtain ⟨⟨_,⟨⟩⟩,check,eq⟩ := (bind_eq_ok ..).mp tree
  cases ok_injective eq
  simp only [checked,check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .inl ⟨trivial,ScanActive.extend ax ⟨_,charge.layout le_rfl bytes,alive,passed⟩⟩
  | Ok u =>
  obtain ⟨am,_,collect,_,_⟩ := try_amounts_ok input.val fit
  have plain : ctx.request.amounts rvu = ok am := by
    simp only [request.Request.amounts,collect,bind_ok,uncurry]
  obtain ⟨ys,bill,t1,response⟩ := b.strict.amount_ids b.width alive passed input.val fit supply plain
  rcases response with ⟨ids,current,paid1⟩ | ⟨why,ids,stop⟩
  case inr =>
    simp only [ids,bind_ok,uncurry,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,ScanDenied.extend ax (ScanDenied.extend (charge.layout le_rfl bytes)
      ⟨_,bill.layout le_rfl bytes,stop⟩)⟩
  have stage : ScanActive m live prior t1 := ScanActive.extend ax (ScanActive.extend
    (charge.layout le_rfl bytes) ⟨_,bill.layout le_rfl bytes,current,paid1⟩)
  simp only [ids,collect,bind_ok,uncurry]
  refine spec_bind (checked_follow_rounds b env met inv agree input fit plain cost maxEntries
    space weighted stage) ?_
  rintro ⟨res,h1,np1,memo1,s⟩ (⟨rounds,ready,held⟩ | ⟨reason,rfl,stop⟩)
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,stop⟩
  dsimp only at rounds ready held
  simp only [rounds,bind_ok,uncurry]
  cases res with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .inl ⟨trivial,ready⟩
  | Ok known =>
  obtain ⟨wf,rep,ys,model,len,pathsHeld,F,full⟩ := held known rfl
  obtain ⟨guard,allowed,_⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len h1.cells))
  simp only [allowed,bind_ok]
  cases guard with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .inl ⟨trivial,ready⟩
  | Ok u =>
  obtain ⟨size,reads,_⟩ := reads_room_budget wf rep fit plain full (fun _ _ h => h)
    (refReads := List.replicate rv.cost ⟨Φ, .given lu.val fb⟩)
    (fun _ ns h => by rw [List.length_replicate]; exact (knownLens_sum h).trans (pathsRead_cost rv))
  simp only [reads,bind_ok]
  cases size with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .inl ⟨trivial,ready⟩
  | Ok u =>
  obtain ⟨dense,word,entries,slots,fresh,initial,cellRoom,indexRoom⟩ := b.entries
  obtain ⟨events,layout,live1,pass⟩ := ready
  have count := model.length_le maxEntries
  simp only [bind_ok]
  refine spec_bind (checked_met_on entries fresh slots b.width live1 pass env.wf.1.1 wf model
    len pathsHeld initial (lt_of_le_of_lt (Nat.mul_le_mul_right _ count) cellRoom)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 count)) indexRoom)) ?_
  rintro ⟨v,t2⟩ (⟨dst,_,rfl,kept,direct,_⟩ | ⟨reason,rfl,stop⟩)
  · simp only [direct,uncurry,bind_ok,spec_ok]
    exact .inl ⟨trivial,ScanActive.extend layout kept⟩
  · simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,ScanDenied.extend layout stop⟩

end Lemma.Ir.Execution
