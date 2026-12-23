module
public import Proofs.Query.FollowRound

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

def FollowedPaths (w : Late.World) (A : Annotations) (ctx : context.Ctx) (h : heap.Heap)
    (memo : outcome.Memo) (rvu : Usize) (rv : ReqVal) (known : given.KnownPaths) : Prop :=
  WfHeap ctx.program.exprs.nodes.val h ∧ ReqValRep ctx.request.values.val h rvu.val rv ∧
  ∃ ys, MetMemo w A ctx.program.exprs.nodes.val h memo ys ∧ ys.length ≤ stepRoom ∧
    KnownHeld ctx.program.exprs.nodes.val h w.ctx (Memo.ofEntries ys) known ∧
    ∃ F, KnownFull ctx.program.exprs.nodes.val h w.ctx (Memo.ofEntries ys) F known rv

private def remainder (ctx : context.Ctx) (p : outcome.Place) (lu rvu : Usize)
    (am : alloc.vec.Vec Usize) (h : heap.Heap) (np : paths.NamedPaths) (memo : outcome.Memo)
    (known : given.KnownPaths) (more : Bool) :=
  paths.follow_rounds_loop Lemma_irEvalStacksVisitBuffer Lemma_irEvalPathsPathBuffer
    (Lemma_irPlanTypingSlot given.KnownPath) (Lemma_irPlanTypingSlot paths.Found)
    Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
    (Lemma_irPlanPremisesTableBuffer outcome.Place) Lemma_irEvalContextDimensionBuffer
    ctx.program ctx.annotations ctx.tables ctx.request h np memo p (lu,rvu)
    (alloc.vec.Vec.deref am) () known more

/-- Each continuation adds a distinct memo entry. Only the remaining
entries can be charged after that point. -/
theorem checked_follow_rounds (b : PathStorage host m live w A W P)
    (env : Follow.Env w A ctx h) (met : MetMemo w A ctx.program.exprs.nodes.val h memo es)
    (inv : NInv ctx w.ctx h (Memo.ofEntries es) np)
    (agree : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann)
    (input : Sup w A ctx h p lu rvu Φ fb D member rv)
    (fit : ReqStepRoom rv) (collect : ctx.request.amounts rvu = ok am)
    (cost : MetCost w A K) (maxEntries : MetMax w A P)
    (space : h.cells.val.length + 3 * w.ctx.requestPaths + 1 + (P + 1 - es.length) * K ≤ W)
    (weighted : ∀ π o, MetPlace w.ctx π → StepFree w.ctx π o → Late.GoodP w A π →
      Late.Rooted w A π → o.listLen * (w.ctx.prog.maxKey + 1) ≤ W)
    (active : ScanActive m live prior state) :
    paths.follow_rounds (stacks.VisitBuffer.Blanket host) (paths.PathBuffer.Blanket host)
      (plan.typing.Slot.Blanket given.KnownPath host) (plan.typing.Slot.Blanket paths.Found host)
      (steps.ApplicationBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket outcome.Place host) (context.DimensionBuffer.Blanket host)
      ctx h np memo (p,(lu,rvu),alloc.vec.Vec.deref am) state ⦃ r =>
        (paths.follow_rounds Lemma_irEvalStacksVisitBuffer Lemma_irEvalPathsPathBuffer
          (Lemma_irPlanTypingSlot given.KnownPath) (Lemma_irPlanTypingSlot paths.Found)
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanPremisesTableBuffer outcome.Place) Lemma_irEvalContextDimensionBuffer
          ctx h np memo (p,(lu,rvu),alloc.vec.Vec.deref am) () =
          ok (r.1,r.2.1,r.2.2.1,r.2.2.2.1,()) ∧ ScanActive m live prior r.2.2.2.2 ∧
          ∀ known, r.1 = .Ok known → FollowedPaths w A ctx r.2.1 r.2.2.2.1 rvu rv known) ∨
        ∃ reason, r.1 = .Err reason ∧ ScanDenied m prior r.2.2.2.2 reason ⦄ := by
  obtain ⟨initial,create,_⟩ := KnownBase.new (c := w.ctx) (heap := h)
  simp only [paths.follow_rounds,uncurry,create,bind_ok]
  let rest := remainder ctx p lu rvu am
  unfold paths.follow_rounds_loop
  apply loop.spec_decr_nat
    (measure := fun s : heap.Heap × paths.NamedPaths × outcome.Memo × M × given.KnownPaths × Bool =>
      (if s.2.2.2.2.2 then 1 else 0) + (P - s.2.2.1.entries.val.length))
    (inv := fun s => ScanActive m live prior s.2.2.2.1 ∧
      rest h np memo initial true = rest s.1 s.2.1 s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 ∧
      (s.2.2.2.2.2 = true → Follow.Env w A ctx s.1 ∧ Sup w A ctx s.1 p lu rvu Φ fb D member rv ∧
        ∃ ys, MetMemo w A ctx.program.exprs.nodes.val s.1 s.2.2.1 ys ∧
        NInv ctx w.ctx s.1 (Memo.ofEntries ys) s.2.1 ∧
        s.1.cells.val.length + 3 * w.ctx.requestPaths + 1 + (P + 1 - ys.length) * K ≤
          W + s.2.1.found.val.length) ∧
      (s.2.2.2.2.2 = false → FollowedPaths w A ctx s.1 s.2.2.1 rvu rv s.2.2.2.2.1))
  swap
  · exact ⟨active,rfl,(fun _ => ⟨env,input,es,met,inv,space.trans (Nat.le_add_right _ _)⟩),
      fun no => by cases no⟩
  rintro ⟨h1,np1,memo1,t,known,more⟩ ⟨current,equal,ready,done⟩
  dsimp only at current equal ready done
  have eq := congrArg id equal
  change _ = paths.follow_rounds_loop .. at eq
  unfold paths.follow_rounds_loop at eq
  rw [loop.eq_def] at eq
  dsimp only at eq
  unfold paths.follow_rounds_loop.body at eq ⊢
  cases more with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok] at eq ⊢
    exact .inl ⟨eq,current,by rintro _ h; cases h; exact done rfl⟩
  | true =>
  obtain ⟨env1,input1,ys,met1,inv1,budget⟩ := ready rfl
  have count := met1.length_le maxEntries
  have room : h1.cells.val.length + 2 * w.ctx.requestPaths + 1 + K ≤ W := by
    have := inv1.2.2
    have := Nat.mul_le_mul_right K (show 1 ≤ P + 1 - ys.length by omega)
    omega
  have weights : ∀ q v, Memo.ofEntries ys q = some v → v.listLen * (w.ctx.prog.maxKey + 1) ≤ W := by
    intro q v lookup
    obtain ⟨e,mem,rfl,rfl⟩ := kd_ofEntries_exists lookup
    exact weighted _ _ (met1.met e mem).1 (met1.met e mem).2 (met1.good e mem).1 (met1.good e mem).2
  simp only [↓reduceIte] at eq ⊢
  refine spec_bind (checked_follow_round b env1 met1 inv1 agree input1 fit collect cost room
    weights maxEntries known current) ?_
  rintro ⟨res,np2,h2,memo2,known2,u⟩ (⟨plain,paid⟩ | ⟨reason,rfl,stop⟩)
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact .inr ⟨_,rfl,stop⟩
  dsimp only at plain paid
  obtain ⟨_,ordinary,post⟩ := spec_imp_exists (follow_round_spec env1 input1 fit collect met1 inv1 known)
  rw [plain] at ordinary
  cases ok_injective ordinary
  obtain ⟨⟨ext,wf,small⟩,result,charge⟩ := post
  simp only at ext wf small result charge
  rw [plain] at eq
  cases res with
  | Err reason =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok] at eq ⊢
    exact .inl ⟨eq,paid,fun _ h => by cases h⟩
  | Ok again =>
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok] at eq ⊢
  cases again with
  | false =>
    obtain ⟨len,rfl,_,full,held⟩ := result
    exact ⟨⟨paid,eq,(fun no => by cases no),fun _ =>
      ⟨wf,(input1.mono ext).val,_,met1.mono ext,len,held,_,full⟩⟩,by simp⟩
  | true =>
    obtain ⟨_,e,met2,inv2⟩ := result
    have longer := met2.length_le maxEntries
    have len := met1.rep.1.length_eq
    have len2 := met2.rep.1.length_eq
    simp only [List.length_append,List.length_singleton] at longer len2
    refine ⟨⟨paid,eq,(fun _ => ⟨env1.mono ext wf small,input1.mono ext,_,met2,inv2,?_⟩),
      fun no => by cases no⟩,?_⟩
    · have hcharge := (charge K cost).1
      rw [show P + 1 - ys.length = P + 1 - (ys ++ [e]).length + 1 by simp; omega,
        Nat.succ_mul _ K] at budget
      omega
    · simp only [↓reduceIte]
      omega

end Lemma.Ir.Execution
