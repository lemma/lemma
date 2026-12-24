module
public import Proofs.Machine.Literals
public import Proofs.Steps.StepName
public import Proofs.Steps.StepChoose

/-! Storage for referring to a value or a member. The checked machine
uses the same ids, reads and suspension cursor as the direct machine. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution
open Lemma.Link Lemma.Ir HeapSpec PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {state : M} {prior : List Event} {h dst : heap.Heap} {memo : outcome.Memo}
    {ctx : context.Ctx} {p : stacks.Pending} {s : stacks.PlaceStack}
    {np : paths.NamedPaths} {keep : Bool} {π : Place} {result : outcome.Stepped}

abbrev referenceCall (host : storage.Storage M) (state : M) (s : stacks.PlaceStack)
    (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (np : paths.NamedPaths) (p : stacks.Pending) (keep : Bool) :=
  stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
    ⟨s,state⟩ ctx h memo np p keep

def Forwarded (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (state : M) (prior : List Event) (s : stacks.PlaceStack) (ctx : context.Ctx)
    (h : heap.Heap) (memo : outcome.Memo) (np : paths.NamedPaths)
    (p : stacks.Pending) (keep : Bool) (expr : Expr) (result : outcome.Stepped)
    (dst : heap.Heap) (resume : M → List Event → Prop) : Prop :=
  ∃ writes, ReferenceWrites host m state prior h expr writes ∧ ∃ next,
    (referenceCall host state s ctx h memo np p keep =
      ok (.Ok result,⟨s,next⟩,dst,np) ∧ resume next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    (∃ reason, referenceCall host state s ctx h memo np p keep =
      ok (.Err reason,⟨s,next⟩,h,np) ∧ GrowthStop m (prior ++ writes) reason)

variable {resume : M → List Event → Prop}

theorem forwarded_reads {expr : Expr} {limit : Nat} {call}
    (b : ForwardBuffer host m state prior)
    (ret : ∀ {t xs}, b.live t xs → resume t xs)
    (size : forwardLimit expr = some limit) (charged : b.Pays 0 limit call result)
    (lift : ∀ r next, call = ok (r,next) →
      referenceCall host state s ctx h memo np p keep = ok (r,⟨s,next⟩,h,np)) :
    Forwarded host m state prior s ctx h memo np p keep expr result h resume := by
  obtain ⟨n,_,le,next,⟨run,alive,paid⟩ | ⟨reason,run,denied⟩⟩ := charged
  · exact ⟨_,.reads size b le,_,.inl ⟨lift _ _ run,ret alive,paid⟩⟩
  · exact ⟨_,.reads size b le,_,.inr ⟨reason,lift _ _ run,denied⟩⟩

theorem forwarded_self (b : ReferenceSupply host m state prior h resume)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p.place π)
    (node : ctx.program.exprs.nodes.val[p.place.expr.val]? = some .SelfInstance)
    (run : steps.step_self h p.place = ok (result,dst)) :
    Forwarded host m state prior s ctx h memo np p keep .self result dst resume := by
  obtain ⟨j,frame,rep⟩ := s1_frame_inst h operand.1
  obtain ⟨id,out,value,_⟩ := s1_value_inst valid room j _ rep
  simp only [steps.step_self,frame,value,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  obtain ⟨buf,back⟩ := b.cell (.Inst j) (.inl ⟨_,rfl⟩)
  refine ⟨_,.address (.inl rfl) buf,?_⟩
  obtain ⟨next,⟨checked,alive,pass⟩ | ⟨reason,checked,stop⟩⟩ :=
    buf.checked width paid (.inl ⟨_,rfl⟩) value
  · exact ⟨next,.inl ⟨by
      simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,frame,heap.Heap.try_inst,checked,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],back alive,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,by
      simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,frame,heap.Heap.try_inst,checked,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩⟩

/-- The selected frame is reused or newly created. In the latter
case no previous memo entry can name a place in that frame. -/
theorem frame_origin {nodes : List ir.program.Node} {es : List Entry}
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (stored : Lists.MemoReads nodes h memo es)
    {j l f x : Usize} (made : h.intern (.FrameRoot j (some l)) = ok (f,dst)) :
    (h.find (.FrameRoot j (some l)) = ok (some f) ∧ dst = h) ∨
    reads.get memo ⟨f,x⟩ = ok none := by
  rcases Replay.intern_ok_shape made with found | ⟨_,more,_⟩
  · exact .inl found
  right
  have inv := Replay.intern_ok_light (Replay.lightInv_of_wf valid) made (by omega)
  have fresh : f.val = h.cells.val.length := by
    rcases inv.2.2.2.2.2.1 with eq | ⟨_,_,eq,_⟩
    · change dst = h at eq
      rw [eq] at more; omega
    · exact eq
  obtain ⟨answer,get,hit⟩ := spec_imp_exists (get_found memo ⟨f,x⟩ stored.1.2)
  cases answer with
  | none => exact get
  | some o =>
    obtain ⟨e,mem,pos,_⟩ := hit o rfl
    have lt := memo_frame_lt stored mem
    rw [pos] at lt
    exact (Nat.ne_of_lt lt fresh).elim

theorem forwarded_name (b : ReferenceSupply host m state prior h resume)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max) {es : List Entry}
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    {l : Usize} {label : Nat}
    (node : ctx.program.exprs.nodes.val[p.place.expr.val]? = some (.Name l))
    (run : steps.step_name ctx h memo p.place l keep = ok (result,dst)) :
    Forwarded host m state prior s ctx h memo np p keep (.name label) result dst resume := by
  unfold steps.step_name at run
  obtain ⟨⟨j,x⟩,target,run⟩ := (bind_eq_ok ..).mp run
  simp only [uncurry,cells.member_place,cells.make_frame,Std.bind_assoc] at run
  obtain ⟨⟨f,out⟩,made,run⟩ := (bind_eq_ok ..).mp run
  simp only [uncurry,bind_ok] at run
  obtain ⟨value,read,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
  rcases frame_origin (x := x) valid room stored made with ⟨found,rfl⟩ | get
  · have reuse : out.try_frame host j (some l) state = ok (.Ok f,out,state) := by
      simp [heap.Heap.try_frame,heap.Heap.try_bare,found]
    obtain ⟨buf,ret⟩ := b.reads
    refine forwarded_reads buf ret (limit := 1) rfl (buf.pass width paid read) ?_
    intro r next call
    simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
      vec_index_ok node,steps.try_step_name,target,reuse,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,call]
  · simp only [reads.pass_with_reads,get,bind_ok,ok.injEq] at read
    subst value
    obtain ⟨buf,back⟩ := b.cell (.FrameRoot j (some l)) (.inr ⟨_,_,rfl⟩)
    refine ⟨_,.address (.inr (.inl ⟨_,rfl⟩)) buf,?_⟩
    obtain ⟨next,⟨checked,alive,pass⟩ | ⟨reason,checked,stop⟩⟩ :=
      buf.checked width paid (.inr ⟨_,_,rfl⟩) made
    · exact ⟨next,.inl ⟨by
        simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
          vec_index_ok node,steps.try_step_name,target,heap.Heap.try_frame,checked,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,steps.try_pass,reads.pass_with_reads,get],back alive,pass⟩⟩
    · exact ⟨next,.inr ⟨reason,by
        simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
          vec_index_ok node,steps.try_step_name,target,heap.Heap.try_frame,checked,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],stop⟩⟩

end Lemma.Machine
