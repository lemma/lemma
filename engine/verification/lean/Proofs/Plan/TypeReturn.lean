module
public import Proofs.Plan.InferenceMemoRoom
public import Proofs.Plan.TypeTurn

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

variable {index : Option eval.table.KeyTable} {rp : ir.program.Program}
  {t mid out : Typer} {top cur : Usize} {f child parent : Frame}
  {stack : alloc.vec.Vec Frame} {value : Option ir.syntax.Ty}

structure MemoReturn (rp : ir.program.Program) (mid out : Typer) (f : Frame)
    (value : Option ir.syntax.Ty) : Prop where
  rows : TypeRows mid.memo.index rp.exprs.nodes.val.length mid.memo.rows.val.length
  inside : f.expr.val < rp.exprs.nodes.val.length
  room : ∀ v, memoAt mid.memo f.expr.val = some v → v.val.length < Usize.max
  nodes : 64 * rp.exprs.nodes.val.length ≤ Usize.max
  bound : ∀ v, memoAt mid.memo f.expr.val = some v → v.val.length ≤ 2 * Ir.nodeLimit + 1
  cached : CachedRoom value
  write : directRemember mid f.expr f.scope value () = ok (.Ok (),out,())

def memoEvents (s : InferenceLayout) (mid : Typer) (f : Frame) (value : Option ir.syntax.Ty) :=
  s.copies.sizes.cached value ++
    recordEvents mid.memo f.expr s.memo s.word s.entry s.row s.result

theorem MemoReturn.layout (result : MemoReturn rp mid out f value)
    {s : InferenceLayout} (fit : s.Fits) : Addressable 64 (memoEvents s mid f value) :=
  Addressable.append (result.cached s)
    (record_layout fit result.rows result.nodes result.inside result.bound)

theorem MemoReturn.checked {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {s : InferenceLayout}
    (result : MemoReturn rp mid out f value) {parent : Frame} (physical : TurnSpace host m live s prior stack mid.memo f.expr parent value true)
    (here : live state prior) (passed : Passed m prior) :
    let history := prior ++ memoEvents s mid f value
    let call := Typer.try_remember (InferenceBuffer.Blanket host)
      (Slot.Blanket (Usize × Option ir.syntax.Ty) host)
      (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
      (TableBuffer.Blanket ir.syntax.KeyPart host) mid f.expr f.scope value state
    ∃ next, (call = ok (.Ok (),out,next) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,mid,next) ∧ SC.WriteStop m history reason := by
  dsimp only [memoEvents]
  rw [← List.append_assoc]
  obtain ⟨next,⟨actual,write,run,alive,pass⟩ | ⟨reason,run,deny⟩⟩ :=
    checked_remember (scope := f.scope) value physical.table physical.copies here passed
      (fun _ valid => physical.rows valid) result.rows rp.exprs.nodes.property
      result.inside result.room
  · rw [result.write] at write
    obtain rfl : out = actual := (Prod.mk.inj (Prod.mk.inj (ok_injective write)).2).1
    exact ⟨next,.inl ⟨run,alive,pass⟩⟩
  · refine ⟨next,.inr ⟨reason,run,?_⟩⟩
    cases reason with
    | Index => exact False.elim deny
    | Layout =>
      obtain ⟨bytes,stop⟩ := deny
      exact ⟨bytes,.inr ⟨rfl,stop⟩⟩
    | Refused =>
      obtain ⟨bytes,stop⟩ := deny
      exact ⟨bytes,.inl ⟨rfl,stop⟩⟩

theorem turn_root (start : TurnStart t index rp stack top 0#usize f mid (.Done value))
    (result : MemoReturn rp mid out f value) :
    TurnWrites t index rp stack top out stack 0#usize value := by
  refine start.finish f value true (fun s => memoEvents s mid f value)
    (fun s fit => result.layout fit) ?_
  intro s M host m live state current prior physical run ready passStep
  unfold TurnResult
  obtain ⟨next,⟨write,alive,pass⟩ | ⟨reason,write,deny⟩⟩ := result.checked physical ready passStep
  · exact ⟨next,.inl ⟨by simp [turnWith,Typer.try_turn,start.sub,start.get,run,
      write,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
  · exact ⟨next,.inr ⟨reason,mid,stack,by simp [turnWith,Typer.try_turn,start.sub,start.get,
      run,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],deny⟩⟩

theorem turn_parent (start : TurnStart t index rp stack top cur f mid (.Done value))
    (result : MemoReturn rp mid out f value) (active : cur ≠ 0#usize)
    {i : Usize} (sub : cur - 1#usize = ok i) {back : Frame → alloc.vec.Vec Frame}
    (get : stack.index_mut_usize i = ok (parent,back))
    (count : parent.kids.val.length ≤ Ir.nodeLimit)
    (small : parent.kids.val.length < Usize.max)
    (direct : directDeliver parent value () = ok (.Ok (),child,())) :
    TurnWrites t index rp stack top out (back child) cur none := by
  refine start.finish parent value true (fun s => memoEvents s mid f value ++ childEvents s parent value)
    (fun s fit => (result.layout fit).append (fit.operand count _ _)) ?_
  intro s M host m live state current prior physical run ready passStep
  unfold TurnResult
  rw [← List.append_assoc]
  obtain ⟨after,⟨write,alive,pass⟩ | ⟨reason,write,deny⟩⟩ := result.checked physical ready passStep
  · obtain ⟨next,⟨deliver,valid,granted⟩ | ⟨reason,deliver,deny⟩⟩ :=
      checked_deliver (physical.operands alive) alive pass physical.table.width small direct
    · exact ⟨next,.inl ⟨by simp [turnWith,Typer.try_turn,start.sub,start.get,run,
        write,active,sub,get,deliver,uncurry,core.result.Result.Insts.CoreOpsTry.branch],valid,granted⟩⟩
    · exact ⟨next,.inr ⟨reason,out,back parent,by simp [turnWith,Typer.try_turn,start.sub,start.get,
        run,write,active,sub,get,deliver,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],deny⟩⟩
  · exact ⟨after,.inr ⟨reason,mid,stack,by simp [turnWith,Typer.try_turn,start.sub,start.get,
      run,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],SC.WriteStop.append deny _⟩⟩

end Lemma.Link.PlanRoom
