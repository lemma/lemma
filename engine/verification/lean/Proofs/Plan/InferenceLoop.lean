module
public import Proofs.Plan.TypingMachineLoop

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

theorem next_inference {M : Type} (buf : InferenceBuffer M)
    (nodes : Slot M ScopeNode) (tys : Slot M ir.syntax.Ty) (frames : Slot M Frame) (results : Slot M (Usize × Option ir.syntax.Ty))
    (ids : TableBuffer M Usize) (ds : TableBuffer M (Usize × I64)) (keys : TableBuffer M ir.syntax.KeyPart)
    (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (state : M) (stack : alloc.vec.Vec Frame) (top : Usize)
    (answer : core.result.Result (Option ir.syntax.Ty) eval.storage.Stop) :
    Typer.try_least_loop buf nodes tys frames results ids ds keys t index rp state stack top answer = (do
      let action ← Typer.try_least_loop.body buf nodes tys frames results ids ds keys index rp
        t state stack top answer
      match action with
      | .cont (t',state',stack',top',answer') =>
        Typer.try_least_loop buf nodes tys frames results ids ds keys t' index rp state' stack' top' answer'
      | .done result => ok result) := by
  unfold Typer.try_least_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

abbrev InferenceCall := ∀ (M : Type), eval.storage.Storage M → M →
  Result (core.result.Result (Option ir.syntax.Ty) eval.storage.Stop × Typer × M)

structure InferenceWrites (call : InferenceCall) (out : Typer) (value : Option ir.syntax.Ty) : Prop where
  scheduled : ∀ s : InferenceLayout, ∃ events : List Event,
    (s.Fits → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    InferenceHost host m live s → live state prior → Passed m prior →
    ∃ next, (call M host state = ok (.Ok value,out,next) ∧
        live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', call M host state = ok (.Err reason,t',next) ∧
        SC.WriteStop m (prior ++ events) reason
  observed : ∀ {s : InferenceLayout} {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    TurnHost host m live s → live state prior → Passed m prior →
    ∃ events : List Event, (s.Fits → Addressable 64 events) ∧
    ∃ next, (call M host state = ok (.Ok value,out,next) ∧
        live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason t', call M host state = ok (.Err reason,t',next) ∧
        SC.WriteStop m (prior ++ events) reason

theorem InferenceWrites.fixed {call : InferenceCall} {out : Typer} {value : Option ir.syntax.Ty}
    (write : ∀ s : InferenceLayout, ∃ events : List Event,
      (s.Fits → Addressable 64 events) ∧
      ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
        {live : M → List Event → Prop} {state : M} {prior : List Event},
      BinderHost host m live s.copies → m.bits = Usize.numBits → live state prior → Passed m prior →
      ∃ next, (call M host state = ok (.Ok value,out,next) ∧
          live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
        ∃ reason t', call M host state = ok (.Err reason,t',next) ∧
          SC.WriteStop m (prior ++ events) reason) :
    InferenceWrites call out value := by
  constructor
  · intro s
    obtain ⟨events,fit,run⟩ := write s
    exact ⟨events,fit,fun physical => run physical.copies physical.table.index.width⟩
  · intro s M host m live state prior physical here passed
    obtain ⟨events,fit,run⟩ := write s
    exact ⟨events,fit,run physical.copies physical.width here passed⟩

def LoopWrites (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (stack : alloc.vec.Vec Frame) (top : Usize) (answer : Option ir.syntax.Ty) :=
  InferenceWrites fun _ host state => inferLoopWith host t index rp state stack top (.Ok answer)

variable {index : Option eval.table.KeyTable} {rp : ir.program.Program}
  {t mid out : Typer} {top cursor : Usize}
  {stack frames : alloc.vec.Vec Frame} {answer value result : Option ir.syntax.Ty}

theorem loop_done (inactive : ¬ top > 0#usize) :
    LoopWrites t index rp stack top answer t answer := by
  apply InferenceWrites.fixed
  intro s
  refine ⟨[],by simp [Addressable],?_⟩
  intro M host m live state prior copies width here passed
  refine ⟨state,.inl ⟨?_,by simpa using here,by simpa using passed⟩⟩
  dsimp only [inferLoopWith]
  rw [next_inference]
  simp [Typer.try_least_loop.body,inactive]

/-- On a denied turn the Rust loop sets the cursor to zero and returns
the same reason and host. No subsequent turn is started. -/
theorem loop_advance (active : top > 0#usize)
    (first : TurnWrites t index rp stack top mid frames cursor value)
    (tail : LoopWrites mid index rp frames cursor value out result) :
    LoopWrites t index rp stack top answer out result := by
  constructor
  · intro s
    obtain ⟨xs,left,turn⟩ := first.scheduled s
    obtain ⟨ys,right,rest⟩ := tail.scheduled s
    refine ⟨xs ++ ys,fun fit => Addressable.append (left fit) (right fit),?_⟩
    intro M host m live state prior physical here passed
    rw [← List.append_assoc]
    obtain ⟨after,⟨step,alive,pass⟩ | ⟨reason,t',stopped,step,deny⟩⟩ := turn physical here passed
    · dsimp only [inferLoopWith]
      unfold turnWith at step
      rw [next_inference]
      simp only [Typer.try_least_loop.body,active,ite_true,step,bind_ok,uncurry]
      exact rest physical alive pass
    · refine ⟨after,.inr ⟨reason,t',?_,deny.append ys⟩⟩
      dsimp only [inferLoopWith]
      unfold turnWith at step
      rw [next_inference]
      simp only [Typer.try_least_loop.body,active,ite_true,step,bind_ok,uncurry]
      rw [next_inference]
      simp [Typer.try_least_loop.body]
  · intro s M host m live state prior physical here passed
    obtain ⟨xs,left,after,⟨step,alive,pass⟩ | ⟨reason,t',stopped,step,deny⟩⟩ :=
      first.observed physical here passed
    · obtain ⟨ys,right,rest⟩ := tail.observed physical alive pass
      refine ⟨xs ++ ys,fun fit => (left fit).append (right fit),?_⟩
      rw [← List.append_assoc]
      dsimp only [inferLoopWith]
      unfold turnWith at step
      rw [next_inference]
      simp only [Typer.try_least_loop.body,active,ite_true,step,bind_ok,uncurry]
      exact rest
    · refine ⟨xs,left,after,.inr ⟨reason,t',?_,deny⟩⟩
      dsimp only [inferLoopWith]
      unfold turnWith at step
      rw [next_inference]
      simp only [Typer.try_least_loop.body,active,ite_true,step,bind_ok,uncurry]
      rw [next_inference]
      simp [Typer.try_least_loop.body]

def LeastWrites (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (scope expr : Usize) :=
  InferenceWrites fun _ host state => inferWith host t index rp scope expr state

theorem least_hit {scope expr : Usize} (copy : CachedRoom value)
    (hit : directRecall t expr scope () = ok (.Ok (some value),())) :
    LeastWrites t index rp scope expr t value := by
  apply InferenceWrites.fixed
  intro s
  refine ⟨s.copies.sizes.cached value,fun _ => copy s,?_⟩
  intro M host m live state prior copies width here passed
  obtain ⟨next,good | ⟨reason,run,stop⟩⟩ := checked_inference_hit (index := index) (rp := rp)
    copies here passed width hit
  · exact ⟨next,.inl good⟩
  · exact ⟨next,.inr ⟨reason,t,run,stop⟩⟩

theorem least_miss {scope expr : Usize} {root : Frame}
    (miss : Typer.recorded t expr scope = ok none)
    (make : t.frame rp expr scope = ok root)
    (contents : stack.val = [root])
    (loop : LoopWrites t index rp stack 1#usize none out result) :
    LeastWrites t index rp scope expr out result := by
  constructor
  · intro s
    obtain ⟨xs,tail,rest⟩ := loop.scheduled s
    refine ⟨frameWrite s.stack s.frame.val 0 0 ++ xs,
      fun fit => Addressable.append (fit.frame (Nat.zero_le _)) (tail fit),?_⟩
    intro M host m live state prior physical here passed
    rw [← List.append_assoc]
    obtain ⟨after,⟨frames,eq,call,alive,pass⟩ | ⟨reason,call,deny⟩⟩ :=
      checked_inference_miss (index := index) (physical.frames _ here) here passed
        physical.table.index.width miss make
    · have same : frames = stack := by apply alloc.vec.Vec.ext; exact eq.trans contents.symm
      subst frames
      rw [call]
      exact rest physical alive pass
    · exact ⟨after,.inr ⟨reason,t,call,deny.append xs⟩⟩
  · intro s M host m live state prior physical here passed
    obtain ⟨g,stk,kids,buffers⟩ := physical.held prior (alloc.vec.Vec.new Frame) t.memo expr root none false
    have layout : s.Fits → Addressable 64 (frameWrite stk s.frame.val 0 0) := by
      intro fit
      exact Growth.writes_layout stk (InferenceLayout.buffer (by omega) fit.frameSize)
    obtain ⟨after,⟨frames,eq,call,alive,pass⟩ | ⟨reason,call,deny⟩⟩ :=
      checked_inference_miss (index := index) (g := stk) (stride := s.frame) (buffers.frames here)
        here passed physical.width miss make
    · have same : frames = stack := by apply alloc.vec.Vec.ext; exact eq.trans contents.symm
      subst frames
      obtain ⟨xs,tail,rest⟩ := loop.observed physical alive pass
      refine ⟨frameWrite stk s.frame.val 0 0 ++ xs,fun fit => (layout fit).append (tail fit),?_⟩
      rw [← List.append_assoc,call]
      exact rest
    · exact ⟨_,layout,after,.inr ⟨reason,t,call,deny⟩⟩

end Lemma.Link.PlanRoom
