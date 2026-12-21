module
public import Proofs.Steps.Replay
public import Proofs.Reasons.PositionStorage

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

abbrev Positions := alloc.vec.Vec plan.scope_reasons.AnnPos
abbrev Enqueued (M : Type) := Result (core.result.Result Positions eval.storage.Stop × M)

structure PositionWriter (M : Type) where
  host : eval.storage.Storage M
  machine : Machine
  live : M → List Event → Prop
  prior : List Event
  word : Usize
  stride : Usize
  growth : Growth

namespace PositionWriter

variable {M : Type} (w : PositionWriter M)

def history (q : Positions) : List Event :=
  w.prior ++ positionEvents w.growth w.word.val w.stride.val 0 q.val

def Observed (final : Positions) : Prop :=
  ∀ (queue : Positions) (child : plan.scope_reasons.AnnPos),
    (queue.val ++ [child]).IsPrefix final.val →
    ∀ state, let events := w.history queue ++ freshEvents child.path.val.length w.word.val
             w.live state events → w.growth.At w.host w.machine w.live w.stride state events queue

def Arrives (q : Positions) (run : Enqueued M) : Prop :=
  ∃ next, (run = ok (.Ok q,next) ∧ w.live next (w.history q) ∧ Passed w.machine (w.history q)) ∨
    ∃ reason, run = ok (.Err reason,next) ∧ WriteStop w.machine (w.history q) reason

def Follows (before after : Positions) (run : M → Enqueued M) : Prop :=
  before.val.IsPrefix after.val ∧ ∀ state, w.Observed after → w.live state (w.history before) →
    Passed w.machine (w.history before) → w.Arrives after (run state)

theorem stays (q : Positions) : w.Follows q q (fun s => ok (.Ok q,s)) :=
  ⟨List.prefix_refl _,fun state _ here passed => ⟨state,.inl ⟨rfl,here,passed⟩⟩⟩

theorem history_push (q : Positions) (pos : plan.scope_reasons.AnnPos) {v : Positions}
    (contents : v.val = q.val ++ [pos]) :
    w.history v = w.history q ++ freshEvents pos.path.val.length w.word.val ++
      w.growth.push w.stride.val q.val.length := by
  simp [history,contents,positionEvents,pathEvents_append,pathEvents,diagnosticEvents,diagnosticPath]

variable {w : PositionWriter M}

theorem Follows.thenRun {before mid after : Positions} {first rest run : M → Enqueued M}
    (start : w.Follows before mid first) (finish : w.Follows mid after rest)
    (continued : ∀ s next, first s = ok (.Ok mid,next) → run s = rest next)
    (stopped : ∀ s next reason, first s = ok (.Err reason,next) → run s = ok (.Err reason,next)) :
    w.Follows before after run := by
  refine ⟨start.1.trans finish.1,?_⟩
  intro state obs here passed
  obtain ⟨next,⟨step,alive,pass⟩ | ⟨reason,step,failed⟩⟩ :=
    start.2 state (fun q p pre => obs q p (pre.trans finish.1)) here passed
  · rw [continued state next step]
    exact finish.2 next obs alive pass
  · refine ⟨next,.inr ⟨reason,stopped state next reason step,?_⟩⟩
    obtain ⟨tail,eq⟩ := finish.1
    unfold history
    rw [← eq,positionEvents,pathEvents_append,← List.append_assoc]
    exact failed.append _

open plan.reports

theorem child {source : alloc.vec.Vec Usize} {k : Usize} {pos : plan.scope_reasons.AnnPos}
    {queue next : Positions} {run : M → Enqueued M}
    (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (path : source.push k = ok pos.path) (insert : queue.push pos = ok next)
    (denied : ∀ s stop mid, ReportBuffer.Blanket.child_path w.host s source.deref k =
      ok (.Err stop,mid) → run s = ok (.Err stop,mid))
    (writing : ∀ s mid, ReportBuffer.Blanket.child_path w.host s source.deref k =
      ok (.Ok pos.path,mid) → ∀ result final buffer,
        ReportBuffer.Blanket.position w.host mid queue pos = ok (result,final,buffer) →
        run s = ok ((match result with | .Ok _ => .Ok buffer | .Err reason => .Err reason),final)) :
    w.Follows queue next run := by
  have contents := Replay.vec_push_ok_val insert
  have extended := Replay.vec_push_ok_val path
  have size := next.property
  have depth := pos.path.property
  rw [contents,List.length_append,List.length_singleton] at size
  rw [extended,List.length_append,List.length_singleton] at depth
  refine ⟨⟨_,contents.symm⟩,?_⟩
  intro state obs here passed
  have atWrite := obs queue pos (by rw [contents])
  have length : pos.path.val.length = source.val.length + 1 := by simp [extended]
  unfold Arrives
  rw [w.history_push queue pos contents,length]
  obtain ⟨mid,⟨v,push,copy,alive,pass⟩ | ⟨reason,refused,kind,failure⟩⟩ :=
    checked_child_path physical source k (by omega) here passed width
  · rw [path,ok.injEq] at push
    subst v
    specialize atWrite mid
    rw [length] at atWrite
    obtain ⟨final,⟨q,append,call,live,success⟩ | ⟨stop,write,failed⟩⟩ :=
      checked_position (atWrite alive) pos alive pass width (by omega)
    · rw [insert,ok.injEq] at append
      subst q
      exact ⟨final,.inl ⟨writing state mid copy _ _ _ call,live,success⟩⟩
    · exact ⟨final,.inr ⟨stop,writing state mid copy _ _ _ write,failed⟩⟩
  · refine ⟨mid,.inr ⟨reason,denied state reason mid refused,?_⟩⟩
    rcases kind with rfl | rfl
    · exact ⟨_,.inl ⟨rfl,failure _⟩⟩
    · exact ⟨_,.inr ⟨rfl,failure _⟩⟩

theorem root {pos : plan.scope_reasons.AnnPos} {next : Positions} {run : M → Enqueued M}
    (width : w.machine.bits = Usize.numBits) (empty : pos.path.val = [])
    (insert : (alloc.vec.Vec.new plan.scope_reasons.AnnPos).push pos = ok next)
    (writing : ∀ s result final buffer,
        ReportBuffer.Blanket.position w.host s (alloc.vec.Vec.new _) pos = ok (result,final,buffer) →
        run s = ok ((match result with | .Ok _ => .Ok buffer | .Err reason => .Err reason),final)) :
    w.Follows (alloc.vec.Vec.new _) next run := by
  have contents := Replay.vec_push_ok_val insert
  refine ⟨⟨_,contents.symm⟩,?_⟩
  intro state obs here passed
  have atWrite := obs (alloc.vec.Vec.new _) pos (by rw [contents]) state
  simp only [empty,List.length_nil,freshEvents,ite_true,List.append_nil] at atWrite
  unfold Arrives
  rw [w.history_push _ pos contents]
  simp only [empty,List.length_nil,freshEvents,ite_true,List.append_nil]
  obtain ⟨final,⟨q,append,call,live,success⟩ | ⟨stop,write,failed⟩⟩ :=
    checked_position (atWrite here) pos here passed width (by simp; scalar_tac)
  · rw [insert,ok.injEq] at append
    subst q
    exact ⟨final,.inl ⟨writing state _ _ _ call,live,success⟩⟩
  · exact ⟨final,.inr ⟨stop,writing state _ _ _ write,failed⟩⟩

end PositionWriter
end Lemma.Link.SC
