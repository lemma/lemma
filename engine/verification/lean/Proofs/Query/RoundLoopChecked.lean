module
public import Proofs.Query.RoundChecked
public import Proofs.Query.SizeRound

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage
open WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts
open Lemma.Size (stepsLeft stepsLeft_lt)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}

private theorem round_count {W : eval.query.world.World} {h : heap.Heap}
    {ps : List Place} {st : List Nat} (R : RoundRep nodes c w C W h ps st) :
    W.finished.val.count true + W.waiting.val.count true ≤ 2 * (heapRoom + 1) := by
  have a : W.finished.val.count true ≤ W.finished.val.length := List.count_le_length
  have b : W.waiting.val.count true ≤ W.waiting.val.length := List.count_le_length
  rw [R.core.finishedLen] at a
  rw [R.core.waitingLen] at b
  have := R.core.placesRoom
  omega

/-- A prefix contains only successful visits to the current stack head.
    A stop cannot be followed by another visit. -/
inductive RoundPrefix (W : eval.query.world.World) (h : heap.Heap) :
    eval.query.world.World → heap.Heap → Prop where
  | start : RoundPrefix W h W h
  | visit {t g top u k} : RoundPrefix W h t g →
      eval.query.ways.NeedStack.impl.top t.stack = ok (some top) →
      t.round_step Lemma_irEvalQueryWorldRoundBuffer g top () = ok (.Ok (),u,k,()) →
      RoundPrefix W h u k

/-- Checked execution consumes the same demand stack in the same order.
    Use the decreasing step count of the size proof for both modes. -/
theorem round_loop_checked (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust)
    (again : Again w) {W : eval.query.world.World} {h : heap.Heap}
    (checked : ∀ {t g ps} {top : Usize} {rest s prior}, RoundPrefix W h t g →
      RoundRep nodes c w C t g ps (top.val :: rest) → WfHeap nodes g →
      Asked nodes t g ps (top.val :: rest) [] → live s prior → Passed m prior →
      t.round_step (RoundBuffer.Blanket host) g top s ⦃ r =>
        RoundEnded m live prior (t.round_step Lemma_irEvalQueryWorldRoundBuffer g top ()) r ⦄)
    {t : eval.query.world.World} {g : heap.Heap} {ps : List Place} {st : List Nat}
    (reached : RoundPrefix W h t g) (R : RoundRep nodes c w C t g ps st)
    (wf : WfHeap nodes g) (asked : Asked nodes t g ps st [])
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    t.round_loop (RoundBuffer.Blanket host) g state ⦃ r =>
      RoundEnded m live prior (t.round_loop Lemma_irEvalQueryWorldRoundBuffer g ()) r ⦄ := by
  unfold RoundEnded eval.query.world.World.round_loop
  conv in (loop _ (t,g,())) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  unfold eval.query.world.World.round_loop.body
  obtain ⟨o,get,atTop⟩ := spec_imp_exists (top_spec R.stack)
  rw [get]
  cases o with
  | none =>
    simp only [bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  | some top =>
    obtain ⟨rest,rfl⟩ : ∃ rest, st = top.val :: rest := by
      cases st with
      | nil => simp at atTop
      | cons a l => simp at atTop; subst a; exact ⟨l,rfl⟩
    obtain ⟨π,key,-⟩ := R.todo _ List.mem_cons_self
    simp only [bind_ok,Std.bind_assoc]
    refine spec_bind (checked reached R wf asked here paid) ?_
    rintro ⟨r,u,k,s⟩ ⟨xs,ax,ans⟩
    dsimp only [uncurry] at ans ⊢
    rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,spec_ok,id]
      exact .stopped paid ax stop rfl
    have run := restore_three (t.round_step Lemma_irEvalQueryWorldRoundBuffer g top ())
    rw [same,bind_ok] at run
    change t.round_step Lemma_irEvalQueryWorldRoundBuffer g top () = ok (r,u,k,()) at run
    have spec := round_step_spec stage fits precision again R wf key asked
    rw [run,spec_ok] at spec
    simp only [run,bind_ok]
    cases r with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,uncurry,spec_ok]
      exact .granted ax active pass rfl
    | Ok val =>
      obtain ⟨qs,stack,R1,ask1,move,further,-⟩ := spec
      dsimp only at R1 ask1 move further
      have less := stepsLeft_lt (rest := rest) (round_count R) (round_count R1) further
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine WorldEnded.after_writes ax paid ?_
      exact round_loop_checked stage fits precision again checked
        (.visit reached get run) R1 move.wf ask1 active pass
termination_by stepsLeft (2 * (heapRoom + 1)) t st
decreasing_by subst_vars; exact less

end Lemma.Ir.Execution
