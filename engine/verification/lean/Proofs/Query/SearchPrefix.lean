module
public import Proofs.Query.SizeSearchTree

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval QuerySearch Lemma.Size eval.query.astep

/-- At each checked branch the visited nodes have paid for the actual
heap, accumulated reads and pending places. This excludes unrelated
extensions of the initial heap that merely preserve the same memo. -/
def SearchPrefix (L : LoopEnv) (look : Look) (target : outcome.Place) (x : LState) : Prop :=
  ∀ κ, NodeGrow L look target κ → LoopSize L κ x

variable {L : LoopEnv} {look : Look} {target : outcome.Place}
    {h dst : heap.Heap} {memo : outcome.Memo} {c : Choices} {g : Gathered}
    {ms : alloc.vec.Vec outcome.Place} {seen : table.KeyTable} {cursor : Usize}

theorem SearchPrefix.start (empty : g.reads.val.length = 0) (none : ms.val.length = 0) :
    SearchPrefix L look target (L.heap0,(),memo,c,g,ms,seen,true,cursor) := by
  intro κ _
  exact ⟨0,Grew.refl _,empty.le,by omega,Nat.zero_le _,fun _ => Nat.zero_le _⟩

/-- After a concrete step, the loop can append the reads of that step,
one missing place and the cells for the witness alternatives. -/
def AfterOperation (L : LoopEnv) (look : Look) (target : outcome.Place)
    (dst : heap.Heap) (g : Gathered) (ms : alloc.vec.Vec outcome.Place)
    (result : outcome.Stepped) (n : Nat) : Prop :=
  ∀ h' memo' c' g' ms' seen' active k, Grew dst 5 h' →
    g'.reads.val.length ≤ g.reads.val.length + (match result with
      | .Done reads _ => reads.val.length
      | .Need _ _ => 0) →
    ms'.val.length ≤ ms.val.length + 1 →
    loopMeasure L (h',(),memo',c',g',ms',seen',active,k) < n →
    SearchPrefix L look target (h',(),memo',c',g',ms',seen',active,k)

theorem SearchPrefix.advance {mode : Mode} {result : outcome.Stepped}
    (H : LoopHyp L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      target mode look.reps)
    (paid : SearchPrefix L look target (h,(),memo,c,g,ms,seen,true,cursor))
    (inv : LoopInv L look target (h,(),memo,c,g,ms,seen,true,cursor))
    (call : concrete_step look h memo target 0#usize = .ok (.Ok result,dst)) :
    AfterOperation L look target dst g ms result (loopMeasure L (h,(),memo,c,g,ms,seen,true,cursor)) := by
  intro h' memo' c' g' ms' seen' active k additions reads missing lower κ grow
  obtain ⟨d,hh,hg,hm,hd,hb⟩ := paid κ grow
  obtain ⟨fs,lfs,hl,_⟩ := inv.2.1 rfl
  have facts := live_facts H.wit hl
  have hn : lfs ∈ nodes L := ⟨hl.2.2.2.1,facts.2.2.2.2.1.2⟩
  have step := (grow lfs h memo hn.1 inv.1 facts.2.2.1 facts.2.2.2.1).out call
  obtain ⟨cells,_,raw⟩ := step
  have added : g'.reads.val.length ≤ g.reads.val.length + κ lfs := by
    cases result with
    | Need => exact le_trans reads (Nat.add_le_add_left (Nat.zero_le _) _)
    | Done => exact le_trans reads (Nat.add_le_add_left raw.1 _)
  have past := hb rfl
  rw [live_place hl] at past
  obtain ⟨first,next⟩ := past_next κ hn
  refine ⟨d + (κ lfs + 5),hh.trans (cells.trans additions),by omega,by omega,by omega,?_⟩
  rintro rfl
  simp only [loopMeasure,↓reduceIte,live_place hl] at lower
  have := next (rankC L.B L.D c') (by omega)
  omega

end Lemma.Ir.Execution
