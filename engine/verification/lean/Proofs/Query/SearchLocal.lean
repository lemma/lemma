module
public import Proofs.Query.SearchCheckedStep
public import Proofs.ExecutionGiven

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open HeapSpec Lemma.eval QuerySearch eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {L : LoopEnv} {look : Look} {target : outcome.Place} {h : heap.Heap}
    {memo : outcome.Memo} {cursor : Usize} {fs : List LFrame}
    {mode : eval.query.astep.Mode} {π : Place}

/-- Arguments and fallbacks in search read their memo at the chosen cursor.
Missing inputs use the same path and source storage as evaluation. -/
theorem StrictHost.resume_local_writes (b : StrictHost host m live)
    (width : m.bits = Usize.numBits)
    (H : LoopHyp L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      target mode look.reps)
    (node : NodeAt L fs h memo) (came : Came L look target h memo cursor)
    (env : CtxRep look.ctx h L.c) (wf : WfCtx look.ctx h)
    (operand : PlaceRep look.ctx.program.exprs.nodes.val h target π)
    {lu : Usize} {l : Nat} {fb : Option Usize} (hl : NatRep lu l)
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some (.Given lu fb))
    (parts : π.expr.parts.length ≤ stepRoom)
    (absent : π.frame.instance.argument l ≠ none ∨
      L.c.req (π.frame.instance.path ++ [.label l]) = none) (limit : Nat) :
    ResumeWrites (SearchStep.Blanket host) m live look target h memo cursor
      (InputWrites h.cells.val.length limit m.bits) := by
  obtain ⟨r,dst,direct,_⟩ := H.node fs h memo node.reach node.kept node.memo node.nodup
  apply resume_checked (.localInput .empty) read ((H.cursor node came).trans direct)
  intro check s out plain state prior here paid
  have entries := node.memo
  rw [← H.nodes] at entries
  obtain ⟨status,rule,room⟩ := spec_imp_exists
    (table_rule_room_spec wf.1.1 wf.2.2.1 entries node.nodup operand parts)
  cases ok_injective (rule.symm.trans check)
  have size : h.cells.val.length + 5 ≤ Usize.max := by
    have := (show HeapStepRoom h from room.1).slack
    omega
  simp only [nodeRunFrom,read] at plain
  obtain ⟨xs,charge,mid,⟨both,active,pass⟩ | ⟨reason,partialHeap,both,_,_,stop⟩⟩ :=
    b.local_given (pending := ⟨target,cursor⟩) width here paid env wf operand hl size
      node.kept.2.2 absent plain
  · exact ⟨xs,.localInput charge,mid,.inl ⟨active,pass,both.2⟩⟩
  · exact ⟨xs,.localInput charge,mid,.inr ⟨reason,partialHeap,both.2,stop⟩⟩

theorem StrictHost.resume_local (b : StrictHost host m live)
    (width : m.bits = Usize.numBits)
    (H : LoopHyp L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      target mode look.reps)
    (node : NodeAt L fs h memo) (came : Came L look target h memo cursor)
    (env : CtxRep look.ctx h L.c) (wf : WfCtx look.ctx h)
    (operand : PlaceRep look.ctx.program.exprs.nodes.val h target π)
    {lu : Usize} {l : Nat} {fb : Option Usize} (hl : NatRep lu l)
    (read : look.ctx.program.exprs.nodes.val[target.expr.val]? = some (.Given lu fb))
    (parts : π.expr.parts.length ≤ stepRoom)
    (absent : π.frame.instance.argument l ≠ none ∨
      L.c.req (π.frame.instance.path ++ [.label l]) = none)
    (cells : (h.cells.val.length + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 (h.cells.val.length + 1) * 16 < 2 ^ (m.bits - 1)) :
    ResumeAt (SearchStep.Blanket host) m live look target h memo cursor :=
  (b.resume_local_writes width H node came env wf operand hl read parts absent _).mono
    fun _ charge => charge.layout (le_refl _) (le_refl _) cells items

end Lemma.Ir.Execution
