module
public import Proofs.Machine.Env

/-! The rule of every place (`StepRefines` for all the families) and the
context that it starts from, kept when the heap grows and entries are added. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- `StepAt` for every place that is no `given`: the families cover every expression. The rule of a
`given` is that of `StepRefines.given`, with what its caller knows of the paths of the value. -/
theorem stepAny (hS : StepRefines) : StepAt (fun e => ¬ Link.Fam.given e) := by
  intro ctx heap c memo es place π henv hrep hng
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23⟩ := hS
  rcases familiesCover π.expr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h
  · exact h1 ctx heap c memo es place π henv hrep h
  · exact h2 ctx heap c memo es place π henv hrep h
  · exact h3 ctx heap c memo es place π henv hrep h
  · exact h4 ctx heap c memo es place π henv hrep h
  · exact absurd h hng
  · exact h6 ctx heap c memo es place π henv hrep h
  · exact h7 ctx heap c memo es place π henv hrep h
  · exact h8 ctx heap c memo es place π henv hrep h
  · exact h9 ctx heap c memo es place π henv hrep h
  · exact h10 ctx heap c memo es place π henv hrep h
  · exact h11 ctx heap c memo es place π henv hrep h
  · exact h12 ctx heap c memo es place π henv hrep h
  · exact h13 ctx heap c memo es place π henv hrep h
  · exact h14 ctx heap c memo es place π henv hrep h
  · exact h15 ctx heap c memo es place π henv hrep h
  · exact h16 ctx heap c memo es place π henv hrep h
  · exact h17 ctx heap c memo es place π henv hrep h
  · exact h18 ctx heap c memo es place π henv hrep h
  · exact h19 ctx heap c memo es place π henv hrep h
  · exact h20 ctx heap c memo es place π henv hrep h
  · exact h21 ctx heap c memo es place π henv hrep h
  · exact h22 ctx heap c memo es place π henv hrep h
  · exact h23 ctx heap c memo es place π henv hrep h

/-- The context of the rule of a place is kept when the heap grows and the memo gets entries. -/
theorem stepEnv_extend {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    {memo memo' : eval.outcome.Memo} {es es' : List Entry}
    (h : AnswerEnv ctx heap c memo es) (hext : HeapExtends heap heap')
    (hw : WfHeap ctx.program.exprs.nodes.val heap')
    (hm : MemoRep c ctx.program.exprs.nodes.val heap' memo' es') (ha : IsAnswer c es')
    (hs : CellsSmall heap') (hd : Lemma.Bytes.MemoDoubled memo') :
    AnswerEnv ctx heap' c memo' es' :=
  ⟨ctxRep_mono hext h.2.1 h.1, wfCtx_mono hext hw h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hm, ha,
    hs, hd⟩

end Lemma.Machine
