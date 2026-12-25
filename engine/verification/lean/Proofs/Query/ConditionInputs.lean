module
public import Proofs.Query.ConditionSolved
public import Proofs.Query.Contract
public import Proofs.Machine.Extend

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir Lemma.eval query.machine RequiredLoop

variable {ctx : eval.context.Ctx} {h g : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}

/-- The memo belongs to the original request, even while the accepting
world adds cells for keys of other requests. -/
theorem QueryInputs.grow (input : QueryInputs ctx h c memo es root π)
    (ext : HeapExtends h g) (wf : WfHeap ctx.program.exprs.nodes.val g)
    (small : CellsSmall g) :
    QueryInputs ctx g c memo es root π :=
  ⟨Lemma.Machine.ctxRep_mono ext input.wf input.rep,
    Lemma.Machine.wfCtx_mono ext wf input.wf,small,input.representable,input.precision,
    input.setup,heapExtends_memo ext input.memo,input.total,heapExtends_place ext input.place,
    input.entry⟩

theorem QueryInputs.after_solve {origin : SolveStart} {W : query.world.World}
    {ms : Requireds} {id : Usize} {depth : Nat}
    (input : QueryInputs ctx origin.heap c memo es root π)
    (sol : Solution origin true ctx.program.exprs.nodes.val c (some depth) π W g (ms,id)) :
    QueryInputs ctx g c memo es root π := by
  obtain ⟨_,_,_,_,last,_,_⟩ := sol
  exact input.grow last.rnd.extendsWorld.heap last.rnd.st.world.wf last.rnd.st.world.small

theorem QueryInputs.at_memo {i : Usize} {e : Entry} (input : QueryInputs ctx h c memo es root π)
    (get : es[i.val]? = some e) (same : e.place = π) :
    ∃ r, memo.entries.val[i.val]? = some r ∧ QueryInputs ctx h c memo es r.place π := by
  obtain ⟨r,read,rel⟩ := Lemma.Link.forall₂_getElem?' input.memo.1 get
  exact ⟨r,read,{ input with place := same ▸ rel.1 }⟩

end Lemma.Link
