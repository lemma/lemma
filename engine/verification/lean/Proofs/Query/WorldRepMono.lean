module

public import Proofs.Query.GraphGivensLoop
public import Proofs.Machine.Env
public import Proofs.Paths.Mono
public import Proofs.Steps.ListsHeapFun
public import Proofs.Heap.Mono

/-! A world of the Rust stays the same Lean world when the heap grows (`HeapExtends`): every cell
that it holds keeps what it stands for, and a cell stands for one path and one instance at most, so
the walks keep their instances. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.WorldMono

open Lemma.Ir Lemma.Link.HeapSpec

variable {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}

theorem partsRep_mono (hext : HeapExtends heap heap') {p : eval.query.table.Parts} {q : AParts}
    (h : PartsRep nodes heap p q) : PartsRep nodes heap' p q := by
  obtain ⟨⟨ls, h1, h2⟩, ⟨is, h3, h4⟩, ⟨os, h5, h6⟩⟩ := h
  exact ⟨⟨ls, h1, h2.imp fun _ _ h => heapExtends_value hext h⟩,
    ⟨is, h3, h4.imp fun _ _ h => heapExtends_value hext h⟩,
    ⟨os, h5, h6.imp fun _ _ h => heapExtends_value hext h⟩⟩

theorem repRep_mono (hext : HeapExtends heap heap') {r : eval.query.table.Rep} {a : ARep}
    (h : RepRep nodes heap r a) : RepRep nodes heap' r a := by
  cases r <;> cases a <;> simp only [RepRep] at h ⊢
  · exact partsRep_mono hext h
  · exact heapExtends_value hext h
  · exact ⟨h.1, partsRep_mono hext h.2⟩

theorem recordRep_mono (hext : HeapExtends heap heap') {ps : List Place}
    {ws : eval.query.ways.Ways} {r : eval.query.table.Record} {a : ARec}
    (h : RecordRep nodes heap ps ws r a) : RecordRep nodes heap' ps ws r a := by
  obtain ⟨h1, ⟨ts, h2, h3⟩, h4, h5, h6⟩ := h
  exact ⟨repRep_mono hext h1, ⟨ts, h2, h3.imp fun _ _ h => heapExtends_thunk hext h⟩, h4, h5, h6⟩

theorem walkRep_mono (hext : HeapExtends heap heap') {ps : List Place}
    {ws : eval.query.ways.Ways} {w : World} {R : Key} {wk : eval.query.world.Walk}
    (h : WalkRep nodes heap ps ws w R wk) : WalkRep nodes heap' ps ws w R wk := by
  refine ⟨h.1.imp_right ?_, h.2⟩
  rintro ⟨s, I, rs, h1, h2, h3, h4⟩
  exact ⟨s, I, rs, h1, h2, heapExtends_instance hext h3, h4⟩

theorem walksRep_mono (hext : HeapExtends heap heap') {ps : List Place}
    {ws : eval.query.ways.Ways} {w : World} {ix : eval.paths.PathIndex}
    {walks : List eval.query.world.Walk} {wps : List Usize}
    (h : WalksRep nodes heap ps ws w ix walks wps) : WalksRep nodes heap' ps ws w ix walks wps := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun k p wk hp hk => (h3 k p wk hp hk).imp fun _ h =>
    ⟨Lemma.Link.HeapSpec.pathRep_mono hext h.1, walkRep_mono hext h.2⟩, fun p hp o s hc => ?_⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
  have hkl : k < walks.length := by rw [h2]; exact (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨R, hR, -⟩ := h3 k p _ hk (List.getElem?_eq_getElem hkl)
  refine h4 p hp o s ?_
  cases hR with
  | nil h => rw [hext.cell h] at hc; cases hc
  | push h _ _ => rw [hext.cell h] at hc; rw [h]; exact hc

/-- **A world stays represented when the heap grows.** -/
theorem worldCore_mono {c : Ctx} {w : Late.World} {W : eval.query.world.World} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap')
    (hsm : CellsSmall heap') : WorldCore nodes c w W heap' ps := by
  have hwf' : WfHeap W.ctx.program.exprs.nodes.val heap' := by rw [hW.nodesEq]; exact hwf
  exact { hW with
    ctx := Machine.ctxRep_mono hext hW.wfCtx hW.ctx
    wfCtx := Machine.wfCtx_mono hext hwf' hW.wfCtx
    small := hsm
    table := ⟨hW.table.1.imp fun _ _ h => heapExtends_place hext h, hW.table.2⟩
    records := fun i π r hπ hf hr =>
      (hW.records i π r hπ hf hr).imp fun _ h =>
        ⟨h.1,h.2.imp fun _ a => ⟨recordRep_mono hext a.1, a.2⟩⟩
    asked := fun i v hv p hp => (hW.asked i v hv p hp).imp fun _ h =>
      ⟨heapExtends_place hext h.1, h.2⟩
    paths := hW.paths.imp fun _ h => PathsSpec.PathsInv.mono hext h
    prev := fun i π r hπ hr =>
      (hW.prev i π r hπ hr).imp fun _ h => ⟨recordRep_mono hext h.1, h.2⟩
    named := fun hk => (hW.named hk).mono hext
    walks := fun hk => (hW.walks hk).imp fun _ h => walksRep_mono hext h }

theorem worldRep_mono {c : Ctx} {w : Late.World} {W : eval.query.world.World} {ps : List Place}
    (hW : WorldRep nodes c w W heap ps) (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap')
    (hsm : CellsSmall heap') : WorldRep nodes c w W heap' ps :=
  { worldCore_mono hW.toWorldCore hext hwf hsm with idle := hW.idle }

end Lemma.Link.WorldMono
