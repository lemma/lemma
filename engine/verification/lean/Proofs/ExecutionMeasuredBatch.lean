module
public import Proofs.ExecutionMeasuredItem
public import Proofs.ExecutionRatioList

/-! Each pass visits an original input ID. Its shape, known paths
and read allowance remain valid at the heap left by earlier items. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

structure MeasuredBatch (u : given.MeasuredInput) (start : heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (l : Nat) (E : Elem) (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize)
    (xs : List ReqVal) (bs : List Nat) (bound : Nat) : Prop where
  env : MeasuredEnv u start c es Φ l (.list E) bound
  ty : u.member.ty = .List e
  kind : MeasuredItem E
  element : ElemRep e E
  shapes : ∀ x ∈ xs, Shape c Φ.instance.definition l (.elem E) x
  related : List.Forall₂ (ReqValRep u.ctx.request.values.val start) (ids items) xs
  known : SeqKnownWithin stepRoom u.ctx start c es Φ.instance l E u.known bs xs
  reads : bs.sum ≤ 2 * stepRoom
  length : items.val.length ≤ stepRoom
  safe : start.cells.val.length + 2 * seqCells elemCells xs + items.val.length + 64 ≤ Usize.max
  limit : start.cells.val.length + 2 * seqCells elemCells xs + items.val.length ≤ bound

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {start h out : heap.Heap} {u : given.MeasuredInput}
    {c : Ctx} {es : List Entry} {Φ : Frame} {l bound : Nat} {e : ir.syntax.Elem} {E : Elem}
    {items : alloc.vec.Vec Usize} {xs : List ReqVal} {bs : List Nat} {i id : Usize}
    {result : outcome.Stepped}

theorem MeasuredBatch.sup (data : MeasuredBatch u start c es Φ l E e items xs bs bound) :
    gvrSup u.member.frame u.member.instance u.member.definition u.member.label e = u.member := by
  unfold gvrSup
  rw [← data.ty]

theorem StrictHost.batch_item (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (data : MeasuredBatch u start c es Φ l E e items xs bs bound)
    (ext : HeapExtends start h) (valid : WfHeap u.ctx.program.exprs.nodes.val h) (small : CellsSmall h)
    (budget : h.cells.val.length ≤ start.cells.val.length + seqCells elemCells xs +
      seqCells elemCells (xs.take i.val))
    (index : items.val[i.val]? = some id)
    (run : given.reads_elem u.ctx h u.memo u.known u.member e id = ok (result,out)) :
    HeapExtends h out ∧ WfHeap u.ctx.program.exprs.nodes.val out ∧ CellsSmall out ∧
    out.cells.val.length + seqCells elemCells (xs.take i.val) ≤
      h.cells.val.length + seqCells elemCells (xs.take (i.val + 1)) ∧
    (match result with
    | .Need _ _ => True
    | .Done reads o => reads.val.length + (bs.take i.val).sum ≤ (bs.take (i.val + 1)).sum ∧
        ∃ x, OutcomeRep u.ctx.program.exprs.nodes.val out o x) ∧
    ∃ raw, u.ctx.request.values.val[id.val]? = some raw ∧
      MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
        (given.MeasuredInput.element host u h raw state) result out := by
  have length : items.val.length = xs.length := by simpa [ids] using data.related.length_eq
  have ix : i.val < xs.length := by rw [← length]; exact (List.getElem?_eq_some_iff.mp index).1
  have get := List.getElem?_eq_getElem ix
  have rawId : (ids items)[i.val]? = some id.val := by simp [ids,index]
  have encoded := given_forall₂_getElem? data.related i.val
  rw [rawId,get] at encoded
  have rep := gv_reqValRep_ext ext (show ReqValRep u.ctx.request.values.val start id.val xs[i.val]
    from encoded)
  obtain ⟨raw,node⟩ := reqValRep_node rep
  obtain ⟨room,named,known,ns,counts,cap,key⟩ := data.known _ _ get
  have step := seqCells_take_succ (w := elemCells) get
  have total := seqCells_take_le elemCells xs (i.val + 1)
  have safe : ReadRoom h (elemCells xs[i.val]) := by have := data.safe; unfold ReadRoom; omega
  have few : h.cells.val.length + elemCells xs[i.val] ≤ bound := by have := data.limit; omega
  have shape := data.shapes _ (List.mem_of_getElem? get)
  have env := data.env.extend ext valid small
  have record := gv_knownRep_ext ext known
  have charged := gv_knownReads_ext ext counts
  have hShapeLeaf := gvShapeLeaf_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
  have hShapeElem := gvShapeElem_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
  have hAmount := helper_readsAmountNamed_proof helper_pathRead_proof gvPathReadGrow_proof
    gvSizePlaces_proof gvSizeSmall_proof gvSuppliedOut_proof Helper.factorsDimNarrow_proof Lists.gvRaise_proof
  have direct := helper_readsElem_proof Lists.gvRaise_proof hShapeLeaf hShapeElem hAmount
    gvRatioUnitSize_proof u.ctx h c u.memo es u.known u.member e id Φ Φ.instance l (.list E) E
    xs[i.val] ns env.model env.pending (sizeNodes_of_program env.model.1.2.2.2) env.member env.source
    data.element rep (gv_dimTy_of_wf env.wf) room named record charged (by omega) safe small
  obtain ⟨grow,wf,size,cells,post⟩ := direct.1 result out run
  refine ⟨grow,wf,size,by omega,?_,raw,node,b.measured_elem width here paid env data.kind
    data.element node rep shape (record.of_holds shape) room named charged cap safe few run⟩
  cases result with
  | Need => trivial
  | Done reads o =>
    obtain ⟨le,⟨_,v,_,repV⟩,_⟩ := post
    exact ⟨by rw [Lemma.Link.sum_take_succ key]; omega,v,repV⟩

end Lemma.Ir.Execution
