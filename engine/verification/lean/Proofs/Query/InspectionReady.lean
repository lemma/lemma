module
public import Proofs.Query.InspectionLoop
public import Proofs.Query.InspectionLeaf
public import Proofs.Query.InspectionCredit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryRequired InspectionScan InspectionMarks Lemma.Link.Lists

/-- Each remaining iteration can intern at most one path cell. The
semantic state records the keys still owed by earlier entries. -/
def Ready (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (memo : outcome.Memo)
    (bound : Nat) (keys : Set Key) (n : Nat) (scan : query.inspection.Scan) (h : heap.Heap) : Prop :=
  n ≤ es.length ∧ WfHeap nodes h ∧ MemoRep c nodes h memo es ∧
  ∃ s, Credit c.prog es n s h.cells.val.length bound ∧ Front es n s scan h ∧ ∀ k, k ∈ keys ↔ owes c.prog s k

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

theorem Ready.size (r : Ready nodes c es memo bound keys n scan h) :
    n ≤ scan.marks.val.length ∧ n ≤ memo.entries.val.length := by
  obtain ⟨len,_,rep,s,_,f,_⟩ := r
  exact ⟨f.size,by rw [List.Forall₂.length_eq rep.1]; exact len⟩

theorem Ready.finish (r : Ready nodes c es memo bound keys 0 scan h) :
    KSet h (.Keys scan.keys) keys := by
  obtain ⟨_,_,_,s,_,f,meaning⟩ := r
  have eq : keys = s.keys := by
    ext k
    rw [meaning]
    refine ⟨?_,Or.inl⟩
    rintro (found | ⟨q,waiting,_⟩)
    · exact found
    · obtain ⟨i,_,lt,-⟩ := f.earlier q waiting
      omega
  exact eq.symm ▸ f.keys

theorem Ready.skip (r : Ready nodes c es memo bound keys (n+1) scan h)
    (off : scan.marks.val[n]? = some false) :
    Ready nodes c es memo bound keys n scan h := by
  obtain ⟨len,wf,rep,s,credit,f,meaning⟩ := r
  have lt : n < es.length := len
  exact ⟨by omega,wf,rep,_,(credit.turn (List.getElem?_eq_getElem lt)).2 _ (by omega) (by omega),f.skip (List.getElem?_eq_getElem lt) off c.prog,
    fun k => (meaning k).trans (visit_owes _ _).symm⟩

theorem Ready.advance (r : Ready nodes c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some e)
    (onMark : scan.marks.val[n]? = some true) (grew : Grew nodes h out 1)
    (length : dst.marks.val.length = scan.marks.val.length)
    (edges : ∀ (j : Nat) (a : Entry), es[j]? = some a →
      (dst.marks.val[j]? = some true ↔ scan.marks.val[j]? = some true ∨ Edge c.prog e.place a.place))
    (stores : ∀ S, KSet h (.Keys scan.keys) S →
      KSet out (.Keys dst.keys) {k | k ∈ S ∨ Leaf e.place k}) :
    Ready nodes c es memo bound keys n dst out := by
  obtain ⟨len,wf,rep,s,credit,f,meaning⟩ := r
  have growth := grew.2.2.1
  have active := (f.marked n e (by omega) get).mp onMark
  exact ⟨by omega,grew.2.1,heapExtends_memo grew.1 rep,_,
    (credit.turn get).2 _ (by omega) (fun off => (off active).elim),
    f.advance answer get onMark length edges (stores _ f.keys),
    fun k => (meaning k).trans (visit_owes _ _).symm⟩

end Lemma.Ir.Execution.Inspection
