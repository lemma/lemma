module
public import Proofs.Query.InspectionReady
public import Proofs.Query.InspectionLeaf

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryMust InspectionScan InspectionMarks Lemma.Link.Lists

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

theorem Advanced.free {valid : query.inspection.Scan → heap.Heap → Prop}
    (here : live state prior) (pass : Passed m prior) (r : valid dst h) :
    Advanced m live prior valid (ok (.Ok (),dst,h,state)) (ok (.Ok (),dst,h,())) :=
  ⟨[],by simp [Addressable],dst,h,state,.inl ⟨rfl,by simpa,by simpa,r,rfl⟩⟩

theorem Ready.marked (r : Ready nodes c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some e)
    (onMark : scan.marks.val[n]? = some true)
    (noLeaf : ∀ k, ¬Leaf e.place k)
    (length : dst.marks.val.length = scan.marks.val.length)
    (edges : ∀ (j : Nat) (a : Entry), es[j]? = some a →
      (dst.marks.val[j]? = some true ↔ scan.marks.val[j]? = some true ∨ Edge c.prog e.place a.place))
    (same : dst.keys = scan.keys) :
    Ready nodes c es memo bound keys n dst h ∧ Stepped c es n scan dst h h := by
  have stores : ∀ S, KSet h (.Keys scan.keys) S →
      KSet h (.Keys dst.keys) {k | k ∈ S ∨ Leaf e.place k} := by
    intro S prev
    simpa only [same,noLeaf,or_false,Set.ofPred_mem_eq] using prev
  refine ⟨r.advance answer get onMark ((Grew.refl r.2.1).mono (by omega)) length edges stores,?_⟩
  intro a ha
  obtain rfl : e = a := Option.some.inj (get.symm.trans ha)
  exact ⟨fun s f => f.advance answer get onMark length edges (stores _ f.keys),
    .inl ⟨noLeaf,same⟩⟩

end Lemma.Ir.Execution.Inspection
