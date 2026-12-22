module
public import Proofs.ExecutionList
public import Proofs.Heap.SourceSpan

/-! A nonempty violation uses the existing ordered suffix when it
matches. Otherwise the reserved payload is exactly the missing range. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

theorem source_payload {original : alloc.vec.Vec (alloc.vec.Vec Usize)} {ts : Slice Usize}
    (nonempty : ts.val ≠ []) (missing : ¬ SourceSuffix original.val ts.val) :
    PayloadLaw Usize.Insts.Lemma_irEvalHeapPayload heap.Heap.ids (.Violation ts) ts.len original := by
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [Usize.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows eq fresh room pushed
    subst original
    refine ⟨{h with ids := rows},by simp [
      Usize.Insts.Lemma_irEvalHeapPayload.publish,pushed],?_⟩
    obtain ⟨_,write,added⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec h.ids (alloc.vec.Vec.new Usize) room)
    cases ok_injective (write.symm.trans pushed)
    have absent : ¬ SourceSuffix rows.val ts.val := by
      intro found
      obtain ⟨chunk,atEnd,le,_⟩ := found
      simp only [added,List.length_append,List.length_singleton,Nat.add_sub_cancel,
        List.getElem?_concat_length] at atEnd
      cases atEnd
      exact nonempty (List.length_eq_zero_iff.mp (by simpa [alloc.vec.Vec.new] using le))
    have old := ((put_sources_cases h.ids ts).resolve_left (fun h => missing h.1)).2
    have recent := ((put_sources_cases rows ts).resolve_left (fun h => absent h.1)).2
    have put := fresh_same core.marker.CopyUsize (left := ts)
      (right := Array.to_slice (Std.Array.empty Usize)) (by simp) fresh room pushed
    have same : heap.Heap.place {h with ids := rows} (.Violation ts) =
        h.place (.Violation ts) := by
      simp only [heap.Heap.place,old,recent,put]
    simp only [heap.Heap.insert_new,same]

theorem Collector.violation {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {cell word header stride id : Usize} {h out : heap.Heap} {sources : Slice Usize}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : h.cells.val.length + 2 ≤ Usize.max) (few : h.ids.val.length ≤ h.cells.val.length)
    (nonempty : sources.val ≠ [])
    (ordinary : h.intern (.Violation sources) = ok (id,out)) :
    ∃ writes, Collection h.cells.val.length sources.val.length 8 writes ∧ ∃ next,
      (h.try_violation host sources state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_violation host sources state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨hit,call,post⟩ := spec_imp_exists (shared_sources_spec h.ids sources)
  unfold heap.Heap.try_violation
  simp only [call,bind_ok]
  cases hit with
  | none =>
    exact b.complete width here paid room le_rfl few (Slice.len_val sources)
      (source_payload nonempty post) ordinary
  | some span =>
    exact b.single (d := .Violation sources) width here paid post.1 room le_rfl ordinary

end Lemma.Ir.Execution
