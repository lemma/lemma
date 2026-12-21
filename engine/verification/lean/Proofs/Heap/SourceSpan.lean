module
public import Proofs.Heap.Same

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

/-- The suffix comparison reads exactly the proposed range. Even for
repeated ids, it succeeds precisely when their entire order agrees. -/
theorem source_span_test (chunks : alloc.vec.Vec (alloc.vec.Vec Usize))
    (sources : Slice Usize) (chunk start : Usize) (v : alloc.vec.Vec Usize)
    (last : chunk.val = chunks.val.length - 1) (found : chunks.val[chunk.val]? = some v)
    (room : sources.val.length ≤ v.val.length)
    (offset : start.val = v.val.length - sources.val.length) :
    let s : eval.heap.Span := ⟨chunk,start,Slice.len sources⟩
    ∃ tail equal, eval.heap.range_of chunks.deref s = ok tail ∧
      ir.syntax.same_ids tail sources = ok equal ∧
      (equal = true ↔ SourceSuffix chunks.val sources.val) ∧
      (equal = true → SpanIn chunks.val s ∧ spanOf chunks.val s = sources.val ∧
        s.len.val = sources.val.length) := by
  let s : eval.heap.Span := ⟨chunk,start,Slice.len sources⟩
  have length : (Slice.len sources).val = sources.val.length := Slice.len_val sources
  have inside : SpanIn chunks.val s := by
    refine ⟨v,found,?_⟩
    simp only [s,length,offset]
    omega
  have read : spanOf chunks.val s = v.val.drop (v.val.length - sources.val.length) := by
    simp only [spanOf,s,found,length,offset]
    exact List.take_of_length_le (by rw [List.length_drop]; omega)
  let tail := spanSlice chunks.val s
  have contents : tail.val = v.val.drop (v.val.length - sources.val.length) :=
    (spanSlice_val _ _).trans read
  obtain ⟨equal,compares,iff⟩ := spec_imp_exists (Tt_same_ids tail sources)
  refine ⟨tail,equal,(range_of_eq_ok_iff _ _ _).mpr ⟨inside,spanSlice_val _ _⟩,compares,?_,?_⟩
  · rw [iff,contents]
    unfold SourceSuffix
    rw [← last,found]
    simp [room]
  · intro yes
    exact ⟨inside,(spanSlice_val _ _).symm.trans (iff.mp yes),Slice.len_val _⟩

theorem shared_sources_spec (chunks : alloc.vec.Vec (alloc.vec.Vec Usize))
    (sources : Slice Usize) :
    eval.heap.shared_sources chunks.deref sources ⦃ r => match r with
      | none => ¬ SourceSuffix chunks.val sources.val
      | some span => SourceSuffix chunks.val sources.val ∧ SpanIn chunks.val span ∧
        spanOf chunks.val span = sources.val ∧ span.len.val = sources.val.length ⦄ := by
  unfold eval.heap.shared_sources
  have empty : core.slice.Slice.is_empty chunks.deref = ok (decide (chunks.val.length = 0)) := by
    simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  by_cases zero : chunks.val.length = 0
  · have none := List.eq_nil_of_length_eq_zero zero
    simp [SourceSuffix,none]
  simp only [empty,zero,decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
  have count : (Slice.len chunks.deref).val = chunks.val.length := by simp
  obtain ⟨index,sub,atLast⟩ := usize_sub_ok (x := Slice.len chunks.deref) (y := 1#usize)
    (by simp only [count]; scalar_tac)
  have last : index.val = chunks.val.length - 1 := by rw [count] at atLast; simpa using atLast
  have inside : index.val < chunks.val.length := by omega
  let v := chunks.val[index.val]
  have found : chunks.val[index.val]? = some v := List.getElem?_eq_getElem inside
  have lookup : Slice.index_usize chunks.deref index = ok v := by
    apply slice_index_ok
    rw [deref_val]
    exact found
  simp only [sub,lookup,bind_ok]
  have size : (Slice.len sources).val = sources.val.length := Slice.len_val sources
  have width : v.len.val = v.val.length := alloc.vec.Vec.len_val v
  by_cases fits : Slice.len sources ≤ v.len
  · obtain ⟨start,offset,eq⟩ := usize_sub_ok (x := v.len) (y := Slice.len sources) (by scalar_tac)
    rw [size,width] at eq
    have room : sources.val.length ≤ v.val.length := by scalar_tac
    obtain ⟨tail,equal,read,cmp,iff,same⟩ :=
      source_span_test chunks sources index start v last found room eq
    simp only [fits,ite_true,offset,read,cmp,bind_ok]
    cases equal with
    | true =>
      simp only [ite_true,spec_ok]
      exact ⟨iff.mp rfl,same rfl⟩
    | false => simp [spec_ok,← iff]
  · have longer : ¬ sources.val.length ≤ v.val.length := by scalar_tac
    simp [fits,spec_ok,SourceSuffix,← last,found,longer]

/-- Every matching suffix is shared without growing or replacing any
chunk. Otherwise the ordinary append operation supplies the range. -/
theorem put_sources_cases (chunks : alloc.vec.Vec (alloc.vec.Vec Usize))
    (sources : Slice Usize) :
    (SourceSuffix chunks.val sources.val ∧ ∃ span,
      eval.heap.put_sources chunks sources = ok (span,chunks) ∧ SpanIn chunks.val span ∧
      spanOf chunks.val span = sources.val ∧ span.len.val = sources.val.length) ∨
    (¬ SourceSuffix chunks.val sources.val ∧ eval.heap.put_sources chunks sources =
      eval.heap.put core.marker.CopyUsize chunks sources (Array.to_slice (Std.Array.empty Usize))) := by
  obtain ⟨r,call,post⟩ := spec_imp_exists (shared_sources_spec chunks sources)
  unfold eval.heap.put_sources
  simp only [call,bind_ok]
  cases r with
  | none =>
    have lifted (x : Slice Usize) : Std.lift x = ok x := rfl
    refine .inr ⟨post,?_⟩
    simp only [lifted,bind_ok]
  | some span => exact .inl ⟨post.1,span,rfl,post.2⟩

end Lemma.Link.HeapSpec
