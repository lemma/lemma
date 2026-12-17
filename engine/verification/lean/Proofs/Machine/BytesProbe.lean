module
public import Proofs.Machine.BytesMatch

/-! Indexed lookup borrows rows, members and ids. A range probe can make
two independent numbers, including a first copy when the other has no number. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.orders Lemma.eval.keyed

namespace Lemma.Machine.GlobalBytes

theorem probeNumber {nodes h i ratio r} (wf : WfHeap nodes h)
    (call : number_of h i ratio = ok (some r)) : ProbeNumber h i r := by
  unfold number_of at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have pos := QueryCanon.vec_index_eq_ok idx
  have valid := wf.inv.valid _ _ pos
  cases c <;> try cases Result.ok_injective call
  case' Amount n m => cases m
  all_goals
    cases ratio <;> simp only [Bool.false_eq_true,↓reduceIte] at call <;> try cases Result.ok_injective call
    obtain ⟨x,make,done⟩ := (bind_eq_ok ..).mp call
    cases Option.some.inj (Result.ok_injective done)
    refine ⟨readValid valid make,_,_,pos,?_,numberRead valid make⟩
    first | exact .inl rfl | exact .inr ⟨_,rfl⟩

def ProbeOrder (h : eval.heap.Heap) (a b : Usize) (cmp : Option math.orders.Order) :=
  (∃ x y, h.cells.val[a.val]? = some (.Bool x) ∧ h.cells.val[b.val]? = some (.Bool y)) ∨
  (∃ s t, h.cells.val[a.val]? = some (.Text s) ∧ h.cells.val[b.val]? = some (.Text t)) ∨
  (∃ left right, ScalarRead h a left ∧ ScalarRead h b right ∧
    match left,right with
    | some x,some y => ScalarOrder x y cmp
    | _,_ => cmp = none) ∨
  ∃ ratio left right, number_of h a ratio = ok left ∧ number_of h b ratio = ok right ∧
    (∀ x, left = some x → ProbeNumber h a x) ∧ (∀ y, right = some y → ProbeNumber h b y) ∧
    match left,right with
    | some x,some y => ∃ o, math.rationals.compare x y = ok o ∧ ComparePath x y o ∧ cmp = some o
    | _,_ => cmp = none

theorem probePair {nodes h a b cmp} (wf : WfHeap nodes h) (ratio : Bool)
    (call : (do
      let left ← number_of h a ratio
      let right ← number_of h b ratio
      match left with
      | none => ok none
      | some x =>
        match right with
        | none => ok none
        | some y => do
          let o ← math.rationals.compare x y
          ok (some o)) = ok cmp) : ProbeOrder h a b cmp := by
  obtain ⟨left,getL,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨right,getR,call⟩ := (bind_eq_ok ..).mp call
  refine .inr (.inr (.inr ⟨ratio,left,right,getL,getR,?_,?_,?_⟩))
  · rintro x rfl; exact probeNumber wf getL
  · rintro y rfl; exact probeNumber wf getR
  cases left <;> cases right <;> try exact (Result.ok_injective call).symm
  obtain ⟨o,test,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨o,test,comparePath (probeNumber wf getL).1 (probeNumber wf getR).1 test,
    (Result.ok_injective call).symm⟩

private theorem numericProbe {nodes h a b cmp} (wf : WfHeap nodes h)
    (call : compare_numbers h a b = ok cmp) : ProbeOrder h a b cmp := by
  unfold compare_numbers at call
  obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨ratio,_,call⟩ := (bind_eq_ok ..).mp call
  exact probePair wf ratio call

private theorem symbolicProbe {h a b cmp} (reads : MatchReads h)
    (call : compare_symbolic h a b = ok cmp) : ProbeOrder h a b cmp := by
  unfold compare_symbolic at call
  obtain ⟨left,l,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨right,r,call⟩ := (bind_eq_ok ..).mp call
  have x := reads.1 _ _ l
  have y := reads.1 _ _ r
  refine .inr (.inr (.inl ⟨left,right,x,y,?_⟩))
  cases left <;> cases right <;> try exact (Result.ok_injective call).symm
  exact reads.2.1 _ _ _ (x.2.1 _ rfl) (y.2.1 _ rfl) call

set_option maxHeartbeats 800000 in
theorem probeOrder {nodes h a b cmp} (wf : WfHeap nodes h) (reads : MatchReads h)
    (call : op_cmp h a b = ok cmp) : ProbeOrder h a b cmp := by
  unfold op_cmp at call
  obtain ⟨l,getL,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨r,getR,call⟩ := (bind_eq_ok ..).mp call
  cases l <;> cases r <;> first
    | exact numericProbe wf call
    | exact symbolicProbe reads call
    | exact .inl ⟨_,_,QueryCanon.vec_index_eq_ok getL,QueryCanon.vec_index_eq_ok getR⟩
    | exact .inr (.inl ⟨_,_,QueryCanon.vec_index_eq_ok getL,QueryCanon.vec_index_eq_ok getR⟩)

abbrev spanProbe (h : eval.heap.Heap) (rows : Slice eval.heap.Row) (vs members keys : Slice Usize)
    (p : Usize) (z : Usize × Usize) := match_in_spans_loop.body h rows vs members keys p z.1 z.2

def SpanPath (h : eval.heap.Heap) (rows : Slice eval.heap.Row) (vs members keys : Slice Usize)
    (p : Usize) (lo : Usize) :=
  History (spanProbe h rows vs members keys p) (fun z out => match out with
    | .done i => i = z.1
    | .cont _ => ∃ j start probe cmp, keyStart h j start ∧ keys.val[p.val]? = some probe ∧
      op_cmp h start probe = ok cmp ∧ ProbeOrder h start probe cmp)
    (0#usize,members.len) lo
where
  keyStart (heap : eval.heap.Heap) (id start : Usize) := ∃ k, kind_and_start heap id = ok (k,start)

theorem spanPath {nodes h rows vs members keys p lo} (wf : WfHeap nodes h) (reads : MatchReads h)
    (call : match_in_spans_loop h rows vs members keys p 0#usize members.len = ok lo) :
    SpanPath h rows vs members keys p lo := by
  refine okHistory call ?_
  rintro ⟨a,b⟩ out body
  dsimp only [spanProbe,match_in_spans_loop.body] at body
  split at body
  · iterate 7 obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨k,start⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨probe,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨cmp,test,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨gt,-,body⟩ := (bind_eq_ok ..).mp body
    split at body
    · cases Result.ok_injective body
      exact ⟨_,start,probe,cmp,⟨k,make⟩,QueryCanon.slice_index_eq_ok idx,test,probeOrder wf reads test⟩
    · obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨_,start,probe,cmp,⟨k,make⟩,QueryCanon.slice_index_eq_ok idx,test,probeOrder wf reads test⟩
  · cases Result.ok_injective body
    rfl

def Candidate (h : eval.heap.Heap) (rows : Slice eval.heap.Row) (vs members : Slice Usize)
    (ks : Slice primitives.Sc) (j : Usize) (found : Option Usize) :=
  ∃ i row key hit, members.val[j.val]? = some i ∧ rows.val[i.val]? = some row ∧
    key_of vs row = ok key ∧ key_matches h key ks = ok hit ∧ KeyMatchPath h key ks hit ∧
    found = if hit then some i else none

def GroupProbe (h : eval.heap.Heap) (rows : Slice eval.heap.Row) (vs members keys : Slice Usize)
    (ks : Slice primitives.Sc) (offset : Usize) (found : Option Usize) :=
  if offset = 0#usize then match_in_group h rows vs members ks = ok found ∧
    (if members.val = [] then found = none else Candidate h rows vs members ks 0#usize found)
  else ∃ p lo, offset - 1#usize = ok p ∧ match_in_spans h rows vs members keys ks p = ok found ∧
    SpanPath h rows vs members keys p lo ∧
    if lo > 0#usize then ∃ j, lo - 1#usize = ok j ∧ Candidate h rows vs members ks j found
    else found = none

theorem pointProbe {h rows vs members keys ks found} (reads : MatchReads h)
    (valid : ∀ x ∈ (ks : Slice primitives.Sc).val, ScalarValid x)
    (call : match_in_group h rows vs members ks = ok found) :
    GroupProbe h rows vs members keys ks 0#usize found := by
  simp only [GroupProbe,↓reduceIte]
  refine ⟨call,?_⟩
  simp only [match_in_group,core.slice.Slice.is_empty,bind_ok,decide_eq_true_eq,
    Slice.length,List.length_eq_zero_iff] at call
  split at call
  · rename_i empty
    rw [ite_eq_left empty]
    exact (Result.ok_injective call).symm
  rename_i nonempty
  rw [ite_eq_right nonempty]
  obtain ⟨i,idx,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨row,get,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨key,slice,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨hit,test,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨i,row,key,hit,QueryCanon.slice_index_eq_ok idx,QueryCanon.slice_index_eq_ok get,slice,test,
    keyMatchPath reads valid test,by cases hit <;> exact (Result.ok_injective call).symm⟩

theorem rangeProbe {nodes h rows vs members keys ks offset p found}
    (wf : WfHeap nodes h) (reads : MatchReads h)
    (valid : ∀ x ∈ (ks : Slice primitives.Sc).val, ScalarValid x)
    (ne : offset ≠ 0#usize) (sub : offset - 1#usize = ok p)
    (call : match_in_spans h rows vs members keys ks p = ok found) :
    GroupProbe h rows vs members keys ks offset found := by
  unfold GroupProbe
  rw [ite_eq_right ne]
  have run := call
  unfold match_in_spans at call
  obtain ⟨lo,scan,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨p,lo,sub,run,spanPath wf reads scan,?_⟩
  split at call
  · rename_i pos
    rw [ite_eq_left pos]
    obtain ⟨j,dec,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨i,idx,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨row,get,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨key,slice,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨hit,test,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨j,dec,i,row,key,hit,QueryCanon.slice_index_eq_ok idx,QueryCanon.slice_index_eq_ok get,
      slice,test,keyMatchPath reads valid test,?_⟩
    simp only [idx,bind_ok] at call
    cases hit <;> exact (Result.ok_injective call).symm
  · rename_i zero
    rw [ite_eq_right zero]
    exact (Result.ok_injective call).symm

end Lemma.Machine.GlobalBytes
