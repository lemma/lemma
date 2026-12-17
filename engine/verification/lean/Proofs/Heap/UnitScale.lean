module
public import Proofs.Heap.OnePlace
public import Generated.Funs
public import Proofs.Heap.Bind

/-! A symbolic scale cannot select the absent-number result of size_out.
The returned heap and outcome are fixed by the sign decision or the
corresponding requirement raised at the size frame. -/
@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.HeapSpec

namespace Lemma.Link.ExactHeap

variable {ctx : eval.context.Ctx} {h h' : eval.heap.Heap} {f m u v : Usize}
    {id : eval.exact.StoredQuadratic} {dim : eval.heap.Span}

def atSlot (h : eval.heap.Heap) (v : Usize) (c : eval.heap.Cell) : Prop :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells v = ok c

theorem size_positive (slot : atSlot h v (.Radical id dim))
    {a : math.quadratic.Quadratic} (read : eval.exact.read h id = ok a)
    (decision : (do
      let q ← math.rationals.zero
      let z ← math.quadratic.rational q a
      math.quadratic.less_or_equal a z) = ok (some false)) :
    eval.units.size_out ctx h f m u (.Val v) = ok (some (.Val v),h) := by
  obtain ⟨q,hq,decision⟩ := (bind_eq_ok ..).mp decision
  obtain ⟨z,hz,decision⟩ := (bind_eq_ok ..).mp decision
  unfold atSlot at slot
  simp only [eval.units.size_out,slot,read,hq,hz,decision,bind_ok,Bool.false_eq_true,
    ite_false,ite_true]

theorem size_radical_present (slot : atSlot h v (.Radical id dim))
    {out : Option eval.outcome.Outcome}
    (call : eval.units.size_out ctx h f m u (.Val v) = ok (out,h')) :
    ∃ o, out = some o := by
  unfold atSlot at slot
  simp only [eval.units.size_out,slot,bind_ok] at call
  obtain ⟨a,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨z,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨result,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨positive,_,call⟩ := (bind_eq_ok ..).mp call
  cases positive with
  | none =>
    obtain ⟨ids,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨o,w⟩,_,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨o,rfl⟩
  | some b =>
    cases b
    · obtain ⟨⟨o,w⟩,_,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨o,rfl⟩
    · cases Result.ok_injective call
      exact ⟨_,rfl⟩

theorem size_pair_present {pair : eval.exact.StoredPair}
    (slot : atSlot h v (.Pair pair dim)) {out : Option eval.outcome.Outcome}
    (call : eval.units.size_out ctx h f m u (.Val v) = ok (out,h')) :
    ∃ o, out = some o := by
  unfold atSlot at slot
  simp only [eval.units.size_out,slot,bind_ok] at call
  obtain ⟨ids,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨o,w⟩,_,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨o,rfl⟩

theorem size_nonpositive (slot : atSlot h v (.Radical id dim))
    {a : math.quadratic.Quadratic} (read : eval.exact.read h id = ok a)
    (decision : (do
      let q ← math.rationals.zero
      let z ← math.quadratic.rational q a
      math.quadratic.less_or_equal a z) = ok (some true))
    {o : eval.outcome.Outcome}
    (raised : eval.outcomes.raise ctx h f (.ExactScalePositive m u v) = ok (o,h')) :
    eval.units.size_out ctx h f m u (.Val v) = ok (some o,h') := by
  obtain ⟨q,hq,decision⟩ := (bind_eq_ok ..).mp decision
  obtain ⟨z,hz,decision⟩ := (bind_eq_ok ..).mp decision
  unfold atSlot at slot
  simp only [eval.units.size_out,slot,read,hq,hz,decision,bind_ok,Bool.false_eq_true,
    ite_false,ite_true,raised,uncurry_apply_pair]

theorem size_undecided (slot : atSlot h v (.Radical id dim))
    {a : math.quadratic.Quadratic} (read : eval.exact.read h id = ok a)
    (decision : (do
      let q ← math.rationals.zero
      let z ← math.quadratic.rational q a
      math.quadratic.less_or_equal a z) = ok none)
    {ids : alloc.vec.Vec Usize} (copy : eval.copies.one_id v = ok ids)
    {o : eval.outcome.Outcome}
    (raised : eval.outcomes.raise ctx h f (.PrecisionEnough .Gt ids) = ok (o,h')) :
    eval.units.size_out ctx h f m u (.Val v) = ok (some o,h') := by
  obtain ⟨q,hq,decision⟩ := (bind_eq_ok ..).mp decision
  obtain ⟨z,hz,decision⟩ := (bind_eq_ok ..).mp decision
  unfold atSlot at slot
  simp only [eval.units.size_out,slot,read,hq,hz,decision,bind_ok,copy,raised,uncurry_apply_pair]

theorem size_pair (slot : atSlot h v (.Pair pair dim))
    {ids : alloc.vec.Vec Usize} (copy : eval.copies.one_id v = ok ids)
    {o : eval.outcome.Outcome}
    (raised : eval.outcomes.raise ctx h f (.PrecisionEnough .Gt ids) = ok (o,h')) :
    eval.units.size_out ctx h f m u (.Val v) = ok (some o,h') := by
  unfold atSlot at slot
  simp only [eval.units.size_out,slot,bind_ok,copy,raised,uncurry_apply_pair]

/-- For every possible comparison result, a decoded radical and the two
violation producers suffice for a completed size step. Only the producer
for the selected branch is needed. -/
theorem size_complete (slot : atSlot h v (.Radical id dim))
    {a : math.quadratic.Quadratic} (read : eval.exact.read h id = ok a)
    {result : Option Bool}
    (decision : (do
      let q ← math.rationals.zero
      let z ← math.quadratic.rational q a
      math.quadratic.less_or_equal a z) = ok result)
    (invalid : result = some true → ∃ o w,
      eval.outcomes.raise ctx h f (.ExactScalePositive m u v) = ok (o,w))
    (limit : result = none → ∃ ids o w, eval.copies.one_id v = ok ids ∧
      eval.outcomes.raise ctx h f (.PrecisionEnough .Gt ids) = ok (o,w)) :
    ∃ o w, eval.units.size_out ctx h f m u (.Val v) = ok (some o,w) ∧
      (result = some false → o = .Val v ∧ w = h) := by
  cases result with
  | none =>
    obtain ⟨ids,o,w,copy,raised⟩ := limit rfl
    exact ⟨o,w,size_undecided slot read decision copy raised,by simp⟩
  | some b =>
    cases b with
    | false => exact ⟨_,_,size_positive slot read decision,by simp⟩
    | true =>
      obtain ⟨o,w,raised⟩ := invalid rfl
      exact ⟨o,w,size_nonpositive slot read decision raised,by simp⟩

/-- A completed size check commits one read of the defining expression. -/
theorem size_step {memo : eval.outcome.Memo} {place : eval.outcome.Place}
    {i d e : Usize} {input output : eval.outcome.Outcome}
    (frame : eval.units.is_size_frame h place.frame = ok true)
    (instanceAt : eval.cells.frame_instance h place.frame = ok i)
    (definitionAt : eval.cells.instance_definition h i = ok d)
    (row : eval.context.Ctx.size_row ctx d m u = ok (some e))
    (hit : eval.reads.get memo { place with expr := e } = ok (some input))
    (size : eval.units.size_out ctx h place.frame m u input = ok (some output,h')) :
    ∃ deps, eval.steps.step_size_of ctx h memo place m u = ok (.Done deps output,h') ∧
      deps.val = [{ place with expr := e }] := by
  obtain ⟨deps,eq,contents⟩ := Lemma.Proofs.spec_imp_exists (Lists.one_place_spec { place with expr := e })
  refine ⟨deps,?_,contents⟩
  simp only [eval.steps.step_size_of, frame, massert, ite_true, bind_ok, instanceAt,
    definitionAt, row, hit, size, uncurry_apply_pair, eq]

end Lemma.Link.ExactHeap
