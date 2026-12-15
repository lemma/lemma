module
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenContext

/-! Package S2: the base of the proofs of the `given` family: the memo, `force` and the heap
functions on cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Classical

/-- A function that satisfies a specification ends. -/
theorem gv_spec_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ x, m = ok x ∧ p x := by
  refine Result.cases (motive := fun m => (m ⦃ r => p r ⦄) → ∃ x, m = ok x ∧ p x) m ?_ ?_ ?_ h
  · intro r hr; exact ⟨r, rfl, (spec_ok r).mp hr⟩
  · intro i k hk; exact absurd hk (by simp)
  · intro hd; exact absurd hd (by simp)

/-- Two places are equal when their frames and expressions are equal ids. -/
theorem gv_place_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) {a b : eval.outcome.Place} {α β : Place}
    (ha : PlaceRep nodes heap a α) (hb : PlaceRep nodes heap b β) :
    (a.frame = b.frame ∧ a.expr = b.expr) ↔ α = β := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hfa, hea⟩ := ha
    rw [h1] at hfa
    rw [h2] at hea
    exact Lists.placeFun ⟨hfa, hea⟩ hb
  · intro h
    subst h
    constructor
    · exact UScalar.eq_of_val_eq (hw.2.2.2.2.2.2.1 _ _ _ ha.1 hb.1)
    · exact UScalar.eq_of_val_eq (hwe.2.1 _ _ _ ha.2 hb.2)

/-- `get`: the outcome of a place in the memo. -/
theorem gv_get {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {p : eval.outcome.Place} {π : Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hm : MemoEntriesRep nodes heap memo es)
    (hd : (es.map (·.place)).Nodup) (hp : PlaceRep nodes heap p π) :
    eval.reads.get memo p ⦃ r =>
      match r with
      | none => Memo.ofEntries es π = none
      | some o => ∃ o', OutcomeRep nodes heap o o' ∧ Memo.ofEntries es π = some o' ⦄ := by
  refine spec_mono (Lists.memo_get_spec hw hwe hm hd hp) ?_
  intro r hr
  cases r <;> cases h : Memo.ofEntries es π <;> simp_all [OptOutcomeRep]

theorem gv_copy_ids_loop (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ a.val.length) (h : copy.val = a.val.take i.val) :
    eval.copies.copy_ids_loop a copy i ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids_loop eval.copies.copy_ids_loop.body
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ q.1.val = a.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by
        have := Slice.len_val a
        scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj']
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = a.val.length := by
        have := Slice.len_val a
        scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

/-- `copy_ids` copies. -/
theorem gv_copy_ids (a : Slice Usize) : eval.copies.copy_ids a ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids
  exact gv_copy_ids_loop a _ 0#usize (by simp) (by simp)

theorem gv_vec_ext {α : Type} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b :=
  (alloc.vec.Vec.eq_iff a b).mpr h

theorem gv_one_place (p : eval.outcome.Place) :
    eval.copies.one_place p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.copies.one_place alloc.vec.Vec.with_capacity
  step*

/-- What `force` of the thunk `T` gives: the places read and the outcome that `Forces` says, or the
place of the expression that the memo has no outcome of. -/
def GvForced (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (T : Ir.Thunk) : eval.reads.Forced → Prop
  | .Got rs o => ∃ rs' o', DoneRep nodes heap rs o rs' o' ∧ Forces (Memo.ofEntries es) T rs' o'
  | .Need q => ∃ (e : Expr) (Φ : Frame) (πq : Place), T = .pending e Φ ∧
      PlaceRep nodes heap q πq ∧ πq = ⟨Φ, e⟩ ∧ Memo.ofEntries es πq = none

/-- `force` of a thunk. -/
theorem gv_force {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {t : Usize} {T : Ir.Thunk}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hm : MemoEntriesRep nodes heap memo es)
    (hd : (es.map (·.place)).Nodup) (hT : ThunkRep nodes heap t.val T) :
    eval.reads.force heap memo t ⦃ r => GvForced nodes heap es T r ⦄ := by
  unfold eval.reads.force
  cases hT with
  | @ready i v x h hv =>
    have hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell)
        heap.cells t = ok (eval.heap.Cell.Ready v) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]
    rw [hc]
    simp only [bind_ok, spec_ok]
    refine ⟨[], .val x, ⟨.nil, .val hv⟩, .ready⟩
  | @pending i e f x Φ h he hf =>
    have hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell)
        heap.cells t = ok (eval.heap.Cell.Pending e f) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]
    rw [hc]
    simp only [bind_ok]
    have hp : PlaceRep nodes heap ({ frame := f, expr := e } : eval.outcome.Place) ⟨Φ, x⟩ :=
      ⟨hf, he⟩
    have hg := gv_get hw hwe hm hd hp
    step with hg as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨x, Φ, ⟨Φ, x⟩, rfl, hp, rfl, ho⟩
    | some o1 =>
      obtain ⟨o', hor, hmo⟩ := ho
      step with gv_one_place as ⟨v, hv⟩
      refine ⟨[⟨Φ, x⟩], o', ⟨?_, hor⟩, .pending hmo⟩
      rw [hv]
      exact .cons hp .nil

end Lemma.Link
