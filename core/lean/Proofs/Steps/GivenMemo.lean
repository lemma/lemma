module
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenContext

/-! Package S2: the base of the proofs of the `given` family: the memo, `force` and the heap
functions on cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Classical

/-- The first entry of the memo whose place is the place. -/
theorem gv_index_of_loop (memo : eval.outcome.Memo) (p : eval.outcome.Place)
    (P : eval.outcome.Entry → Bool)
    (hP : ∀ e ∈ memo.entries.val, eval.outcome.same_place e.place p = ok (P e))
    (found : Option Usize) (i : Usize) (hi : i.val ≤ memo.entries.val.length)
    (hf : found.map (·.val) = (memo.entries.val.findIdx? P).bind (Option.guard fun k => decide (k < i.val))) :
    eval.outcome.Memo.index_of_loop memo p found i
      ⦃ r => r.map (·.val) = memo.entries.val.findIdx? P ⦄ := by
  unfold eval.outcome.Memo.index_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => memo.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ memo.entries.val.length ∧
      q.1.map (·.val) = (memo.entries.val.findIdx? P).bind (Option.guard fun k => decide (k < q.2.val)))
  · rintro ⟨fnd, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcome.Memo.index_of_loop.body
    generalize hF : memo.entries.val.findIdx? P = F at hq ⊢
    by_cases hn : fnd.isSome
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hn
      simp only [core.option.Option.is_none, hk, Option.isNone_some]
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      subst hk
      cases F with
      | none => simp at hq
      | some f =>
        by_cases hfj : f < j.val
        · simp [Option.guard, hfj] at hq
          simp [hq]
        · simp [Option.guard, hfj] at hq
    · have hn' : fnd = none := by simpa using hn
      subst hn'
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hF1 : ∀ k, F = some k → ∃ h : k < memo.entries.val.length,
          P (memo.entries.val[k]) = true ∧ ∀ (i : ℕ) (hi : i < k), ¬ P (memo.entries.val[i]'(by omega)) = true := by
        intro k hk
        rw [← hF] at hk
        exact List.findIdx?_eq_some_iff_getElem.mp hk
      have hF0 : F = none → ∀ x ∈ memo.entries.val, P x = false := by
        intro h
        rw [← hF] at h
        exact List.findIdx?_eq_none_iff.mp h
      have hge : ∀ f, F = some f → j.val ≤ f := by
        intro f hf'
        by_contra hlt
        rw [hf'] at hq
        simp [Option.guard, show f < j.val by omega] at hq
      step*
      · rename_i hlt
        subst e_post
        have hj' : j.val < memo.entries.val.length := by scalar_tac
        rw [hP _ (List.getElem_mem hj')]
        simp only [Aeneas.Std.bind_ok]
        split
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_some]
          cases hFc : F with
          | none =>
            have := hF0 hFc _ (List.getElem_mem hj')
            simp [hl] at this
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f = j.val := by
              by_contra hne
              exact hfb j.val (by omega) (by simpa using hl)
            subst this
            simp [Option.guard, hi2]
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_none]
          cases hFc : F with
          | none => rfl
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f ≠ j.val := by
              intro heq
              subst heq
              exact hl (by simpa using hfp)
            simp only [Option.bind_some, Option.guard, hi2]
            simp [show ¬ f < j.val + 1 by omega]
      · rename_i hlt
        have hj' : j.val = memo.entries.val.length := by scalar_tac
        cases hFc : F with
        | none => rfl
        | some f =>
          obtain ⟨hfl, _, _⟩ := hF1 f hFc
          have := hge f hFc
          omega
  · exact ⟨hi, hf⟩


/-- A function that satisfies a specification ends. -/
theorem gv_spec_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ x, m = ok x ∧ p x := by
  refine Result.cases (motive := fun m => (m ⦃ r => p r ⦄) → ∃ x, m = ok x ∧ p x) m ?_ ?_ ?_ h
  · intro r hr; exact ⟨r, rfl, (spec_ok r).mp hr⟩
  · intro i k hk; exact absurd hk (by simp)
  · intro hd; exact absurd hd (by simp)

theorem gv_same_place (a b : eval.outcome.Place) :
    eval.outcome.same_place a b = ok (decide (a.frame = b.frame ∧ a.expr = b.expr)) := by
  unfold eval.outcome.same_place
  by_cases h1 : a.frame = b.frame <;> by_cases h2 : a.expr = b.expr <;> simp [h1, h2]

/-- The index of the first entry of the memo whose place is the place. -/
theorem gv_index_of (memo : eval.outcome.Memo) (p : eval.outcome.Place) :
    eval.outcome.Memo.index_of memo p ⦃ r =>
      r.map (·.val) = memo.entries.val.findIdx?
        (fun e => decide (e.place.frame = p.frame ∧ e.place.expr = p.expr)) ⦄ := by
  unfold eval.outcome.Memo.index_of
  apply gv_index_of_loop memo p _ (fun e _ => gv_same_place e.place p) none 0#usize (by simp)
  cases memo.entries.val.findIdx? (fun e => decide (e.place.frame = p.frame ∧ e.place.expr = p.expr)) <;>
    simp [Option.guard]

/-- Related lists have the same first index of related tests. -/
theorem gv_forall₂_findIdx {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    {P : α → Bool} {Q : β → Bool} (h : List.Forall₂ R l₁ l₂) (hpq : ∀ x y, R x y → P x = Q y) :
    l₁.findIdx? P = l₂.findIdx? Q := by
  induction h with
  | nil => simp
  | @cons x y xs ys hr _ ih =>
    simp only [List.findIdx?_cons, hpq x y hr, ih]

theorem gv_find_eq_getElem {α : Type} {l : List α} {Q : α → Bool} {i : Nat}
    (h : l.findIdx? Q = some i) : l.find? Q = l[i]? := by
  obtain ⟨hi, hq, hb⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getElem?_eq_getElem hi]
  apply List.find?_eq_some_iff_getElem.mpr
  exact ⟨hq, i, hi, rfl, fun j hj => by simpa using hb j hj⟩

/-- Two places are equal when their frames and expressions are equal ids. -/
theorem gv_place_eq {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) (hwe : WfExprs nodes) {a b : eval.outcome.Place} {α β : Place}
    (ha : PlaceRep nodes cells a α) (hb : PlaceRep nodes cells b β) :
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
theorem gv_get {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {memo : eval.outcome.Memo} {es : List Entry} {p : eval.outcome.Place} {π : Place}
    (hw : WfHeap nodes cells) (hwe : WfExprs nodes) (hm : MemoRep nodes cells memo es)
    (hp : PlaceRep nodes cells p π) :
    eval.reads.get memo p ⦃ r =>
      match r with
      | none => Memo.ofEntries es π = none
      | some o => ∃ o', OutcomeRep nodes cells o o' ∧ Memo.ofEntries es π = some o' ⦄ := by
  unfold eval.reads.get
  have hi := gv_index_of memo p
  step with hi as ⟨o, ho⟩
  have hfi := gv_forall₂_findIdx (P := fun e : eval.outcome.Entry =>
      decide (e.place.frame = p.frame ∧ e.place.expr = p.expr))
    (Q := fun x : Entry => decide (x.place = π)) hm (by
      intro e x hex
      simp only [decide_eq_decide]
      exact gv_place_eq hw hwe hex.1 hp)
  rw [hfi] at ho
  cases o with
  | none =>
    simp only [spec_ok]
    unfold Memo.ofEntries
    have hn : es.findIdx? (fun x => decide (x.place = π)) = none := by simpa using ho.symm
    have : es.find? (fun x => decide (x.place = π)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.findIdx?_eq_none_iff.mp hn x hx
      simpa using this
    simp [this]
  | some i =>
    have ho' : es.findIdx? (fun x => decide (x.place = π)) = some i.val := by simpa using ho.symm
    have h1 := given_forall₂_getElem? hm i.val
    have hfind := gv_find_eq_getElem ho'
    obtain ⟨hlt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp ho'
    have hlt' : i.val < memo.entries.val.length := by
      have := hm.length_eq; omega
    have hidx : memo.entries.val[i.val]? = some memo.entries.val[i.val] :=
      List.getElem?_eq_getElem hlt'
    rw [hidx, List.getElem?_eq_getElem hlt] at h1
    have hii : i.val < (memo.entries.val).length := hlt'
    have hge : memo.entries.index_usize i = ok memo.entries.val[i.val] := by
      simp [alloc.vec.Vec.index_usize, hidx]
    simp only [hge, bind_ok, spec_ok]
    refine ⟨es[i.val].outcome, h1.2.1, ?_⟩
    unfold Memo.ofEntries
    have : es.find? (fun x => decide (x.place = π)) = some es[i.val] := by
      rw [hfind, List.getElem?_eq_getElem hlt]
    simp [this]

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

/-- `copy_outcome` is the identity. -/
theorem gv_copy_outcome (o : eval.outcome.Outcome) : eval.copies.copy_outcome o ⦃ r => r = o ⦄ := by
  unfold eval.copies.copy_outcome
  cases o with
  | Val v => simp [spec_ok]
  | Violation v =>
    have h := gv_copy_ids (alloc.vec.Vec.deref v)
    step with h as ⟨c, hc⟩
    congr 1
    apply gv_vec_ext
    simpa [alloc.vec.Vec.deref] using hc

theorem gv_one_place (p : eval.outcome.Place) :
    eval.copies.one_place p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.copies.one_place
  step*

/-- What `force` of the thunk `T` gives: the places read and the outcome that `Forces` says, or the
place of the expression that the memo has no outcome of. -/
def GvForced (nodes : List ir.program.Node) (cells : List eval.heap.Cell) (es : List Entry)
    (T : Ir.Thunk) : eval.reads.Forced → Prop
  | .Got rs o => ∃ rs' o', DoneRep nodes cells rs o rs' o' ∧ Forces (Memo.ofEntries es) T rs' o'
  | .Need q => ∃ (e : Expr) (Φ : Frame) (πq : Place), T = .pending e Φ ∧
      PlaceRep nodes cells q πq ∧ πq = ⟨Φ, e⟩ ∧ Memo.ofEntries es πq = none

/-- `force` of a thunk. -/
theorem gv_force {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {t : Usize} {T : Ir.Thunk}
    (hw : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) (hm : MemoRep nodes heap.cells.val memo es)
    (hT : ThunkRep nodes heap.cells.val t.val T) :
    eval.reads.force heap memo t ⦃ r => GvForced nodes heap.cells.val es T r ⦄ := by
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
    have hp : PlaceRep nodes heap.cells.val ({ frame := f, expr := e } : eval.outcome.Place) ⟨Φ, x⟩ :=
      ⟨hf, he⟩
    have hg := gv_get hw hwe hm hp
    step with hg as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨x, Φ, ⟨Φ, x⟩, rfl, hp, rfl, ho⟩
    | some o1 =>
      obtain ⟨o', hor, hmo⟩ := ho
      step with gv_one_place as ⟨v, hv⟩
      step with gv_copy_outcome as ⟨o2, ho2⟩
      subst ho2
      refine ⟨[⟨Φ, x⟩], o', ⟨?_, hor⟩, .pending hmo⟩
      rw [hv]
      exact .cons hp .nil

end Lemma.Link
