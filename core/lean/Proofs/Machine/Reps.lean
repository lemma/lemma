module
public import Proofs.Machine.Stacks
public import Proofs.Machine.Abs
public import Proofs.Steps.ListsMono
public import Proofs.Steps.ListsSrcFun
public import Proofs.Steps.ListsHeapFun
public import Proofs.Steps.ListsExprFun

/-! Package M (the machine): `same_place` and `Memo::index_of` against the places of the Lean, on a
heap that is well formed (an id stands for one place and a place has one id). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The frame ids of a heap that is well formed are one to one. -/
theorem frame_inj {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {i j : Nat} {Φ : Frame} (hi : FrameRep nodes cells i Φ)
    (hj : FrameRep nodes cells j Φ) : i = j := by
  obtain ⟨-, -, -, -, -, -, hf, -⟩ := hw
  exact hf i j Φ hi hj

/-- A place of the Lean has at most one Rust place on a heap and a table that are well formed. -/
theorem placeRep_inj {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {a b : eval.outcome.Place} {x : Place}
    (ha : PlaceRep nodes cells a x) (hb : PlaceRep nodes cells b x) :
    a.frame = b.frame ∧ a.expr = b.expr := by
  obtain ⟨-, hi, -⟩ := hn
  constructor
  · exact UScalar.eq_of_val_eq (frame_inj hw ha.1 hb.1)
  · exact UScalar.eq_of_val_eq (hi _ _ _ ha.2 hb.2)

/-- `same_place` is equality of the places of the Lean. -/
theorem same_place_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {a b : eval.outcome.Place} {x y : Place}
    (ha : PlaceRep nodes cells a x) (hb : PlaceRep nodes cells b y) :
    eval.outcome.same_place a b ⦃ r => r = true ↔ x = y ⦄ := by
  unfold eval.outcome.same_place
  split_ifs with hf
  · simp only [spec_ok]
    by_cases he : a.expr = b.expr
    · simp only [he, decide_true, true_iff]
      have h1 : FrameRep nodes cells b.frame.val y.frame := hb.1
      have h2 : FrameRep nodes cells b.frame.val x.frame := hf ▸ ha.1
      have h3 : ExprRep nodes b.expr.val x.expr := he ▸ ha.2
      cases x; cases y
      simp only [Place.mk.injEq]
      exact ⟨frameFun h2 _ h1, exprFun h3 _ hb.2⟩
    · simp only [he, decide_false, Bool.false_eq_true, false_iff]
      intro hxy
      subst hxy
      exact he (placeRep_inj hn hw ha hb).2
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro hxy
    subst hxy
    exact hf (placeRep_inj hn hw ha hb).1

/-! ## The entries of a memo -/

/-- The entries of a memo stand for the entries of the Lean, one for one. -/
theorem memoRep_get {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {m : eval.outcome.Memo} {es : List Entry} (h : MemoRep nodes cells m es) :
    m.entries.val.length = es.length ∧ ∀ (i : Nat) (e : Entry), es[i]? = some e →
      ∃ x, m.entries.val[i]? = some x ∧ EntryRep nodes cells x e := by
  have hl := List.Forall₂.length_eq h
  refine ⟨hl, fun i e he => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  have hi' : i < m.entries.val.length := by omega
  refine ⟨m.entries.val[i], List.getElem?_eq_getElem hi', ?_⟩
  exact List.forall₂_iff_get.mp h |>.2 i hi' hi

/-- What `index_of` finds: none when no entry has the place, and otherwise the index of an entry
that has it. -/
def IndexOfPost (es : List Entry) (π : Place) (r : Option Usize) : Prop :=
  (r = none ↔ ∀ e ∈ es, e.place ≠ π) ∧ ∀ k, r = some k → ∃ e, es[k.val]? = some e ∧ e.place = π

theorem index_of_loop_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep nodes cells m es) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes cells p π) (found : Option Usize) (i : Usize)
    (hi : i.val ≤ es.length)
    (hnone : found = none → ∀ (j : Nat) (e : Entry), j < i.val → es[j]? = some e → e.place ≠ π)
    (hsome : ∀ k, found = some k → ∃ e, es[k.val]? = some e ∧ e.place = π) :
    eval.outcome.Memo.index_of_loop m p found i ⦃ r => IndexOfPost es π r ⦄ := by
  obtain ⟨hlen, hget⟩ := memoRep_get hm
  unfold eval.outcome.Memo.index_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => es.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.length ∧
      (q.1 = none → ∀ (j : Nat) (e : Entry), j < q.2.val → es[j]? = some e → e.place ≠ π) ∧
      ∀ k, q.1 = some k → ∃ e, es[k.val]? = some e ∧ e.place = π)
  · rintro ⟨f, j⟩ ⟨hj, hn1, hs1⟩
    simp only at hj hn1 hs1 ⊢
    unfold eval.outcome.Memo.index_of_loop.body
    have hnil : ∀ (e : Entry), e ∈ es → ∃ (t : Nat), es[t]? = some e := fun e he =>
      List.mem_iff_getElem?.mp he
    rcases f with _ | k
    · simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hlt : j < m.entries.len
      · have hlt' : j.val < es.length := by simpa [hlen] using hlt
        obtain ⟨e, he⟩ : ∃ e, es[j.val]? = some e :=
          ⟨es[j.val], List.getElem?_eq_getElem hlt'⟩
        obtain ⟨x, hx, hxe⟩ := hget j.val e he
        have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Entry)
            m.entries j = ok x := by
          simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]
        simp only [hlt, ite_true, hx', bind_ok]
        have hsp := same_place_spec hn hw hxe.1 hp
        step with hsp as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ite_true, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, by simp, ?_, by omega⟩
          intro k hk
          have hk' : k = j := by simpa using hk.symm
          subst hk'
          exact ⟨e, he, (hb.mp hbt) ▸ rfl⟩
        · have hbf : b = false := by simpa using hbt
          subst hbf
          simp only [Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by simp, by omega⟩
          intro _ j' e' hj' he'
          by_cases hjj : j' = j.val
          · subst hjj
            rw [he] at he'
            cases he'
            intro hpe
            exact hbt (hb.mpr hpe)
          · exact hn1 rfl j' e' (by omega) he'
      · have hlt' : ¬ j.val < es.length := by simpa [hlen] using hlt
        simp only [hlt, ite_false, spec_ok]
        refine ⟨?_, fun k hk => by simp at hk⟩
        simp only [true_iff]
        intro e he
        obtain ⟨t, ht⟩ := hnil e he
        have htl : t < es.length := (List.getElem?_eq_some_iff.mp ht).1
        exact hn1 rfl t e (by omega) ht
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false, spec_ok]
      refine ⟨?_, fun k' hk' => hs1 k' (by simpa using hk')⟩
      simp only [reduceCtorEq, false_iff]
      intro hall
      obtain ⟨e, he, hep⟩ := hs1 k rfl
      exact hall e (List.mem_of_getElem? he) hep
  · exact ⟨hi, hnone, hsome⟩

theorem index_of_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep nodes cells m es) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes cells p π) :
    eval.outcome.Memo.index_of m p ⦃ r => IndexOfPost es π r ⦄ := by
  unfold eval.outcome.Memo.index_of
  exact index_of_loop_spec hn hw hm hp none 0#usize (by simp) (by simp) (by simp)

end Lemma.Machine
