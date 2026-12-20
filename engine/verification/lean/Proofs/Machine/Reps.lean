module
public import Proofs.Machine.Stacks
public import Proofs.Machine.Abs
public import Proofs.Steps.ListsMono
public import Proofs.Steps.ListsSrcFun
public import Proofs.Steps.ListsHeapFun
public import Specification.Link.Steps
public import Proofs.CommonRust
public import Proofs.Plan.TypingMachineFun

/-! `same_place` and `Memo::index_of` against the places of the Lean, on a
heap that is well formed (an id stands for one place and a place has one id). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The frame ids of a heap that is well formed are one to one. -/
theorem frame_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i j : Nat} {Φ : Frame} (hi : FrameRep nodes heap i Φ)
    (hj : FrameRep nodes heap j Φ) : i = j := by
  obtain ⟨-, -, -, -, -, -, hf, -⟩ := hw
  exact hf i j Φ hi hj

/-- A place of the Lean has at most one Rust place on a heap and a table that are well formed. -/
theorem placeRep_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {a b : eval.outcome.Place} {x : Place}
    (ha : PlaceRep nodes heap a x) (hb : PlaceRep nodes heap b x) :
    a.frame = b.frame ∧ a.expr = b.expr := by
  obtain ⟨-, hi, -⟩ := hn
  constructor
  · exact UScalar.eq_of_val_eq (frame_inj hw ha.1 hb.1)
  · exact UScalar.eq_of_val_eq (hi _ _ _ ha.2 hb.2)

/-- `same_place` is equality of the places of the Lean. -/
theorem same_place_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {a b : eval.outcome.Place} {x y : Place}
    (ha : PlaceRep nodes heap a x) (hb : PlaceRep nodes heap b y) :
    eval.outcome.same_place a b ⦃ r => r = true ↔ x = y ⦄ := by
  unfold eval.outcome.same_place
  split_ifs with hf
  · simp only [spec_ok]
    by_cases he : a.expr = b.expr
    · simp only [he, decide_true, true_iff]
      have h1 : FrameRep nodes heap b.frame.val y.frame := hb.1
      have h2 : FrameRep nodes heap b.frame.val x.frame := hf ▸ ha.1
      have h3 : ExprRep nodes b.expr.val x.expr := he ▸ ha.2
      cases x; cases y
      simp only [Place.mk.injEq]
      exact ⟨frameFun h2 _ h1, Lemma.Link.TMFun.exprFun h3 _ hb.2⟩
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
theorem entriesRep_get {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} {es : List Entry} (h : MemoEntriesRep nodes heap m es) :
    m.entries.val.length = es.length ∧ ∀ (i : Nat) (e : Entry), es[i]? = some e →
      ∃ x, m.entries.val[i]? = some x ∧ EntryRep nodes heap x e :=
  ⟨List.Forall₂.length_eq h.1, fun _ _ he => Lemma.Link.forall₂_getElem?' h.1 he⟩

theorem memoRep_get {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} {es : List Entry} (h : MemoRep c nodes heap m es) :
    m.entries.val.length = es.length ∧ ∀ (i : Nat) (e : Entry), es[i]? = some e →
      ∃ x, m.entries.val[i]? = some x ∧ EntryRep nodes heap x e :=
  entriesRep_get ⟨h.1, h.2.2⟩

/-- What `index_of` finds: none when no entry has the place, and otherwise the index of an entry
that has it. -/
def IndexOfPost (es : List Entry) (π : Place) (r : Option Usize) : Prop :=
  (r = none ↔ ∀ e ∈ es, e.place ≠ π) ∧ ∀ k, r = some k → ∃ e, es[k.val]? = some e ∧ e.place = π

/-- `index_of` against the places of the Lean: by the index of the memo (`MemoSpec.index_of_spec`),
on a heap that is well formed. -/
theorem index_of_entries_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep nodes heap m es) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) :
    eval.outcome.Memo.index_of m p ⦃ r => IndexOfPost es π r ⦄ := by
  refine spec_mono (MemoSpec.index_of_spec m p hm.2) ?_
  intro r hr
  cases r with
  | none =>
    refine ⟨?_, fun k hk => by simp at hk⟩
    simp only [true_iff]
    intro x hx hxπ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨e, he, hex⟩ := Lemma.Link.forall₂_getElem?' hm.1 hi
    exact hr i e he ((placeRep_eq_iff hw hn hex.1 hp).mpr hxπ)
  | some i =>
    obtain ⟨e, he, hep⟩ := hr
    obtain ⟨x, hx, hex⟩ := Lemma.Ir.forall₂_getElem? hm.1 he
    have hxπ : x.place = π := (placeRep_eq_iff hw hn hex.1 hp).mp hep
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨x, List.mem_of_getElem? hx, hxπ⟩
    · cases hk
      exact ⟨x, hx, hxπ⟩


/-- `Memo::index_of` in the memo of an answer. -/
theorem index_of_spec {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes heap m es) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) :
    eval.outcome.Memo.index_of m p ⦃ r => IndexOfPost es π r ⦄ :=
  index_of_entries_spec hn hw ⟨hm.1, hm.2.2⟩ hp

end Lemma.Machine
