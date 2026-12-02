module
public import Proofs.Steps.ListsDispatch
public import Proofs.Explains
public import Proofs.Defined
public import Proofs.Determinism

/-! Package S3: what `StepAt` follows from: the rule of a place gives, for the memo of the entries,
a rule that the Lean has (`Step`) with the places and the outcome that it reads, or the first place
that it reads that the memo has not. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


open Classical in
/-- The conclusion of `StepAt` for the result `R` of the rule. -/
def StepBody (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (π : Place)
    (R : Result (eval.outcome.Stepped × eval.heap.Heap)) (heap : eval.heap.Heap) : Prop :=
  (∀ s heap', R = .ok (s, heap') →
    HeapExtends heap heap' ∧ WfHeap nodes heap'.cells.val ∧ CellsSmall heap' ∧
    match s with
    | .Done rs o =>
      (∃ rs' o', DoneRep nodes heap'.cells.val rs o rs' o') ∧
        ∀ rs' o', DoneRep nodes heap'.cells.val rs o rs' o' →
          Step c (Memo.ofEntries es) π rs' o' ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
            2 * pairsMade (Memo.ofEntries es) rs' π o' + suppliedCost c π + shapeCost π
    | .Need q => (∃ πq, PlaceRep nodes heap'.cells.val q πq) ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π) ∧
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    Step c M' π rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', R = .ok (.Done rs o, heap') ∧ DoneRep nodes heap'.cells.val rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q heap' πq, R = .ok (.Need q, heap') ∧ PlaceRep nodes heap'.cells.val q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

theorem Memo.agree_self (M : Memo) : M.Agree M := by
  intro π o o' h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem Memo.agree_of_ext {M M' : Memo} (h : ∀ x v, M x = some v → M' x = some v) : M.Agree M' := by
  intro π o o' h1 h2
  have := h π o h1
  rw [this] at h2
  exact Option.some.inj h2

open Classical in
theorem stepBody_of_char {nodes : List ir.program.Node} (c : Ctx) (es : List Entry) (π : Place)
    (R : Result (eval.outcome.Stepped × eval.heap.Heap)) (heap : eval.heap.Heap)
    (hsound : ∀ s heap', R = .ok (s, heap') →
      HeapExtends heap heap' ∧ WfHeap nodes heap'.cells.val ∧ CellsSmall heap' ∧
      match s with
      | .Done rs o => ∃ rs0 o0, DoneRep nodes heap'.cells.val rs o rs0 o0 ∧
          Step c (Memo.ofEntries es) π rs0 o0 ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs0.dedup.length o0.listLen +
            2 * pairsMade (Memo.ofEntries es) rs0 π o0
      | .Need q => (∃ πq, PlaceRep nodes heap'.cells.val q πq) ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧
          ∀ πq, PlaceRep nodes heap'.cells.val q πq → ∀ (M' : Memo) rs' o',
            (∀ x v, Memo.ofEntries es x = some v → M' x = some v) → Step c M' π rs' o' →
            ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
              ∀ r ∈ pre, Memo.ofEntries es r ≠ none)
    (hdone : (∃ rs o, Step c (Memo.ofEntries es) π rs o) →
      ∃ rs o heap', R = .ok (.Done rs o, heap'))
    (hnofail : (∃ (M' : Memo) (rs' : List Place) (o' : Outcome), (∀ x v, Memo.ofEntries es x = some v → M' x = some v) ∧
        Step c M' π rs' o') → ∃ s heap', R = .ok (s, heap')) :
    StepBody nodes c es π R heap := by
  constructor
  · intro s heap' hR
    obtain ⟨hx, hw, hcs, hm⟩ := hsound s heap' hR
    refine ⟨hx, hw, hcs, ?_⟩
    cases s with
    | Done rs o =>
      obtain ⟨rs0, o0, hd, hs, hg⟩ := hm
      refine ⟨⟨_, _, hd⟩, ?_⟩
      intro rs' o' hd'
      have e1 := placesFun hd'.1 hd.1
      have e2 := outcomeFun hd'.2 hd.2
      subst e1; subst e2
      exact ⟨hs, by omega⟩
    | Need q => exact ⟨hm.1, by have := hm.2.1; omega⟩
  · intro M' rs' o' hext hstep _
    have hagree := Memo.agree_of_ext hext
    constructor
    · intro hall
      have hM : Step c (Memo.ofEntries es) π rs' o' := by
        apply Step.congr hstep
        intro r hr
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
        rw [hv, hext r v hv]
      obtain ⟨rs, o, heap', hR⟩ := hdone ⟨_, _, hM⟩
      obtain ⟨hx, hw, hcs, rs0, o0, hd, hs, -⟩ := hsound _ _ hR
      have hdet := Step.det (Memo.agree_self _) hs hM
      obtain ⟨e1, e2⟩ := hdet
      subst e1; subst e2
      exact ⟨rs, o, heap', hR, hd⟩
    · intro hnot
      obtain ⟨s, heap', hR⟩ := hnofail ⟨M', rs', o', hext, hstep⟩
      obtain ⟨hx, hw, hcs, hm⟩ := hsound s heap' hR
      cases s with
      | Done rs o =>
        obtain ⟨rs0, o0, hd, hs, -⟩ := hm
        obtain ⟨e1, e2⟩ := Step.det hagree hs hstep
        subst e1
        exfalso
        apply hnot
        intro r hr
        obtain ⟨x, hx'⟩ := Step.defd hs r hr
        rw [hx']; simp
      | Need q =>
        obtain ⟨⟨πq, hπq⟩, -, hm2⟩ := hm
        obtain ⟨pre, post, h1, h2, h3⟩ := hm2 πq hπq M' rs' o' hext hstep
        exact ⟨q, heap', πq, hR, hπq, pre, post, h1, h2, h3⟩


end Lemma.Link.Lists
