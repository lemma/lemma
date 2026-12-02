module
public import Proofs.Steps.ListsCQuant
public import Proofs.Steps.ListsDispatch
public import Proofs.Steps.StepKit

/-! Package S3 (part C): the rule of a place whose rule reads a list operand and then the
conditions of its elements in order (`find`, `any`, `all`). When `Scan` is what the rule reads and
gives as a function of the memo, and the loop of the rule is `Scan` (`ScanPost`), the rule
refines `StepAt`: this file proves that for any such scan (`lc_body_of_scan`), then for `find`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- `StepAt` of a rule `R` whose reads and outcome are given by the scan `sc` of the memo of the
entries: what the rule gives is `sc` (`hcorr`), `sc` is a rule of the memo (`hsound`), and a rule of
an extension of the memo is `sc`, or `sc` needs the first place of it that the memo has not
(`hcomplete`). -/
theorem lc_body_of_scan {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (π : Place)
    (R : Result (eval.outcome.Stepped × eval.heap.Heap)) (sc : Scan)
    (hcorr : (sc = .stuck ∧ ∃ e, R = .fail e) ∨
      R ⦃ r => ScanPost ctx.program.exprs.nodes.val heap [] sc r ⦄)
    (hsound : ∀ rs o, sc = .done rs o → Step c (Memo.ofEntries es) π rs o)
    (hcomplete : ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      Step c M' π rs' o' → sc = .done rs' o' ∨
        ∃ q pre post, sc = .need q ∧ rs' = pre ++ q :: post ∧ Memo.ofEntries es q = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none) :
    (∀ s heap', R = .ok (s, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      CellsSmall heap' ∧
      match s with
      | .Done rs o =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
            Step c (Memo.ofEntries es) π rs' o' ∧
            heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
              2 * pairsMade (Memo.ofEntries es) rs' π o'
      | .Need q =>
        (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq) ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      Step c M' π rs' o' → o'.DimBounded →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', R = .ok (.Done rs o, heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ q heap' πq, R = .ok (.Need q, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq ∧
          ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none) := by
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  constructor
  · intro s heap' hR
    rcases hcorr with ⟨-, e, he⟩ | hpost
    · rw [he] at hR; simp at hR
    · rw [hR] at hpost
      have hpost : ScanPost ctx.program.exprs.nodes.val heap [] sc (s, heap') :=
        (spec_ok _).mp hpost
      cases sc with
      | stuck => exact hpost.elim
      | need q0 =>
        cases s with
        | Done rs o => exact hpost.elim
        | Need q =>
          obtain ⟨hg, hrep⟩ := hpost
          refine ⟨hg.1, hg.2.1, hg.2.2.2 hsm, ⟨_, hrep⟩, ?_⟩
          have := hg.2.2.1
          simp only at this
          omega
      | done rs o =>
        cases s with
        | Need q => exact hpost.elim
        | Done rds od =>
          obtain ⟨hg, hrep⟩ := hpost
          refine ⟨hg.1, hg.2.1, hg.2.2.2 hsm, ⟨_, _, by simpa using hrep⟩, ?_⟩
          intro rs' o' hd
          have hrep' : DoneRep ctx.program.exprs.nodes.val heap'.cells.val rds od rs o := by
            simpa using hrep
          have e1 := placesFun hd.1 hrep'.1
          have e2 := outcomeFun hd.2 hrep'.2
          subst e1; subst e2
          refine ⟨hsound _ _ rfl, ?_⟩
          have := hg.2.2.1
          simp only at this
          omega
  · intro M' rs' o' hext hstep _
    have hsc := hcomplete M' rs' o' hext hstep
    have hstepM : sc = .done rs' o' → Step c (Memo.ofEntries es) π rs' o' := fun h => hsound _ _ h
    rcases hcorr with ⟨hst, -, -⟩ | hpost
    · rcases hsc with h | ⟨q, pre, post, h, -⟩ <;> rw [hst] at h <;> cases h
    · obtain ⟨r, hr, hp⟩ := spec_imp_exists hpost
      obtain ⟨s, heap'⟩ := r
      constructor
      · intro hall
        rcases hsc with h | ⟨q, pre, post, h, h1, h2, h3⟩
        · subst h
          cases s with
          | Need q => exact hp.elim
          | Done rds od =>
            exact ⟨rds, od, heap', hr, by simpa using hp.2⟩
        · exfalso
          have : q ∈ rs' := by rw [h1]; simp
          exact hall q this h2
      · intro hnot
        rcases hsc with h | ⟨q, pre, post, h, h1, h2, h3⟩
        · exfalso
          apply hnot
          intro r hr'
          obtain ⟨x, hx⟩ := Step.defd (hstepM h) r hr'
          rw [hx]; simp
        · subst h
          cases s with
          | Done rds od => exact hp.elim
          | Need q' =>
            exact ⟨q', heap', q, hr, hp.2, pre, post, h1, h2, h3⟩

end Lemma.Link.Lists
