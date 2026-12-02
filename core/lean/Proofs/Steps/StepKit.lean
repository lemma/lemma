module
public import Proofs.Steps.PureJunctionMain
public import Proofs.Steps.PairsMade

/-! Package S1: what every rule of a place has to show (`StepAt`), as one proposition `S1Body`, and
the lemma for the rules that read nothing and give one value. A rule that adds cells to the heap
needs room in it (`S1Room`), which `StepEnv` does not say (the report of package S1). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

open Classical in
/-- What `StepAt` says of one place, after its premises. -/
def S1Body (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place) : Prop :=
  (∀ s heap', eval.steps.step ctx heap memo place = .ok (s, heap') →
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
    CellsSmall heap' ∧
    match s with
    | .Done rs o =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
          Step c (Memo.ofEntries es) π rs' o' ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
            2 * pairsMade (Memo.ofEntries es) rs' π o' + suppliedCost c π + shapeCost π
    | .Need q =>
      (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq) ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π) ∧
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    Step c M' π rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', eval.steps.step ctx heap memo place = .ok (.Done rs o, heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q heap' πq, eval.steps.step ctx heap memo place = .ok (.Need q, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- `StepAt` is `S1Body` for every place of the family. -/
theorem s1_stepAt_iff (fam : Expr → Prop) :
    StepAt fam ↔ ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      (∀ q, π.expr = .number q → Fits q) →
      (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
      (∃ E : List Entry, IsAnswer c E ∧
        (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
        HasEntry E π) →
      S1Body ctx heap c memo es place π := Iff.rfl

/-- `StepAt`, for a heap with room. -/
def S1StepAt (fam : Expr → Prop) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es → S1Room heap →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      (∀ q, π.expr = .number q → Fits q) →
      (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
      S1Body ctx heap c memo es place π

theorem s1_env_small {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c L memo es) :
    CellsSmall heap := h.2.2.2.2.2.2.2.2

theorem s1_ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

/-- A rule that reads nothing and gives the value `x`, which `step` makes in a well formed heap that
extends the heap. -/
theorem s1_stepAt_const {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    {v : Usize} {heap1 : eval.heap.Heap} {x : Value}
    (hexec : eval.steps.step ctx heap memo place =
      ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1))
    (hext : HeapExtends heap heap1) (hwf : WfHeap ctx.program.exprs.nodes.val heap1.cells.val)
    (hgrow : heap1.cells.val.length ≤ heap.cells.val.length + 16) (hsmall : CellsSmall heap1)
    (hrep : ValueRep ctx.program.exprs.nodes.val heap1.cells.val v.val x)
    (hstep : ∀ M, Step c M π [] (.val x))
    (honly : ∀ (M : Memo) rs' o', Step c M π rs' o' → rs' = [] ∧ o' = .val x) :
    S1Body ctx heap c memo es place π := by
  have hdone : DoneRep ctx.program.exprs.nodes.val heap1.cells.val
      (alloc.vec.Vec.new eval.outcome.Place) (.Val v) [] (.val x) :=
    ⟨by simp [alloc.vec.Vec.new], .val hrep⟩
  refine ⟨?_, ?_⟩
  · intro s heap' h
    rw [hexec] at h
    have h' := s1_ok_inj h
    injection h' with h1 h2
    subst h1 h2
    refine ⟨hext, hwf, hsmall, ⟨_, _, hdone⟩, ?_⟩
    intro rs' o' hd
    obtain ⟨hr, ho⟩ := hd
    have hr0 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1.cells.val)
        ([] : List eval.outcome.Place) rs' := by simpa [alloc.vec.Vec.new] using hr
    have hr' : rs' = [] := List.forall₂_nil_left_iff.mp hr0
    cases ho with
    | @val v' x' hv' =>
      have := Lists.valueFun hrep _ hv'
      subst this hr'
      have hp : pairsMade (Memo.ofEntries es) [] π (.val x) = 0 := pairsMade_val _ _ _ _
      exact ⟨hstep _, by omega⟩
  · intro M' rs' o' _ hs _
    obtain ⟨h1, h2⟩ := honly M' rs' o' hs
    subst h1 h2
    refine ⟨fun _ => ⟨_, _, heap1, hexec, hdone⟩, fun hn => absurd (by simp) hn⟩

end Lemma.Link
