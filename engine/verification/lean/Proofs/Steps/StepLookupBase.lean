module
public import Proofs.Steps.ListsStepGen
public import Proofs.Steps.ListsStepMap
public import Proofs.Steps.KeyedLookup
public import Proofs.CommonRust
public import Proofs.Machine.Prefix
public import Proofs.Steps.ListsStepGather

/-! Small facts of the rules of the lists that `lookup` and `unique`/`index` use (copies of the
facts of `ListsStepGather.lean` and `ListsStepAppend.lean`, which do not need the helpers). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

def ExtWf' (nodes : List ir.program.Node) (h h' : eval.heap.Heap) : Prop :=
  HeapExtends h h' ∧ WfHeap nodes h'

theorem Grew.toExt' {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k : Nat}
    (g : Grew nodes h h' k) : ExtWf' nodes h h' := ⟨g.1, g.2.1⟩

/-- The conclusion of `StepAt` for the result `R` of the rule. -/
def StepBody' (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (π : Place)
    (R : Result (eval.outcome.Stepped × eval.heap.Heap)) (heap : eval.heap.Heap) : Prop :=
  (∀ s heap', R = .ok (s, heap') →
    HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧
    match s with
    | .Done rs o =>
      (∃ rs' o', DoneRep nodes heap' rs o rs' o') ∧
        ∀ rs' o', DoneRep nodes heap' rs o rs' o' →
          Step c (Memo.ofEntries es) π rs' o' ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
            suppliedCost c π + shapeCost π
    | .Need q _ => (∃ πq, PlaceRep nodes heap' q πq) ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π) ∧
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    Step c M' π rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', R = .ok (.Done rs o, heap') ∧ DoneRep nodes heap' rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q k heap' πq, R = .ok (.Need q k, heap') ∧ PlaceRep nodes heap' q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

theorem stepBody_of_char' {nodes : List ir.program.Node} (c : Ctx) (es : List Entry) (π : Place)
    (R : Result (eval.outcome.Stepped × eval.heap.Heap)) (heap : eval.heap.Heap)
    (hsound : ∀ s heap', R = .ok (s, heap') →
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧
      match s with
      | .Done rs o => ∃ rs0 o0, DoneRep nodes heap' rs o rs0 o0 ∧
          Step c (Memo.ofEntries es) π rs0 o0 ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs0.dedup.length o0.listLen
      | .Need q _ => (∃ πq, PlaceRep nodes heap' q πq) ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧
          ∀ πq, PlaceRep nodes heap' q πq → ∀ (M' : Memo) rs' o',
            (∀ x v, Memo.ofEntries es x = some v → M' x = some v) → Step c M' π rs' o' →
            ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
              ∀ r ∈ pre, Memo.ofEntries es r ≠ none)
    (hdone : (∃ rs o, Step c (Memo.ofEntries es) π rs o) →
      ∃ rs o heap', R = .ok (.Done rs o, heap'))
    (hnofail : (∃ (M' : Memo) (rs' : List Place) (o' : Outcome), (∀ x v, Memo.ofEntries es x = some v → M' x = some v) ∧
        Step c M' π rs' o') → ∃ s heap', R = .ok (s, heap')) :
    StepBody' nodes c es π R heap := by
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
    | Need q k => exact ⟨hm.1, by have := hm.2.1; omega⟩
  · intro M' rs' o' hext hstep _
    have hagree := Lemma.Link.Lists.Memo.agree_of_ext hext
    constructor
    · intro hall
      have hM : Step c (Memo.ofEntries es) π rs' o' := by
        apply Step.congr hstep
        intro r hr
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
        rw [hv, hext r v hv]
      obtain ⟨rs, o, heap', hR⟩ := hdone ⟨_, _, hM⟩
      obtain ⟨hx, hw, hcs, rs0, o0, hd, hs, -⟩ := hsound _ _ hR
      have hdet := Step.det (Lemma.Ir.Memo.Agree.refl' _) hs hM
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
      | Need q k =>
        obtain ⟨⟨πq, hπq⟩, -, hm2⟩ := hm
        obtain ⟨pre, post, h1, h2, h3⟩ := hm2 πq hπq M' rs' o' hext hstep
        exact ⟨q, k, heap', πq, hR, hπq, pre, post, h1, h2, h3⟩



theorem stepAt_of_bodyE {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c memo es →
      PlaceRep ctx.program.exprs.nodes.val heap place π → fam π.expr →
      (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
      StepSide c (Memo.ofEntries es) π →
      StepBody' ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place 0#usize) heap) :
    StepAt fam := fun ctx heap c memo es place π hE hpl hfam _ hHas hEx =>
  h ctx heap c memo es place π hE hpl hfam hHas hEx

end Lemma.Link.Lists
