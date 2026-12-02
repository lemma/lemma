module
public import Proofs.Steps.ListsStepGen
public import Proofs.Steps.ListsStepMap
public import Proofs.Steps.KeyedLookup
public import Proofs.Steps.PairsMade

/-! Small facts of the rules of the lists that `lookup` and `unique`/`index` use (copies of the
facts of `ListsStepGather.lean` and `ListsStepAppend.lean`, which do not need the helpers). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

def ExtWf' (nodes : List ir.program.Node) (h h' : eval.heap.Heap) : Prop :=
  HeapExtends h h' ∧ WfHeap nodes h'.cells.val

theorem Grew.toExt' {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k : Nat}
    (g : Grew nodes h h' k) : ExtWf' nodes h h' := ⟨g.1, g.2.1⟩

theorem mapM_value_all' {os : List Outcome} {xs : List Value} (h : os.mapM Outcome.value? = some xs) :
    os.all Outcome.IsVal = true := by
  induction os generalizing xs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      cases h' : os.mapM Outcome.value? with
      | none => simp [h'] at h
      | some ys => simp [List.all_cons, Outcome.IsVal, ih h']
    | violation ss hs => simp [List.mapM_cons, Outcome.value?] at h

theorem strict_values' {os : List Outcome} {xs : List Value} (h : os.mapM Outcome.value? = some xs)
    (f : List Value → Option Outcome) : strict os f = f xs := by
  unfold strict
  simp only [mapM_value_all' h, ↓reduceIte, h]
  rfl

theorem strict_needed' {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true)
    (f : List Value → Option Outcome) : strict os f = Outcome.needed os := by
  unfold strict
  simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem pureEnv_self' {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    PureEnv ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2⟩

/-- The conclusion of `StepAt` for the result `R` of the rule. -/
def StepBody' (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (π : Place)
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

theorem Memo.agree_self' (M : Memo) : M.Agree M := by
  intro π o o' h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem Memo.agree_of_ext' {M M' : Memo} (h : ∀ x v, M x = some v → M' x = some v) : M.Agree M' := by
  intro π o o' h1 h2
  have := h π o h1
  rw [this] at h2
  exact Option.some.inj h2

theorem stepBody_of_char' {nodes : List ir.program.Node} (c : Ctx) (es : List Entry) (π : Place)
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
    | Need q => exact ⟨hm.1, by have := hm.2.1; omega⟩
  · intro M' rs' o' hext hstep _
    have hagree := Memo.agree_of_ext' hext
    constructor
    · intro hall
      have hM : Step c (Memo.ofEntries es) π rs' o' := by
        apply Step.congr hstep
        intro r hr
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
        rw [hv, hext r v hv]
      obtain ⟨rs, o, heap', hR⟩ := hdone ⟨_, _, hM⟩
      obtain ⟨hx, hw, hcs, rs0, o0, hd, hs, -⟩ := hsound _ _ hR
      have hdet := Step.det (Memo.agree_self' _) hs hM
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



theorem stepAt_of_body' {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      StepBody' ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place) heap) :
    StepAt fam := fun ctx heap c L memo es place π hE hpl hfam _ _ _ => h ctx heap c L memo es place π hE hpl hfam

theorem stepAt_of_bodyE {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
      (∃ E : List Entry, IsAnswer c E ∧
        (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
        HasEntry E π) →
      StepBody' ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place) heap) :
    StepAt fam := fun ctx heap c L memo es place π hE hpl hfam _ hHas hEx =>
  h ctx heap c L memo es place π hE hpl hfam hHas hEx

theorem gets_det_ext' {M M' : Memo} (hA : M.Agree M') {ps : List Place} {os os' : List Outcome}
    (h : Gets M ps os) (h' : Gets M' ps os') : os = os' := Gets.det hA h h'

theorem gets_defd' {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ r ∈ ps, M r ≠ none := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hm hr ih =>
    rename_i π ps o os
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · rw [hm]; simp
    · exact ih r hr'

theorem gets_of_ext' {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {ps : List Place}
    {os : List Outcome} (h : Gets M' ps os) (hall : ∀ r ∈ ps, M r ≠ none) : Gets M ps os := by
  induction h with
  | nil => exact .nil
  | cons hm hr ih =>
    rename_i π ps o os
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall π (by simp))
    have h1 := hext π v hv
    rw [hm] at h1
    have := Option.some.inj h1
    subst this
    exact .cons hv (ih (fun r hr' => hall r (by simp [hr'])))

end Lemma.Link.Lists
