module
public import Proofs.Steps.StepKeyedLoop
public import Proofs.ListKeys

/-! Package K2: the rule of `unique` and `index` (`step_keyed`) against the scan of its operand
(`ruleScan`), and `Step` of `Specification/Ir/Steps.lean` against the scan. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

open Classical in
/-- The conclusion of `StepAt` for the result `R` of the rule. -/
def KkBody (nodes : List ir.program.Node) (c : Ctx) (es : List Entry) (π : Place)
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

theorem kk_stepAt_of_body {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      (∃ E : List Entry, IsAnswer c E ∧
        (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
        HasEntry E π) →
      KkBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place) heap) :
    StepAt fam := fun ctx heap c L memo es place π hE hpl hfam _ _ hP =>
  h ctx heap c L memo es place π hE hpl hfam hP

/-- The expression of `unique` or of `index`. -/
def keyedExpr (index : Bool) (l : Expr) : Expr := if index then .index l else .unique l

open Classical in
/-- What the rule gives, as a function of the memo. -/
noncomputable def ruleScan (c : Ctx) (M : Memo) (Φ : Frame) (le : Expr) (index : Bool) : RScan :=
  match M ⟨Φ, le⟩ with
  | none => .need ⟨Φ, le⟩
  | some (.violation ss hs) => .done [⟨Φ, le⟩] [.violation ss hs] (.violation ss hs)
  | some (.val x) =>
    match x.asList? with
    | none => .stuck
    | some ts => finish c Φ index [⟨Φ, le⟩] [] (listScan c M ts)

theorem keyed_step_none {c : Ctx} {M : Memo} (index : Bool) {Φ : Frame} {l : Expr} {o : Outcome}
    (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
    Step c M ⟨Φ, keyedExpr index l⟩ [⟨Φ, l⟩] o := by
  cases index
  · exact Step.uniqueNone hl hn
  · exact Step.indexNone hl hn

theorem keyed_step_keys {c : Ctx} {M : Memo} (index : Bool) {Φ : Frame} {l : Expr} {v : Value}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Keys c M ts rs os)
    (ho : strict os (keyedOut c Φ index) = some o) :
    Step c M ⟨Φ, keyedExpr index l⟩ (⟨Φ, l⟩ :: rs) o := by
  cases index
  · exact Step.unique hl hv h ho
  · exact Step.index hl hv h ho

theorem keyed_step_inv {c : Ctx} {M : Memo} (index : Bool) {Φ : Frame} {l : Expr}
    {rs : List Place} {o : Outcome} (h : Step c M ⟨Φ, keyedExpr index l⟩ rs o) :
    (M ⟨Φ, l⟩ = some o ∧ o.NoValue ∧ rs = [⟨Φ, l⟩]) ∨
    (∃ v ts rs0 os, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ Keys c M ts rs0 os ∧
      strict os (keyedOut c Φ index) = some o ∧ rs = ⟨Φ, l⟩ :: rs0) := by
  cases index
  · simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at h
    cases h with
    | unique hl hv hk ho => exact Or.inr ⟨_, _, _, _, hl, hv, hk, ho, rfl⟩
    | uniqueNone hl hn => exact Or.inl ⟨hl, hn, rfl⟩
  · simp only [keyedExpr, ↓reduceIte] at h
    cases h with
    | index hl hv hk ho => exact Or.inr ⟨_, _, _, _, hl, hv, hk, ho, rfl⟩
    | indexNone hl hn => exact Or.inl ⟨hl, hn, rfl⟩

theorem keyed_first_read {c : Ctx} {M : Memo} (index : Bool) {Φ : Frame} {l : Expr}
    {rs : List Place} {o : Outcome} (h : Step c M ⟨Φ, keyedExpr index l⟩ rs o) :
    ∃ post, rs = ⟨Φ, l⟩ :: post := by
  rcases keyed_step_inv index h with ⟨_, _, h1⟩ | ⟨_, _, rs0, _, _, _, _, _, h1⟩
  · exact ⟨[], h1⟩
  · exact ⟨rs0, h1⟩

/-- What the scan gives when it ends is a `Step`. -/
theorem ruleScan_done {c : Ctx} {M : Memo} (index : Bool) {Φ : Frame} {le : Expr}
    {rs : List Place} {os : List Outcome} {o : Outcome}
    (h : ruleScan c M Φ le index = .done rs os o) :
    Step c M ⟨Φ, keyedExpr index le⟩ rs o := by
  unfold ruleScan at h
  cases hm : M ⟨Φ, le⟩ with
  | none => rw [hm] at h; cases h
  | some om =>
    rw [hm] at h
    cases om with
    | violation ss hs =>
      simp only [RScan.done.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact keyed_step_none index hm (fun v => by simp)
    | val x =>
      simp only at h
      cases hts : x.asList? with
      | none => rw [hts] at h; cases h
      | some ts =>
        rw [hts] at h
        simp only at h
        cases hl : listScan c M ts with
        | need q => rw [hl] at h; cases h
        | stuck => rw [hl] at h; cases h
        | done rs0 os0 =>
          rw [hl] at h
          simp only [finish] at h
          cases hs : strict ([] ++ os0) (keyedOut c Φ index) with
          | none => rw [hs] at h; cases h
          | some o' =>
            rw [hs] at h
            simp only [RScan.done.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            exact keyed_step_keys index hm hts ((listScan_done_iff c M ts rs0 os0).mp hl)
              (by simpa using hs)

theorem ruleScan_need {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    (index : Bool) {Φ : Frame} {le : Expr} {q : Place}
    (h : ruleScan c M Φ le index = .need q) {rs' : List Place} {o' : Outcome}
    (hs : Step c M' ⟨Φ, keyedExpr index le⟩ rs' o') :
    ∃ pre post, rs' = pre ++ q :: post ∧ M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  obtain ⟨post, hpost⟩ := keyed_first_read index hs
  unfold ruleScan at h
  cases hm : M ⟨Φ, le⟩ with
  | none =>
    rw [hm] at h
    simp only [RScan.need.injEq] at h
    subst h
    exact ⟨[], post, by simpa using hpost, hm, by simp⟩
  | some om =>
    rw [hm] at h
    cases om with
    | violation ss hs' => cases h
    | val x =>
      simp only at h
      cases hts : x.asList? with
      | none => rw [hts] at h; cases h
      | some ts =>
        rw [hts] at h
        simp only at h
        cases hl : listScan c M ts with
        | need q' =>
          rw [hl] at h
          simp only [finish, RScan.need.injEq] at h
          subst h
          rcases keyed_step_inv index hs with ⟨hl', hn, -⟩ | ⟨v, ts', rs0, os, hl', hv', hk, ho, hrs⟩
          · have := hext _ _ hm
            rw [this] at hl'
            cases hl'
            exact absurd rfl (hn _)
          · have h1 := hext _ _ hm
            rw [h1] at hl'
            cases hl'
            rw [hts] at hv'
            cases hv'
            obtain ⟨pre, post', h1, h2, h3⟩ := listScan_need hext hl hk
            refine ⟨⟨Φ, le⟩ :: pre, post', by simp [hrs, h1], h2, ?_⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · rw [hm]; simp
            · exact h3 r hr
        | stuck => rw [hl] at h; simp [finish] at h
        | done rs0 os0 =>
          rw [hl] at h
          simp only [finish] at h
          cases hs' : strict ([] ++ os0) (keyedOut c Φ index) with
          | none => rw [hs'] at h; cases h
          | some o'' => rw [hs'] at h; cases h

theorem ruleScan_stuck {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    (index : Bool) {Φ : Frame} {le : Expr}
    (h : ruleScan c M Φ le index = .stuck) {rs' : List Place} {o' : Outcome}
    (hs : Step c M' ⟨Φ, keyedExpr index le⟩ rs' o') : False := by
  unfold ruleScan at h
  cases hm : M ⟨Φ, le⟩ with
  | none => rw [hm] at h; cases h
  | some om =>
    rw [hm] at h
    cases om with
    | violation ss hs' => cases h
    | val x =>
      simp only at h
      cases hts : x.asList? with
      | none =>
        rcases keyed_step_inv index hs with ⟨hl', hn, -⟩ | ⟨v, ts', rs0, os, hl', hv', hk, ho, hrs⟩
        · have := hext _ _ hm
          rw [this] at hl'
          cases hl'
          exact hn _ rfl
        · have h1 := hext _ _ hm
          rw [h1] at hl'
          cases hl'
          rw [hts] at hv'
          cases hv'
      | some ts =>
        rw [hts] at h
        simp only at h
        rcases keyed_step_inv index hs with ⟨hl', hn, -⟩ | ⟨v, ts', rs0, os, hl', hv', hk, ho, hrs⟩
        · have := hext _ _ hm
          rw [this] at hl'
          cases hl'
          exact hn _ rfl
        · have h1 := hext _ _ hm
          rw [h1] at hl'
          cases hl'
          rw [hts] at hv'
          cases hv'
          cases hl : listScan c M ts with
          | need q' => rw [hl] at h; simp [finish] at h
          | stuck => exact listScan_stuck hext hl hk
          | done rs1 os1 =>
            rw [hl] at h
            simp only [finish] at h
            cases hs' : strict ([] ++ os1) (keyedOut c Φ index) with
            | none =>
              have hk1 := (listScan_done_iff c M ts rs1 os1).mp hl
              obtain ⟨-, e2⟩ := Keys.det (Memo.agree_of_ext hext) hk1 hk
              subst e2
              have hs'' : strict os1 (keyedOut c Φ index) = none := by simpa using hs'
              rw [hs''] at ho
              simp at ho
            | some o'' => rw [hs'] at h; cases h

end Lemma.Link.Lists
