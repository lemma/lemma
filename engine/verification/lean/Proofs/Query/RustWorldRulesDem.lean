module
public import Proofs.Query.RustWorldElemOp
public import Proofs.Query.RustWorldRulesKey
public import Proofs.Query.RustWorldRulesBodyRule
public import Proofs.Query.RustWorldRulesPick
public import Proofs.ReadsSupExists
public import Proofs.Query.RustWorldElemsAll

/-! Part C9b of goal 5, run 13: **the places on which the rules of `compute` stop are demanded**
(`DemE`). `compute` (world.rs) stops with the place a rule recalls when that place is not finished.
At a reached place under `ReachedThrough`:

- `element_rules`: the list place of an unknown element (`DemE`, its right side) or a pending
  element of that list (`MayRead'.element`);
- `pick_rules`: the list picked from (a read of the step, `readIf_demands`; for `lookup` its table)
  or a pending element of a `Top` one (`MayRead'.pick`);
- `body_rules`: the list of a list operator (`op_list_demands`) or the body at the unknown element of
  a `Top` one (`MayRead'.body`);
- `key_rules`: the list of `unique`/`index` (a read of the step) or a pending element of a `Top`
  one (`MayRead'.keyElem`).

The records the rules read are those of the world (`recOf`), exact where finished (`recOf_cases`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
  Lemma.Ir.Record Lemma.Link.QueryTable

variable {w : World} {A : Annotations}

/-! ## The records of the world -/

/-- **The map of the world at a place is empty or exact.** -/
theorem recOf_cases {nodes : List ir.program.Node} {wid : Bool} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T)
    (ρ : Place) : recOf nodes W heap ps ρ = noRec ∨ ARec.Rep w ρ (recOf nodes W heap ps ρ) := by
  unfold recOf
  split
  · next hx => exact Or.inr (finRec_exact h (Classical.choose_spec hx))
  · exact Or.inl rfl

/-- A pending element of a record of the world: the record is exact and the element is one of
the place. -/
theorem pending_of_recOf {nodes : List ir.program.Node} {wid : Bool} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T)
    {ρ σ : Place} (hσ : σ ∈ pendingPlaces (recOf nodes W heap ps ρ).elems) :
    ARec.Rep w ρ (recOf nodes W heap ps ρ) ∧ ∃ e Ψ, σ = ⟨Ψ, e⟩ ∧ ElemFrom w ρ (.pending e Ψ) := by
  rcases recOf_cases h ρ with h0 | hA
  · rw [h0] at hσ; simp [noRec, pendingPlaces] at hσ
  · refine ⟨hA, ?_⟩
    obtain ⟨t, ht, hp⟩ := List.mem_filterMap.mp hσ
    cases t with
    | ready v => simp [pendingPlace] at hp
    | pending e Ψ =>
      simp only [pendingPlace, Option.some.injEq] at hp
      exact ⟨e, Ψ, hp.symm, (hA.elems _).mpr (Or.inl ht)⟩

/-- A record of the world whose rep is `Top`: the place may have a `present` source. -/
theorem present_of_recOf {nodes : List ir.program.Node} {wid : Bool} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T)
    {ρ : Place} (ht : (recOf nodes W heap ps ρ).rep.isTop = true) : MayBePresent w ρ := by
  rcases recOf_cases h ρ with h0 | hA
  · rw [h0] at ht; simp [noRec, ARep.empty, ARep.isTop] at ht
  · exact hA.top.mp ((isTop_iff _).mp ht)

/-! ## The list a rule reads first -/

/-- **A reached place demands the list its step reads first** (`listOf?`): at once when it is the
list of a list operator that may change (`MayRead'.listOf`), else as the first read of a step. -/
theorem listOf_demands {Φ : Frame} {x l : Expr}
    (hπ : Reached w A ⟨Φ, x⟩) (hx : listOf? x = some l) : Demands w ⟨Φ, x⟩ ⟨Φ, l⟩ := by
  by_cases hch : w.Changes ⟨Φ, l⟩ ∧ ∃ b, x.bodyOp? = some (l, b)
  · obtain ⟨hc, b, hb⟩ := hch
    exact .read (.listOf hb hc)
  · refine readIf_demands hπ (listOp_notElement hx) ?_
      (AStepErrRead.readIf (ps := [])
        (QuerySearch.errRead_head (step_none (M := fun _ => some (finalWitness w.ctx ⟨Φ, l⟩)) hx
          rfl (finalWitness_noValue w.ctx ⟨Φ, l⟩)) rfl))
    intro l' b hb hc'
    have hl := QueryLists.bodyOp_listOf hb
    rw [hx] at hl
    cases hl
    exact hch ⟨hc', b, hb⟩

/-- **A reached `lookup` demands its table**: the first read of its step. -/
theorem lookup_table_demands {Φ : Frame} {t : Expr} {ks : List Expr}
    (hπ : Reached w A ⟨Φ, .lookup t ks⟩) : Demands w ⟨Φ, .lookup t ks⟩ ⟨Φ, t⟩ := by
  set M : Memo := fun _ => some (finalWitness w.ctx ⟨Φ, t⟩)
  obtain ⟨os, hos⟩ := gets_exists (M := M) (ps := (⟨Φ, t⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩)
    fun _ _ => ⟨_, rfl⟩
  have hnv : ¬ os.all Outcome.IsVal = true := by
    cases hos with
    | cons h0 _ =>
      simp only [M, Option.some.injEq] at h0
      subst h0
      simp [finalWitness, Ctx.raise, Outcome.IsVal]
  obtain ⟨o, ho⟩ := combined_isSome hnv
  have hs : strict os (lookupOut w.ctx Φ) = some o := by
    unfold strict
    simp only [hnv, Bool.false_eq_true, ↓reduceIte]
    exact ho
  refine readIf_demands hπ (fun ⟨k, hk, _⟩ => by cases hk) (fun _ _ h => by
    simp [Expr.bodyOp?] at h)
    (AStepErrRead.readIf (ps := []) (QuerySearch.errRead_head (Step.lookup hos hs) rfl))

/-- **A reached place demands the list it picks from** (`first`, `last`, `find`; the table of
`lookup`). -/
theorem picks_demands {Φ : Frame} {x l : Expr}
    (hπ : Reached w A ⟨Φ, x⟩) (hx : x.picksFrom? = some l) : Demands w ⟨Φ, x⟩ ⟨Φ, l⟩ := by
  cases x <;> simp only [Expr.picksFrom?, reduceCtorEq, Option.some.injEq] at hx <;> subst hx
  · exact listOf_demands hπ rfl
  · exact listOf_demands hπ rfl
  · exact listOf_demands hπ rfl
  · exact lookup_table_demands hπ

/-! ## The errors of the rules -/

variable {nodes : List ir.program.Node} {wid : Bool} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {T : List Key}

/-- **The error of `element_rules`** (`element_rules_R`): the list place of the unknown element, or
a pending element of it, which the element reads (`MayRead'.element`). -/
theorem elementErr_demE (h : WorldRep nodes heap W w wid ps T) {π σ : Place}
    (hσ : elemList? π = some σ ∨ σ ∈ elemReads (recOf nodes W heap ps) π) : DemE w π σ := by
  rcases hσ with hσ | hσ
  · exact Or.inr hσ
  · left
    unfold elemReads at hσ
    split at hσ
    · next lp he =>
      obtain ⟨-, e, Ψ', rfl, ht⟩ := pending_of_recOf h hσ
      obtain ⟨k, l, Ψ, op, hx, hk, rfl⟩ := elemList?_spec he
      obtain ⟨Φ, x⟩ := π
      simp only at hx hk
      subst hx
      exact .read (.element hk ht)
    · simp at hσ

/-- **The error of `pick_rules`** (`pick_rules_R`): the list picked from, or a pending element of a
`Top` one (`MayRead'.pick`). -/
theorem pickErr_demands (h : WorldRep nodes heap W w wid ps T)
    {π σ : Place} (hπ : Reached w A π)
    (hσ : (∃ l, π.expr.picksFrom? = some l ∧ σ = ⟨π.frame, l⟩) ∨
      σ ∈ pickReads (recOf nodes W heap ps) π) : Demands w π σ := by
  obtain ⟨Φ, x⟩ := π
  rcases hσ with ⟨l, hx, rfl⟩ | hσ
  · exact picks_demands hπ hx
  · unfold pickReads at hσ
    split at hσ
    · next l hx =>
      split at hσ
      · next ht =>
        obtain ⟨o₁, h₁, hp⟩ := present_of_recOf h ht
        obtain ⟨-, e, Ψ', rfl, hte⟩ := pending_of_recOf h hσ
        exact .read (.pick hx h₁ hp hte)
      · simp at hσ
    · simp at hσ

/-- **The error of `body_rules`** (`body_rules_R`, `BodyErr`): the list of the list operator, or the
body at the unknown element of a `Top` one (`MayRead'.body`). -/
theorem bodyErr_demands (h : WorldRep nodes heap W w wid ps T)
    {π σ : Place} (hπ : Reached w A π) (hσ : BodyErr (recOf nodes W heap ps) π σ) :
    Demands w π σ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨l, b, hb, rfl | ⟨ht, rfl⟩⟩ := hσ
  · exact op_list_demands hπ hb
  · obtain ⟨o₁, h₁, hp⟩ := present_of_recOf h ht
    exact .read (.body hb h₁ hp)

/-- **The error of `key_rules`** (`key_rules_R`, `KeyPost`): the list of `unique`/`index`, or a
pending element of a `Top` one (`MayRead'.keyElem`). -/
theorem keyErr_demands (h : WorldRep nodes heap W w wid ps T)
    {π σ : Place} (hπ : Reached w A π)
    (hσ : ∃ l, keyList? π.expr = some l ∧ (σ = ⟨π.frame, l⟩ ∨
      ((recOf nodes W heap ps ⟨π.frame, l⟩).rep.isTop = true ∧
        σ ∈ pendingPlaces (recOf nodes W heap ps ⟨π.frame, l⟩).elems))) :
    Demands w π σ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨l, hk, hσ⟩ := hσ
  have hx : x = .unique l ∨ x = .index l := by
    cases x <;> simp only [keyList?, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> simp
  rcases hσ with rfl | ⟨ht, hσ⟩
  · rcases hx with rfl | rfl <;> exact listOf_demands hπ rfl
  · obtain ⟨o₁, h₁, hp⟩ := present_of_recOf h ht
    obtain ⟨-, e, Ψ', rfl, hte⟩ := pending_of_recOf h hσ
    exact .read (.keyElem hx h₁ hp hte)

/-! ## The error of `elements` -/

/-- **A reached projection demands its operand**: the first read of its step. -/
theorem project_operand_demands {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} (hπ : Reached w A ⟨Φ, .project e l ds ty⟩) :
    Demands w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩ :=
  readIf_demands hπ (fun ⟨k, hk, _⟩ => by cases hk) (fun _ _ h => by simp [Expr.bodyOp?] at h)
    (AStepErrRead.readIf (ps := []) (QuerySearch.errRead_head
      (Step.projectNone (M := fun _ => some (finalWitness w.ctx ⟨Φ, e⟩)) rfl
        (finalWitness_noValue w.ctx ⟨Φ, e⟩)) rfl))

/-- **A reached `first`/`last` demands the pending end element of a list it may read**: the step
reads the list, then forces the end element (`end_step_forced`). -/
theorem endPend_demands (h : WorldRep nodes heap W w wid ps T)
    {Φ : Frame} {l : Expr} {first : Bool} {ρ : Place}
    (hπ : Reached w A ⟨Φ, QueryLists.endX first l⟩)
    (hρ : ρ ∈ endPends first (listsOf (recOf nodes W heap ps ⟨Φ, l⟩).rep)) :
    Demands w ⟨Φ, QueryLists.endX first l⟩ ρ := by
  obtain ⟨v, hv, hpv⟩ := List.mem_filterMap.mp hρ
  rcases recOf_cases h ⟨Φ, l⟩ with h0 | hA
  · rw [h0] at hv; simp [noRec, ARep.empty, listsOf, AParts.empty] at hv
  have hnt : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => by
    rw [listsOf_eq_repLists, QueryLists.repLists_top hA hm] at hv
    cases hv
  rw [listsOf_eq_repLists] at hv
  have hmv : MayOut w ⟨Φ, l⟩ (.val v) := ((QueryLists.mem_repLists hA hnt v).mp hv).2
  unfold endPend at hpv
  obtain ⟨t, ht, hpt⟩ := Option.bind_eq_some_iff.mp hpv
  cases t with
  | ready x => simp [pendingPlace] at hpt
  | pending e Ψ =>
    simp only [pendingPlace, Option.some.injEq] at hpt
    subst hpt
    let M : Memo := fun r => some (if r = ⟨Φ, l⟩ then .val v else finalWitness w.ctx r)
    have hMl : M ⟨Φ, l⟩ = some (.val v) := by simp [M]
    have hET : QueryLists.endT first v = some (.pending e Ψ) := by
      cases first <;> exact ht
    have hs := QueryLists.end_step_forced (c := w.ctx) hMl hET (Forces.pending (M := M) rfl)
    refine readIf_demands hπ QueryLists.end_notElement (fun l' b hb => by
      cases first <;> simp [QueryLists.endX, Expr.bodyOp?] at hb) ?_
    intro _
    refine ⟨M, _, _, 1, hs, rfl, fun i hi r o' hr' hM => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
    subst hr'
    rw [hMl, Option.some.injEq] at hM
    exact hM ▸ hmv

/-- **The error of `elements` but at `find`** (`elements_R`, `elemsFin`): with the reads `rd`
demanded, a place of `passSrc`, `memberFin`, `pickFin` or `endFin` is demanded. -/
theorem elementsErr_demands (h : WorldRep nodes heap W w wid ps T)
    {π σ : Place} (hπ : Reached w A π) {rd : List Place} (hrd : ∀ ρ ∈ rd, Demands w π ρ)
    (hσ : σ ∈ passSrc π rd ++ memberFin w (recOf nodes W heap ps) π rd ++
      pickFin (recOf nodes W heap ps) π ++ endFin (recOf nodes W heap ps) π) :
    Demands w π σ := by
  obtain ⟨Φ, x⟩ := π
  simp only [List.mem_append] at hσ
  rcases hσ with ((hσ | hσ) | hσ) | hσ
  · exact hrd σ (List.mem_filter.mp hσ).1
  · unfold memberFin at hσ
    split at hσ
    · next e l ds ty hx =>
      simp only at hx
      subst hx
      rcases List.mem_cons.mp hσ with rfl | hσ
      · exact project_operand_demands hπ
      · unfold memberSrc at hσ
        exact hrd σ (of_decide_eq_true (List.mem_filter.mp hσ).2)
    · simp at hσ
  · unfold pickFin at hσ
    split at hσ
    · next l hx =>
      rcases List.mem_cons.mp hσ with rfl | hσ
      · exact picks_demands hπ hx
      · exact pickErr_demands h hπ (Or.inr hσ)
    · simp at hσ
  · unfold endFin at hσ
    split at hσ
    · next l first hk =>
      have hx : x = QueryLists.endX first l := by
        cases x <;> simp only [endKind, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hk <;>
          obtain ⟨rfl, rfl⟩ := hk <;> rfl
      subst hx
      rcases List.mem_cons.mp hσ with rfl | hσ
      · exact listOf_demands hπ (QueryLists.endX_listOf first l)
      · exact endPend_demands h hπ hσ
    · simp at hσ

end Lemma.Link.QueryWorld
