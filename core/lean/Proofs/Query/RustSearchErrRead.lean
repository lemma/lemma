module

public import Proofs.Query.OutcomeDemand

/-! Part EP of goal 5, run 3: **the error reads of the search** (`search` of `astep.rs`), and of the
member part of a projection.

A leaf of the search that misses a place `q` is a node whose step reads `q` first among the places
its memo lacks (`stepRes`); the places before `q` hold witnesses of places given (`leaf_miss_wit`).
A witness need not be an outcome of its place (a final violation stands for every final violation),
so the step is moved to a memo of outcomes of the world:

- at a searched rule by `step_cov` (`errRead_of_wit`): over the memo that holds an outcome of the
  class of each witness at the places before `q` and the memo of the leaf elsewhere, which keeps the
  values and the `present` violations, a supplied value is read by the same places
  (`readsSup_hold`, with no premise on the memo; `readsSup_covH`, which asks `Valid` of the source
  memo, is not needed);
- at `first`, `last` and `map`, which are not searched, the places before `q` hold values
  (`end_prefix_val`, `map_prefix_val`), and a witness that is a value is an outcome of its place
  (`errRead_of_val`).

Then every place that the search reports (the error and the places it adds to `more`) is read by a
step of the rule after places given whose outcomes are outcomes of the world (`AStepErrRead`):
`searchPost_errPost` gives `AStepErrPost` (part OE) from `SearchPost`, for the searched rules
(`searchEnv_errPost`), for `first` and `last` and for `map` (`searchEnd_errPost`,
`searchMap_errPost`; `searchMap_errPost'` also when the list of `map` may change: the search
then misses only the list, which `map` demands, `MayRead'.listOf`). At a projection, the member
part (`abstract_member`) reports the operand (read first) or member places, each read by
`Step.project` after the operand (`projectErr_errPost`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.OutcomeReach Lemma.Link.QueryAStep Lemma.Link.QueryLists
open Classical

/-! ## A step read at the position `k` -/

theorem mem_take_getElem? {rs : List Place} {k : Nat} {ρ : Place} (h : ρ ∈ rs.take k) :
    ∃ j < k, rs[j]? = some ρ := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_take] at hj
  refine ⟨j, by omega, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [List.getElem_take] at he
  rw [he]

theorem getElem?_mem_take {rs : List Place} {k j : Nat} {ρ : Place} (hj : j < k)
    (h : rs[j]? = some ρ) : ρ ∈ rs.take k := by
  have hl : j < rs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.mem_iff_getElem]
  refine ⟨j, by simp; omega, ?_⟩
  simp only [List.getElem_take]
  exact Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans h)

/-- A step that reads `σ` first is an error read. -/
theorem errRead_head {w : World} {ps : List Place} {π σ : Place} {M : Memo} {rs : List Place}
    {o : Outcome} (hs : Step w.ctx M π rs o) (h0 : rs[0]? = some σ) : AStepErrRead w ps π σ :=
  ⟨M, rs, o, 0, hs, h0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-! ## A miss leaf -/

/-- **A miss leaf is a step over witnesses**: it reads the place missing at the position `k`, after
places of `ps` that hold witnesses of their records. -/
theorem leaf_miss_wit {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode} {π q : Place}
    {gs : List LFrame} (hTot : SearchTotal c π (SK c R ps m π) []) (hr : Reach (SK c R ps m π) gs)
    (hk : SK c R ps m π gs = .leaf (.miss q)) :
    ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step c M π rs o ∧ rs[k]? = some q ∧
      ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧ ∀ x, M r = some x → x ∈ witnesses c r (R r).rep m := by
  obtain ⟨hS, -⟩ := kindOf_miss hk
  obtain ⟨M, rs, o, hext, hs, hfm⟩ := stepRes_need hS (hTot gs hr)
  rw [nodeEntries_nil] at hext hfm
  have hfr := reachFrom_frames hr
  have key : ∀ (pre : List Place), firstMissing (Memo.ofEntries (gs.filterMap chosenE)) pre = some q →
      ∃ k : Nat, pre[k]? = some q ∧ ∀ j < k, ∀ r, pre[j]? = some r →
        Memo.ofEntries (gs.filterMap chosenE) r ≠ none := by
    intro pre
    induction pre with
    | nil => intro h; simp [firstMissing] at h
    | cons r pre ih =>
      intro h
      simp only [firstMissing] at h
      by_cases hr0 : Memo.ofEntries (gs.filterMap chosenE) r = none
      · simp only [hr0, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · simp only [hr0, ↓reduceIte] at h
        obtain ⟨k, hk, hpre⟩ := ih h
        refine ⟨k + 1, by simpa using hk, fun j hj r' hr' => ?_⟩
        rcases j with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
          subst hr'
          exact hr0
        · exact hpre j (by omega) r' (by simpa using hr')
  obtain ⟨k, hkq, hpre⟩ := key rs hfm
  refine ⟨M, rs, o, k, hs, hkq, fun j hj r hr' => ?_⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hpre j hj r hr')
  obtain ⟨f, hf, rfl, hfx⟩ := ofEntries_chosen hx
  obtain ⟨hfp, hw, -⟩ := hfr f hf
  refine ⟨hfp, fun y hy => ?_⟩
  rw [hext _ _ hx] at hy
  cases hy
  rw [← hw]
  exact List.mem_of_getElem? hfx

/-- **The step of a searched rule over witnesses, moved to outcomes of the world**: at the places
before `q` an outcome of the class of each witness (`real_memo`), the memo of the step elsewhere; the
step reads the same places (`step_cov`, with `readsSup_hold` for a supplied value). -/
theorem errRead_of_wit {w : World} {A : Annotations} {LL : Limits} (H : TS.Hyp w A LL)
    {R : Place → ARec} {ps : List Place} {π q : Place} (hk : Searched π.expr)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) {M' : Memo} {rs : List Place} {o : Outcome} {k : Nat}
    (hs : Step w.ctx M' π rs o) (hq : rs[k]? = some q)
    (hpre : ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧
      ∀ x, M' r = some x → x ∈ witnesses w.ctx r (R r).rep (modeOf π.expr)) :
    AStepErrRead w ps π q := by
  have hW : WitMemo w.ctx R (modeOf π.expr) (rs.take k) M' := fun ρ hρ x hx => by
    obtain ⟨j, hj, hr⟩ := mem_take_getElem? hρ
    exact (hpre j hj ρ hr).2 x hx
  have hA' : ∀ ρ ∈ rs.take k, ARec.Rep w ρ (R ρ) := fun ρ hρ => by
    obtain ⟨j, hj, hr⟩ := mem_take_getElem? hρ
    exact hA ρ (hpre j hj ρ hr).1
  obtain ⟨M0, hV0, hC0, hK0⟩ := real_memo w.ctx R _ hW hA'
  let M : Memo := fun ρ => if ρ ∈ rs.take k then M0 ρ else M' ρ
  have hC : MCov (modeOf π.expr) M' M rs := by
    intro ρ hρ x hx
    by_cases hp : ρ ∈ rs.take k
    · simp only [M, hp, ↓reduceIte]
      exact hC0 ρ hp x hx
    · simp only [M, hp, ↓reduceIte]
      exact ⟨x, hx, WCov.same, fun _ _ _ => rfl⟩
  have hK : MHold M' M rs := by
    intro ρ hρ x hx hv
    by_cases hp : ρ ∈ rs.take k
    · simp only [M, hp, ↓reduceIte]
      exact hK0 ρ hp x hx hv
    · simp only [M, hp, ↓reduceIte]
      exact hx
  obtain ⟨o', hs', -⟩ := step_cov hs hk (fun {Φ l fb Tm rv o} hπ _ hR => by
    subst hπ
    exact readsSup_hold H hC hK rfl hR (fun ρ hρ => hρ)) hC
  refine ⟨M, rs, o', k, hs', hq, fun j hj r hr => ⟨(hpre j hj r hr).1, fun o'' hM => ?_⟩⟩
  have hp := getElem?_mem_take hj hr
  simp only [M, hp, ↓reduceIte] at hM
  exact hV0 r hp o'' hM

/-- **A step over witnesses that are values before `q`** is an error read: a witness that is a
value is an outcome of its place (`real_of_witness`). -/
theorem errRead_of_val {w : World} {R : Place → ARec} {ps : List Place} {m : Mode} {π q : Place}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) {M : Memo} {rs : List Place} {o : Outcome} {k : Nat}
    (hs : Step w.ctx M π rs o) (hq : rs[k]? = some q)
    (hpre : ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧
      ∀ x, M r = some x → x ∈ witnesses w.ctx r (R r).rep m)
    (hval : ∀ j < k, ∀ r, rs[j]? = some r → ∃ v, M r = some (.val v)) :
    AStepErrRead w ps π q := by
  refine ⟨M, rs, o, k, hs, hq, fun j hj r hr => ⟨(hpre j hj r hr).1, fun x hx => ?_⟩⟩
  obtain ⟨v, hv⟩ := hval j hj r hr
  rw [hv] at hx
  cases hx
  obtain ⟨y, hy, -, he⟩ := real_of_witness (hA r (hpre j hj r hr).1) w.ctx m
    ((hpre j hj r hr).2 _ hv)
  rw [he (Or.inl ⟨v, rfl⟩)] at hy
  exact hy

/-- At `first` and `last`, a place read after another is read after the list holding a list. -/
theorem end_prefix_val {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l : Expr} {first : Bool}
    {rs : List Place} {o : Outcome} (hs : Step c M ⟨Φ, endX first l⟩ rs o) {k : Nat} {q : Place}
    (hq : rs[k]? = some q) : ∀ j < k, ∀ r, rs[j]? = some r → ∃ v, M r = some (.val v) := by
  intro j hj r hr
  have hkl : k < rs.length := (List.getElem?_eq_some_iff.mp hq).1
  rcases end_step_inv hs with ⟨-, -, rfl⟩ | ⟨v, -, -, -, rfl⟩ | ⟨v, t, rt, hl, -, hF, rfl⟩
  · simp at hkl; omega
  · simp at hkl; omega
  · have hrt : rt.length ≤ 1 := by cases hF <;> simp
    simp only [List.length_cons] at hkl
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    exact ⟨v, hl⟩

/-- At `map`, no place is read after another. -/
theorem map_prefix_val {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l b : Expr}
    {rs : List Place} {o : Outcome} (hs : Step c M ⟨Φ, .map l b⟩ rs o) {k : Nat} {q : Place}
    (hq : rs[k]? = some q) : ∀ j < k, ∀ r, rs[j]? = some r → ∃ v, M r = some (.val v) := by
  intro j hj
  have hkl : k < rs.length := (List.getElem?_eq_some_iff.mp hq).1
  have h1 : rs.length = 1 := by cases hs <;> rfl
  omega

/-! ## From `SearchPost` -/

/-- **What the search reports, as `AStepErrPost`**: when every place a miss leaf misses is an error
read, the error and the places added to `more` are. -/
theorem searchPost_errPost {L : LoopEnv} {w : World} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hread : ∀ q, Missed L.K (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) q →
      AStepErrRead w L.ps π q)
    (he : ¬ π.IsElement) (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hpost : SearchPost L more r) :
    ∀ q, r.1 = .Err q → AStepErrPost L.nodes w π r.2.1 more r.2.2.2 q := by
  obtain ⟨res, heap, depths, more'⟩ := r
  intro q hq
  cases hq
  obtain ⟨-, -, -, -, -, σ, ms, tl, hqσ, -, hiff, hm, htl, -⟩ := hpost
  refine ⟨σ, ms, hqσ, ?_, fun σ' hσ' => Or.inr ⟨he, hc, (hread σ' ((hiff σ').mp hσ')).readIf⟩⟩
  simp only [hm, List.drop_left]
  exact htl

/-- Every place a miss leaf of the search of a searched rule misses is an error read. -/
theorem missed_errRead_searched {w : World} {A : Annotations} {LL : Limits} (H : TS.Hyp w A LL)
    {R : Place → ARec} {ps : List Place} {π : Place} (hk : Searched π.expr)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hTot : SearchTotal w.ctx π (SK w.ctx R ps (modeOf π.expr) π) []) {q : Place}
    (h : Missed (SK w.ctx R ps (modeOf π.expr) π)
      (fun gs => Reach (SK w.ctx R ps (modeOf π.expr) π) gs ∧
        (SK w.ctx R ps (modeOf π.expr) π gs).IsLeaf) q) :
    AStepErrRead w ps π q := by
  obtain ⟨gs, ⟨hr, -⟩, hkq⟩ := h
  obtain ⟨M, rs, o, k, hs, hq, hpre⟩ := leaf_miss_wit hTot hr hkq
  exact errRead_of_wit H hk hA hs hq hpre

/-- **The search of a searched rule** (`search_rule`, the search part of `project_rule`): what it
reports is `AStepErrPost`. -/
theorem searchEnv_errPost {w : World} {A : Annotations} {LL : Limits} (H : TS.Hyp w A LL)
    (hRF : TS.RowsFixed w) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {R : Place → ARec}
    {ps : List Place} {π : Place} {Cr Cost : Nat} {Ob : List RoomLedger.SObj}
    {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hk : Searched π.expr) (hel : ¬ π.IsElement) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hpost : SearchPost (searchEnv ctx heap w R ps π Cr Cost Ob) more r) :
    ∀ q, r.1 = .Err q →
      AStepErrPost ctx.program.exprs.nodes.val w π r.2.1 more r.2.2.2 q :=
  searchPost_errPost (L := searchEnv ctx heap w R ps π Cr Cost Ob)
    (fun q h => missed_errRead_searched H hk hA (searchTotal_searched H hRF hA hg hgπ hel hk) h)
    hel (fun l b h => by rw [searched_bodyOp hk] at h; cases h) hpost

/-- **The search at `first` and `last`** (`end`, the loop environment of `end_spec`): what it
reports is `AStepErrPost`. -/
theorem searchEnd_errPost {L : LoopEnv} {w : World} {A : Annotations} {LL : Limits}
    {Φ : Ir.Frame} {l : Expr} {first : Bool} {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (HW : TS.Hyp w A LL) (hRF : TS.RowsFixed w) (hm : L.m = .pass) (hfx : L.fixedL = [])
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, endX first l⟩)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hgs : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, endX first l⟩) (hpost : SearchPost L more r) :
    ∀ q, r.1 = .Err q → AStepErrPost L.nodes w ⟨Φ, endX first l⟩ r.2.1 more r.2.2.2 q := by
  have hfam : TS.SearchFam (endX first l) := by
    cases first
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))
  have hsize : ∀ mm u, endX first l = .sizeOf mm u →
      Φ = Φ.instance.sizeFrame ∧ ∃ (D : Definition) (e : Expr),
        w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.size mm u = some e := by
    intro mm u he
    cases first <;> cases he
  have hel : ¬ (⟨Φ, endX first l⟩ : Place).IsElement := end_notElement
  have hTot : SearchTotal w.ctx ⟨Φ, endX first l⟩ (SK w.ctx L.R L.ps .pass ⟨Φ, endX first l⟩) [] :=
    searchTotal_witnesses HW hRF hA hgs hgπ hel hfam (fun h => nomatch h) hsize
  have hK : L.K = SK w.ctx L.R L.ps .pass ⟨Φ, endX first l⟩ := by
    rw [loopK_eq hS hfx, hc, hm]
  refine searchPost_errPost (fun q h => ?_) hel
    (fun l' b h => by simp only [endX_bodyOp] at h; cases h) hpost
  rw [hK] at h
  obtain ⟨gs, ⟨hr, -⟩, hkq⟩ := h
  obtain ⟨M, rs, o, k, hs, hq, hpre⟩ := leaf_miss_wit hTot hr hkq
  exact errRead_of_val hA hs hq hpre (end_prefix_val hs hq)

/-- **The search at `map`** (`body_operator`, the loop environment of `MapPrem`): what it reports is
`AStepErrPost`. -/
theorem searchMap_errPost {L : LoopEnv} {w : World} {A : Annotations} {LL : Limits}
    {Φ : Ir.Frame} {l b : Expr} {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (HW : TS.Hyp w A LL) (hRF : TS.RowsFixed w) (hm : L.m = .pass) (hfx : L.fixedL = [])
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, .map l b⟩)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hgs : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, .map l b⟩) (hch : ¬ w.Changes ⟨Φ, l⟩) (hpost : SearchPost L more r) :
    ∀ q, r.1 = .Err q → AStepErrPost L.nodes w ⟨Φ, .map l b⟩ r.2.1 more r.2.2.2 q := by
  have hfam : TS.SearchFam (.map l b) := Or.inl (Or.inr ⟨l, b, rfl⟩)
  have hel : ¬ (⟨Φ, .map l b⟩ : Place).IsElement := listOp_notElement rfl
  have hTot : SearchTotal w.ctx ⟨Φ, .map l b⟩ (SK w.ctx L.R L.ps .pass ⟨Φ, .map l b⟩) [] :=
    searchTotal_witnesses HW hRF hA hgs hgπ hel hfam (fun h => nomatch h)
      (fun mm u he => by cases he)
  have hK : L.K = SK w.ctx L.R L.ps .pass ⟨Φ, .map l b⟩ := by
    rw [loopK_eq hS hfx, hc, hm]
  refine searchPost_errPost (fun q h => ?_) hel
    (fun l' b' h => by
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hch) hpost
  rw [hK] at h
  obtain ⟨gs, ⟨hr, -⟩, hkq⟩ := h
  obtain ⟨M, rs, o, k, hs, hq, hpre⟩ := leaf_miss_wit hTot hr hkq
  exact errRead_of_val hA hs hq hpre (map_prefix_val hs hq)

/-- **What the search reports, as `AStepErrPost`**, from a post of each place a miss leaf misses
(`searchPost_errPost` with a post per place: a demand or a step read). -/
theorem searchPost_errPost_of {L : LoopEnv} {w : World} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hread : ∀ q, Missed L.K (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) q →
      Demand.Demands w π q ∨ (¬ π.IsElement ∧
        (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) ∧ AStepReadIf w π q))
    (hpost : SearchPost L more r) :
    ∀ q, r.1 = .Err q → AStepErrPost L.nodes w π r.2.1 more r.2.2.2 q := by
  obtain ⟨res, heap, depths, more'⟩ := r
  intro q hq
  cases hq
  obtain ⟨-, -, -, -, -, σ, ms, tl, hqσ, -, hiff, hm, htl, -⟩ := hpost
  refine ⟨σ, ms, hqσ, ?_, fun σ' hσ' => hread σ' ((hiff σ').mp hσ')⟩
  simp only [hm, List.drop_left]
  exact htl

/-- At `map`, the one place a step reads is the list. -/
theorem map_read_list {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l b : Expr}
    {rs : List Place} {o : Outcome} (hs : Step c M ⟨Φ, .map l b⟩ rs o) {k : Nat} {q : Place}
    (hq : rs[k]? = some q) : q = ⟨Φ, l⟩ := by
  have hrs : rs = [⟨Φ, l⟩] := by cases hs <;> rfl
  subst hrs
  rcases k with _ | k
  · simpa using hq.symm
  · simp at hq

/-- **The search at `map`, whether or not the list may change** (`body_operator`, the loop
environment of `MapPrem`): what it reports is `AStepErrPost`. When the list may change, every place
the search misses is the list (a step of `map` reads only the list), which `map` demands
(`MayRead'.listOf`); else `searchMap_errPost`. -/
theorem searchMap_errPost' {L : LoopEnv} {w : World} {A : Annotations} {LL : Limits}
    {Φ : Ir.Frame} {l b : Expr} {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (HW : TS.Hyp w A LL) (hRF : TS.RowsFixed w) (hm : L.m = .pass) (hfx : L.fixedL = [])
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, .map l b⟩)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hgs : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, .map l b⟩) (hpost : SearchPost L more r) :
    ∀ q, r.1 = .Err q → AStepErrPost L.nodes w ⟨Φ, .map l b⟩ r.2.1 more r.2.2.2 q := by
  by_cases hch : w.Changes ⟨Φ, l⟩
  · have hfam : TS.SearchFam (.map l b) := Or.inl (Or.inr ⟨l, b, rfl⟩)
    have hel : ¬ (⟨Φ, .map l b⟩ : Place).IsElement := listOp_notElement rfl
    have hTot : SearchTotal w.ctx ⟨Φ, .map l b⟩ (SK w.ctx L.R L.ps .pass ⟨Φ, .map l b⟩) [] :=
      searchTotal_witnesses HW hRF hA hgs hgπ hel hfam (fun h => nomatch h)
        (fun mm u he => by cases he)
    have hK : L.K = SK w.ctx L.R L.ps .pass ⟨Φ, .map l b⟩ := by
      rw [loopK_eq hS hfx, hc, hm]
    refine searchPost_errPost_of (fun q h => Or.inl ?_) hpost
    rw [hK] at h
    obtain ⟨gs, ⟨hr, -⟩, hkq⟩ := h
    obtain ⟨M, rs, o, k, hs, hq, -⟩ := leaf_miss_wit hTot hr hkq
    rw [map_read_list hs hq]
    exact .read (.listOf (b := b) rfl hch)
  · exact searchMap_errPost HW hRF hm hfx hc hS hA hgs hgπ hch hpost

/-! ## The member part of a projection -/

/-- **The error of `project_rule`, as `AStepErrPost`**: the error of the search; or the operand,
read first; or the first member place without a set given and the others added to `more`, each
read by `Step.project` after the operand, which holds an instance its set given holds. -/
theorem projectErr_errPost {w : World} {A : Annotations} {LL : Limits} (H : TS.Hyp w A LL)
    (hRF : TS.RowsFixed w) {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    {R : Place → ARec} {ps : List Place} {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat}
    {ty : Ty} {Cr Cost : Nat} {more more' : alloc.vec.Vec eval.outcome.Place}
    {depths' : eval.query.table.DepthTable} {q : eval.outcome.Place}
    (hel : ¬ Place.IsElement ⟨Φ, .project e lab ds ty⟩) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A ⟨Φ, .project e lab ds ty⟩)
    (h : SearchPost (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost) more
            (.Err q, heap', depths', more') ∨
          ((⟨Φ, e⟩ : Place) ∉ ps ∧ PlaceRep ctx.program.exprs.nodes.val heap' q ⟨Φ, e⟩ ∧
            more' = more) ∨
          ((⟨Φ, e⟩ : Place) ∈ ps ∧ ∃ miss : List eval.outcome.Place,
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') miss
              ((memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ ps) ∧
            miss.head? = some q ∧ more'.val = more.val ++ miss.drop 1)) :
    AStepErrPost ctx.program.exprs.nodes.val w ⟨Φ, .project e lab ds ty⟩ heap' more more' q := by
  have hc : ∀ l b, (Expr.project e lab ds ty).bodyOp? = some (l, b) →
      ¬ w.Changes ⟨Φ, l⟩ := fun l b h => by cases h
  rcases h with hs | ⟨hn, hq, rfl⟩ | ⟨hin, miss, hmiss, hhd, hm⟩
  · exact searchEnv_errPost (π := ⟨Φ, .project e lab ds ty⟩) (r := (.Err q, heap', depths', more'))
      H hRF trivial hel hA hg hgπ hs q rfl
  · refine ⟨⟨Φ, e⟩, [], hq, by simp, fun σ' hσ' => ?_⟩
    simp only [List.mem_singleton] at hσ'
    subst hσ'
    refine Or.inr ⟨hel, hc, AStepErrRead.readIf (ps := ps) ?_⟩
    exact errRead_head (M := fun _ => some (finalWitness w.ctx ⟨Φ, e⟩))
      (Step.projectNone rfl (finalWitness_noValue w.ctx ⟨Φ, e⟩)) rfl
  · obtain ⟨q0, tl, rfl⟩ : ∃ q0 tl, miss = q0 :: tl := by
      cases miss with
      | nil => cases hhd
      | cons q0 tl => exact ⟨q0, tl, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    obtain ⟨σs, hσs, hrep⟩ : ∃ σs, σs = (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter
        (fun π => π ∉ ps) ∧ List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap')
          (q0 :: tl) σs := ⟨_, rfl, hmiss⟩
    obtain ⟨σ, σs', rfl⟩ : ∃ σ σs', σs = σ :: σs' := by
      cases hrep with
      | cons _ _ => exact ⟨_, _, rfl⟩
    cases hrep with
    | cons hq htl =>
      refine ⟨σ, σs', hq, by simp only [hm, List.drop_left]; exact htl, fun σ' hσ' => ?_⟩
      have hmem : σ' ∈ memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep := by
        have : σ' ∈ σ :: σs' := hσ'
        rw [hσs] at this
        exact (List.mem_filter.mp this).1
      obtain ⟨j, D, m, hj, hD, hmm, rfl⟩ := (mem_memberPlaces (hA _ hin) lab σ').mp hmem
      refine Or.inr ⟨hel, hc, AStepErrRead.readIf (ps := ps) ?_⟩
      let g : Place → Outcome := fun ρ => if ρ = ⟨Φ, e⟩ then .val (.inst j)
        else finalWitness w.ctx ρ
      have hMe : (fun ρ => some (g ρ)) ⟨Φ, e⟩ = some (.val (.inst j)) := by simp [g]
      refine ⟨fun ρ => some (g ρ), _, _, 1, Step.project (l := lab) (ds := ds) (ty := ty) (m := m)
        hMe hD hmm rfl, rfl, fun i hi r hr => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      refine ⟨hin, fun o' ho' => ?_⟩
      rw [hMe] at ho'
      cases ho'
      exact hj

end Lemma.Link.QuerySearch
