module

public import Proofs.Query.AStepErrRead
public import Proofs.Query.RustAStepSpec
public import Proofs.QueryOutcomeChainSibAll

/-! Part OE of goal 5, runs 3 and 6: **the demand of what `abstract_step` reports**, from
`OutcomeReach.ReachedThrough` (run 6: at every reached place a read after outcomes of the world is
read by a complete step over outcomes of the world, `StepThrough`, and the place has an outcome;
proven from its parts by `reachedThrough_of`, `Proofs/QueryOutcomeProgress.lean`).

- (b) `strictFold_reads`, `strictFold_mayRead`, `firstMissing_demands`: at a reached folded strict
  maker (`prim`, `range`, `lower`, `upper`, `member`, `violate`, `sizeOf`), every operand is read
  after outcomes of the world (`ReadsAfter`), is read by a valid rule step (`MayRead'`) and has an
  outcome; so the first operand that `strict_fold` finds without a set (`FirstMissing`) is
  demanded. For `search`, the read after places given is `AStepErrRead` (part EP), which gives
  `ReadsAfter` (`AStepErrRead.readsAfter`) and so the demand (`OutcomeReach.readsAfter_demands`).
- `AStepReadIf`: the read an error reports (proposed by OE, for the error and the places added to
  `more`): when every place the rule may read after outcomes of the world has an outcome, the rule
  reads the place after outcomes of the world. EP's `AStepErrRead` gives it
  (`AStepErrRead.readIf`); it holds also for a place reported after one whose set given is empty
  (EP run 1; since EP run 2 the strict rules stop at such a place, `readPrefix`) and for the places
  that `need_all` adds to `more` after the reported one.
- `ErrPost`, `AStepErrPost`: the post of an error, per place: demanded at once (a read that is no
  step of the rule: the list of a list operator whose list may change, its body at the unknown
  element), or `AStepReadIf` at a place that is no unknown element and no list operator whose list
  may change.
- (c) `astepErr_demanded`: with `AStepPost` and `AStepErrPost`, at a reached place, the error of
  `abstract_step` and every place added to `more` are demanded, no two equal: the last conjunct of
  `AbstractStepSpec`. -/

@[expose] public section

open Classical

namespace Lemma.Ir

namespace OutcomeReach

open Demand QueryDepthW.Family AbsStep

variable {w : World} {A : Annotations} {π σ : Place}

/-! ## (b) The strict fold -/

/-- A memo that is some outcome everywhere: `g`. -/
theorem gets_map (g : Place → Outcome) :
    ∀ ps : List Place, Gets (fun r => some (g r)) ps (ps.map g)
  | [] => .nil
  | _ :: ps => .cons rfl (gets_map g ps)

theorem outcome_depth_of_noValue {o : Outcome} (h : o.NoValue) (n : Nat) : o.DepthLE n := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation => trivial

/-- **Every operand of a reached folded strict maker is read after outcomes of the world.** The
operands before it have outcomes (by induction), the rest a violation, so the strict operation
gives a violation (`StrictLike.viol`), within the depth limit. -/
theorem strictFold_reads (hπ : Reached w A π) {ps : List Place}
    {op : List Outcome → Option Outcome} {f : List Value → Option Outcome} (hk : Folded π.expr)
    (hO : OpRule w π ps op) (hS : StrictLike ps op f) : ∀ j (hj : j < ps.length), ReadsAfter w π ps[j] := by
  have hR : ReachedThrough w A := OutcomeReach.reachedThrough
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hin : ps[j] ∈ ps.take j
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hin
      have hi' : i < j := by simp at hi; omega
      have hil : i < ps.length := by omega
      have heq : ps[i] = ps[j] := by rw [← he]; simp
      rw [← heq]
      exact ih i hi' hil
    · have hout : ∀ (i : Nat) (hi : i < j), ∃ o, MayOut w (ps[i]'(by omega)) o :=
        fun i hi => reached_has_outcome hR (reached_reads hπ (ih i hi (by omega)))
      let fill : Outcome := w.ctx.raise π.frame .present
      let g : Place → Outcome := fun r =>
        if h : r ≠ ps[j] ∧ ∃ o, MayOut w r o then Classical.choose h.2 else fill
      have hgσ : g ps[j] = fill := by simp [g]
      have hnall : ¬ (ps.map g).all Outcome.IsVal = true := by
        intro hall
        have := List.all_eq_true.mp hall (g ps[j]) (List.mem_map_of_mem (List.getElem_mem hj))
        rw [hgσ] at this
        simp [fill, Ctx.raise, Outcome.IsVal] at this
      obtain ⟨o, hop, hnv, -⟩ := hS.viol (ps.map g) (by simp) hnall
      have hs : Step w.ctx (fun r => some (g r)) π ps o :=
        (step_opRule hk hO (outcome_depth_of_noValue hnv _)).mpr ⟨rfl, _, gets_map g ps, hop⟩
      refine ⟨folded_notElement hk, folded_bodyOp hk, _, ps, o, j, hs,
        List.getElem?_eq_getElem hj, ?_⟩
      intro i hi r o' hr hM
      have hil : i < ps.length := by omega
      rw [List.getElem?_eq_getElem hil] at hr
      cases hr
      have hne : ps[i] ≠ ps[j] := by
        intro heq
        apply hin
        rw [← heq]
        exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
      have hc : ps[i] ≠ ps[j] ∧ ∃ o, MayOut w ps[i] o := ⟨hne, hout i hi⟩
      simp only [Option.some.injEq] at hM
      subst hM
      show MayOut w ps[i] (g ps[i])
      simp only [g]
      split
      · next h => exact Classical.choose_spec h.2
      · next h => exact absurd hc h

/-- **(b) for `strict_fold`**: every operand of a reached folded strict maker is read by a valid
rule step and has an outcome. -/
theorem strictFold_mayRead (hπ : Reached w A π) {ps : List Place}
    {op : List Outcome → Option Outcome} {f : List Value → Option Outcome} (hk : Folded π.expr)
    (hO : OpRule w π ps op) (hS : StrictLike ps op f) : ∀ σ ∈ ps, MayRead' w π σ ∧ ∃ o, MayOut w σ o := by
  have hR : ReachedThrough w A := OutcomeReach.reachedThrough
  intro σ hσ
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
  have hr := strictFold_reads hπ hk hO hS j hj
  exact ⟨stepThrough_mayRead ((hR π hπ).1 _) hr, reached_has_outcome hR (reached_reads hπ hr)⟩

/-- **(b) for `strict_fold`, as it reports**: the first operand without a set given
(`FirstMissing`) is demanded. -/
theorem firstMissing_demands (hπ : Reached w A π) {ps gs : List Place}
    {op : List Outcome → Option Outcome} {f : List Value → Option Outcome} (hk : Folded π.expr)
    (hO : OpRule w π ps op) (hS : StrictLike ps op f) {k : Nat}
    (hm : Lemma.Link.QuerySearch.FirstMissing gs ps k) :
    ∃ σ, ps[k]? = some σ ∧ σ ∉ gs ∧ Demands w π σ := by
  obtain ⟨⟨σ, hσ, hn⟩, -⟩ := hm
  exact ⟨σ, hσ, hn,
    .read (strictFold_mayRead hπ hk hO hS σ (List.mem_of_getElem? hσ)).1⟩

/-! ## The read an error reports, if the reads after outcomes of the world have outcomes -/

/-- **The read an error of a rule reports** (proposed by OE, for the error and for the places added
to `more`): when every place the rule of `π` may read after outcomes of the world has an outcome,
a step of the rule of `π` reads `σ` at the position `k` after outcomes of the world. EP's
`AStepErrRead` gives it (`AStepErrRead.readIf`). It holds also where `AStepErrRead` does not
(EP run 1; since EP run 2 the strict rules stop at an empty set, `readPrefix`): a rule that reads
every place of a list (`Gets`, `Keys`) and reports the first place without a set even after a place
whose set given is empty; under the condition that place has an outcome, which its exact set holds,
so it is not empty. And for a place that
`need_all` adds to `more` after the reported one: the places before it, given or not, have
outcomes under the condition. -/
def AStepReadIf (w : World) (π σ : Place) : Prop :=
  (∀ ρ, ReadsAfter w π ρ → ∃ o, MayOut w ρ o) →
    ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o ∧
      rs[k]? = some σ ∧ ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o'

theorem _root_.Lemma.Ir.AStepErrRead.readIf {ps : List Place} (h : AStepErrRead w ps π σ) :
    AStepReadIf w π σ := by
  intro _
  obtain ⟨M, rs, o, k, hs, hk, hpre⟩ := h
  exact ⟨M, rs, o, k, hs, hk, fun j hj r o' hr hM => (hpre j hj r hr).2 o' hM⟩

/-- At a reached place that is no unknown element and no list operator whose list may change, a
read an error reports (`AStepReadIf`) is demanded. -/
theorem readIf_demands (hπ : Reached w A π) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (h : AStepReadIf w π σ) : Demands w π σ := by
  have hR : ReachedThrough w A := OutcomeReach.reachedThrough
  obtain ⟨M, rs, o, k, hs, hk, hpre⟩ :=
    h fun ρ hr => reached_has_outcome hR (reached_reads hπ hr)
  exact readsAfter_demands hR hπ ⟨he, hc, M, rs, o, k, hs, hk, hpre⟩

/-! ## (c) The error of `abstract_step` -/

/-- **The post of an error, per place** (proposed by OE): the error `σ` and every place of `σs`
added to `more` is demanded at once (a read that is no step of the rule: the list of a list
operator whose list may change, its body at the unknown element), or is a read the rule reports
(`AStepReadIf`) at a place that is no unknown element and no list operator whose list may
change. -/
def ErrPost (w : World) (π σ : Place) (σs : List Place) : Prop :=
  ∀ σ' ∈ σ :: σs, Demands w π σ' ∨ (¬ π.IsElement ∧
      (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) ∧ AStepReadIf w π σ')

/-- At a reached place, the error and the places added to `more` of an `ErrPost` are demanded. -/
theorem errPost_demands (hπ : Reached w A π) {σs : List Place}
    (h : ErrPost w π σ σs) :
    ∀ σ' ∈ σ :: σs, Demands w π σ' := by
  intro σ' hσ'
  rcases h σ' hσ' with hd | ⟨he, hc, hr⟩
  · exact hd
  · exact readIf_demands hπ he hc hr

end OutcomeReach

end Lemma.Ir

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Ir Lemma.Ir.OutcomeReach Lemma.Ir.Demand

/-- **The post of an error of `abstract_step`, per place** (proposed by OE): the place `q` stands
for `σ`, the places added to `more` for `σs`, and `ErrPost` holds of them. -/
def AStepErrPost (nodes : List ir.program.Node) (w : World) (π : Place)
    (heap' : eval.heap.Heap) (more more' : alloc.vec.Vec eval.outcome.Place)
    (q : eval.outcome.Place) : Prop :=
  ∃ σ σs, PlaceRep nodes heap' q σ ∧
    List.Forall₂ (PlaceRep nodes heap') (more'.val.drop more.val.length) σs ∧ ErrPost w π σ σs

theorem forall₂_placeRep_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ {ps : List eval.outcome.Place} {xs ys : List Place},
      List.Forall₂ (PlaceRep nodes heap) ps xs → List.Forall₂ (PlaceRep nodes heap) ps ys → xs = ys
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h hs, .cons h' hs' => by
    rw [QueryTable.placeRep_eq h h', forall₂_placeRep_eq hs hs']

/-- **(c) The error of `abstract_step` is demanded**: at a reached place, with the post of
`abstract_step` (`AStepPost`, part C7c) and the post of its error per place (`AStepErrPost`), the
place of the error and the places added to `more` are places that `π` demands, no two equal: the
last conjunct of `AbstractStepSpec`. -/
theorem astepErr_demanded {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {gs : List Place} {π : Place} {heap : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hπ : Reached w A π) (hpost : AStepPost nodes w gs π heap more r)
    (hE : ∀ q, r.1 = .Err q → AStepErrPost nodes w π r.2.1 more r.2.2.2 q) :
    ∀ q, r.1 = .Err q → ∃ σ σs, PlaceRep nodes r.2.1 q σ ∧ Demands w π σ ∧
      List.Forall₂ (PlaceRep nodes r.2.1) (r.2.2.2.val.drop more.val.length) σs ∧
      (∀ σ' ∈ σs, Demands w π σ') ∧ (σ :: σs).Nodup := by
  intro q hq
  obtain ⟨σ₁, tl, σs₁, hq₁, -, hmore, htl, -, hnd⟩ := hpost.2.2.2.2.1 q hq
  obtain ⟨σ, σs, hqσ, hdrop, hpost'⟩ := hE q hq
  have hσ : σ₁ = σ := QueryTable.placeRep_eq hq₁ hqσ
  have htl' : r.2.2.2.val.drop more.val.length = tl := by
    rw [hmore]; simp
  rw [htl'] at hdrop
  have hσs : σs₁ = σs := forall₂_placeRep_eq htl hdrop
  subst hσ hσs
  have hds := errPost_demands hπ hpost'
  exact ⟨σ₁, σs₁, hqσ, hds σ₁ List.mem_cons_self, by rw [htl']; exact htl,
    fun σ' hσ' => hds σ' (List.mem_cons_of_mem _ hσ'), hnd⟩

end Lemma.Link.QueryAStep
