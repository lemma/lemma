module

public import Proofs.Query.RustSearchLeavesF
public import Proofs.QueryAbsStepLists

/-! Part C7b of goal 5 (proof plan 2.5), run 5, the abstract side of `elementwise` of
`astep/lists.rs` (`filter`, `sort`, `sum`, `product` over the one list `v` of a list place pinned
to it).

- `EwX`, `ewVal`: the four operators and their operations on the values of the element places.
- `ew_exact`: the outcomes of the abstract step are those of the strict operation over the element
  places, within the depth limit, and it reads the list and the element places exactly when it has
  one (`filter_exact` .. `product_exact`).
- `ew_step`: over a memo with the list at its place, the concrete step reads the list and the
  element places and applies the operation.
- The fold lemmas of `RustSearchFold.lean` with that form of the outcomes in place of `OpRule`
  (`ew_empty_none`, `ew_top_exact`, `ew_noPresent`, `ew_fin_exact`, `ew_union`).
- `witOutF_ew`: the search in the mode `values` with the fixed entry of the list gives the outcomes
  of the operation on the values of the element places, within the depth limit. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : World}

/-! ## The four operators -/

/-- `filter`, `sort`, `sum` and `product` over the list `l` with the body `e`. -/
def EwX (x l e : Expr) : Prop :=
  x = .filter l e ∨ (∃ dir, x = .sort l e dir) ∨ (∃ ty, x = .sum l e ty) ∨ x = .product l e

/-- The operation of an operator of `EwX` on the values of its element places. -/
noncomputable def ewVal (c : Ctx) (Φ : Frame) (ts : List Thunk) : Expr → List Value → Option Outcome
  | .filter _ _ => fun vs => some (.val (.list (keep ts vs)))
  | .sort _ _ dir => fun vs => some (.val (.list (sortThunks (dir == .desc) ts vs)))
  | .sum _ _ ty => sumOut c Φ ty
  | .product _ _ => productOut c Φ
  | _ => fun _ => none

theorem ewX_notElement {Φ : Frame} {x l e : Expr} (hx : EwX x l e) : ¬ (⟨Φ, x⟩ : Place).IsElement := by
  rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact listOp_notElement rfl

/-- **The outcomes and the reads of the abstract step** at an operator of `EwX` over the one list
`v` of its list place. -/
theorem ew_exact {Φ : Frame} {x l e : Expr} (hx : EwX x l e) {v : Value} {ts : List Thunk}
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) :
    (∀ o, StepOut w ⟨Φ, x⟩ o ↔
      Out w (elementPlaces x Φ ts e) (fun os => strict os (ewVal w.ctx Φ ts x)) o ∧
        o.DepthLE w.depthLimit) ∧
    ∀ r, (∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Out w (elementPlaces x Φ ts e) (fun os => strict os (ewVal w.ctx Φ ts x)) o ∧
        o.DepthLE w.depthLimit) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ elementPlaces x Φ ts e) := by
  rcases hx with rfl | ⟨dir, rfl⟩ | ⟨ty, rfl⟩ | rfl
  · exact filter_exact hpin hv hch
  · exact sort_exact hpin hv hch
  · exact sum_exact hpin hv hch
  · exact product_exact hpin hv hch

/-- **The concrete step** at an operator of `EwX`, over a memo with the list `v` at its place. -/
theorem ew_step {c : Ctx} {Φ : Frame} {x l e : Expr} (hx : EwX x l e) {v : Value}
    {ts : List Thunk} (hv : v.asList? = some ts) {M : Memo} (hM : M ⟨Φ, l⟩ = some (.val v))
    (rs : List Place) (o : Outcome) :
    Step c M ⟨Φ, x⟩ rs o ↔ rs = ⟨Φ, l⟩ :: elementPlaces x Φ ts e ∧
      ∃ os, Gets M (elementPlaces x Φ ts e) os ∧ strict os (ewVal c Φ ts x) = some o := by
  rcases hx with rfl | ⟨dir, rfl⟩ | ⟨ty, rfl⟩ | rfl
  · constructor
    · intro hs
      cases hs with
      | filter hl hv' hg ho =>
        simp only [hM, Option.some.injEq, Outcome.val.injEq] at hl
        subst hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | filterNone hl hn =>
        simp only [hM, Option.some.injEq] at hl
        exact (hn v hl.symm).elim
    · rintro ⟨rfl, os, hg, ho⟩
      exact Step.filter hM hv hg ho
  · constructor
    · intro hs
      cases hs with
      | sort hl hv' hg ho =>
        simp only [hM, Option.some.injEq, Outcome.val.injEq] at hl
        subst hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | sortNone hl hn =>
        simp only [hM, Option.some.injEq] at hl
        exact (hn v hl.symm).elim
    · rintro ⟨rfl, os, hg, ho⟩
      exact Step.sort hM hv hg ho
  · constructor
    · intro hs
      cases hs with
      | sum hl hv' hg ho =>
        simp only [hM, Option.some.injEq, Outcome.val.injEq] at hl
        subst hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | sumNone hl hn =>
        simp only [hM, Option.some.injEq] at hl
        exact (hn v hl.symm).elim
    · rintro ⟨rfl, os, hg, ho⟩
      exact Step.sum hM hv hg ho
  · constructor
    · intro hs
      cases hs with
      | product hl hv' hg ho =>
        simp only [hM, Option.some.injEq, Outcome.val.injEq] at hl
        subst hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | productNone hl hn =>
        simp only [hM, Option.some.injEq] at hl
        exact (hn v hl.symm).elim
    · rintro ⟨rfl, os, hg, ho⟩
      exact Step.product hM hv hg ho

/-- A fold of `Op.apply` gives no `present` source. -/
theorem foldOut_notPresent (c : Ctx) (Φ : Frame) (op : Op) :
    ∀ (acc : Value) (vs : List Value) (o : Outcome), foldOut c Φ op acc vs = some o →
      ¬ o.HasPresent := by
  intro acc vs
  induction vs generalizing acc with
  | nil =>
    intro o h
    simp only [foldOut, Option.some.injEq] at h
    subst h
    exact val_notPresent _
  | cons v vs ih =>
    intro o h
    simp only [foldOut] at h
    split at h
    · exact ih _ o h
    · rename_i cause _
      simp only [Option.some.injEq] at h
      subst h
      refine raise_notPresent ?_
      cases cause <;> simp [Cause.requirement]
    · cases h

/-- The operations of `EwX` give no `present` source. -/
theorem ewVal_notPresent (c : Ctx) (Φ : Frame) (ts : List Thunk) {x l e : Expr} (hx : EwX x l e)
    (vs : List Value) (o : Outcome) (h : ewVal c Φ ts x vs = some o) : ¬ o.HasPresent := by
  rcases hx with rfl | ⟨dir, rfl⟩ | ⟨ty, rfl⟩ | rfl
  · simp only [ewVal, Option.some.injEq] at h
    subst h
    exact val_notPresent _
  · simp only [ewVal, Option.some.injEq] at h
    subst h
    exact val_notPresent _
  · simp only [ewVal, sumOut] at h
    obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.mp h
    exact foldOut_notPresent c Φ .add z vs o hz
  · cases vs with
    | nil =>
      simp only [ewVal, productOut, Option.some.injEq] at h
      subst h
      exact raise_notPresent (by simp)
    | cons v vs =>
      simp only [ewVal, productOut] at h
      exact foldOut_notPresent c Φ .mul v vs o h

/-! ## The fold, with the outcomes of the abstract step in place of `OpRule` -/

section Ew

variable {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
  {f : List Value → Option Outcome} {R : Place → ARec}

/-- **Empty**: an element place with no outcome gives no outcome. -/
theorem ew_empty_none (hO : ∀ o, StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = true) (o : Outcome) :
    ¬ StepOut w π o := by
  obtain ⟨ρ, hρ, hb⟩ := (any_map_iff _).mp he
  intro ho
  exact fold_empty hρ (fun x hx => (rep_isEmpty (hA ρ hρ)).mp hb ⟨x, hx⟩) o ((hO o).mp ho).1

/-- **Top**: over element places with outcomes, a `Top` one makes the operator `Top` with no
parts, its values being rigid or lists. -/
theorem ew_top_exact (hO : ∀ o, StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hS : StrictLike ps op f)
    (hrig : ∀ v, StepOut w π (.val v) → v.Rigid ∨ v.IsListLike)
    (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = true) :
    Exact (Clo (StepOut w π)) topR ∧ ∃ o, StepOut w π o := by
  obtain ⟨ρ, hρ, hb⟩ := (any_map_iff _).mp ht
  obtain ⟨o, ho, hp, hd⟩ := fold_top hS (fold_some hA he) hρ ((rep_isTop (hA ρ hρ)).mp hb)
  have hso : StepOut w π o := (hO o).mpr ⟨ho, hd⟩
  refine ⟨mkTop (Or.inl ⟨o, hso, hp⟩) rfl ?_ ?_ (fun v hv => by simp [AParts.empty] at hv), o, hso⟩
  · intro j
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    intro h
    rcases hrig _ h with h1 | ⟨ts, h2⟩
    · exact not_rigid_inst' j h1
    · simp [Value.asList?] at h2
  · intro v hv hl _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    intro h
    rcases hrig _ h with h1 | h2
    · exact hv h1
    · exact hl h2

/-- **No `present` source** when no element place is `Top`. -/
theorem ew_noPresent (hO : ∀ o, StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hS : StrictLike ps op f)
    (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) {o : Outcome} (ho : StepOut w π o) :
    ¬ o.HasPresent := by
  intro hp
  obtain ⟨ρ, hρ, hm⟩ := fold_present hS hf ((hO o).mp ho).1 hp
  have h1 := (rep_isTop (hA ρ hρ)).mpr hm
  have h2 : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = true :=
    (any_map_iff _).mpr ⟨ρ, hρ, h1⟩
  rw [ht] at h2
  cases h2

/-- The rep of the final flag: exact for `FinOut`. -/
theorem ew_fin_exact (hO : ∀ o, StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hS : StrictLike ps op f)
    (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent)
    (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    Exact (Clo (FinOut w π ((ps.map fun ρ => (R ρ).rep).any ARep.isFin)))
      (if (ps.map fun ρ => (R ρ).rep).any ARep.isFin then .plain true AParts.empty
       else ARep.empty) := by
  cases hfin : (ps.map fun ρ => (R ρ).rep).any ARep.isFin
  · exact exact_congr (clo_congr (fun o => by simp [FinOut])) exact_empty
  · simp only [↓reduceIte]
    obtain ⟨ρ, hρ, x, hx, hxn⟩ := (fold_fin_iff hA ht).mp hfin
    obtain ⟨o, ho, hon⟩ := (fold_violation hS (fold_some hA he)).mpr
      (Or.inl ⟨ρ, hρ, x, hx, hxn⟩)
    have hd : o.DepthLE w.depthLimit := depth_noValue hon _
    have hso : StepOut w π o := (hO o).mpr ⟨ho, hd⟩
    have hnp : ∀ o, FinOut w π true o → ¬ o.HasPresent := fun o h =>
      ew_noPresent hO hA hS hf ht h.2.1
    have hnv : ∀ v, ¬ FinOut w π true (.val v) := fun v h => h.2.2 v rfl
    have hns : ¬ Spread (FinOut w π true) := by
      rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, -, ⟨v, rfl, -⟩ | ⟨v, rfl, -⟩⟩)
      · exact hnp o ho hp
      · exact hnv v h₁
      · exact hnv v h₂
    refine mkPlain hns (fun v _ => hnv v) ⟨fun _ => rfl, fun _ => ⟨o, ⟨rfl, hso, hon⟩, hon⟩⟩
      (fun v _ => by simp [AParts.empty, hnv v]) (fun v hv => by simp [AParts.empty] at hv)
      (fun j => by simp [AParts.empty, hnv]) (fun v _ _ _ => by simp [AParts.empty, hnv v])
      (fun v hv => by simp [AParts.empty] at hv)

/-- **The outcomes**, when no element place is `Top`: the violations of the element places and the
outcomes of the values within the depth limit. -/
theorem ew_union (hO : ∀ o, StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hS : StrictLike ps op f)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) (o : Outcome) :
    StepOut w π o ↔ Union (FinOut w π ((ps.map fun ρ => (R ρ).rep).any ARep.isFin))
      (fun o => ValOut w ps f o ∧ o.DepthLE w.depthLimit) o := by
  constructor
  · intro ho
    obtain ⟨hout, hd⟩ := (hO o).mp ho
    rcases fold_cases hS hout with hv | ⟨hon, ρ, hρ, x, hx, hxn⟩
    · exact Or.inr ⟨hv, hd⟩
    · exact Or.inl ⟨(fold_fin_iff hA ht).mpr ⟨ρ, hρ, x, hx, hxn⟩, ho, hon⟩
  · rintro (⟨-, ho, -⟩ | ⟨⟨M, vs, hg, hV, hfv⟩, hd⟩)
    · exact ho
    · exact (hO o).mpr ⟨⟨M, ⟨_, hg, by rw [hS.vals]; exact hfv⟩, hV⟩, hd⟩

/-- Whether the operator has an outcome, when no element place is empty or `Top`: an element place
may be a violation, or the values give one. -/
theorem ew_any_iff (hO : ∀ o, StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hS : StrictLike ps op f)
    (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    (∃ o, StepOut w π o) ↔ (ps.map fun ρ => (R ρ).rep).any ARep.isFin = true ∨
      ∃ o, ValOut w ps f o ∧ o.DepthLE w.depthLimit := by
  constructor
  · rintro ⟨o, ho⟩
    rcases (ew_union hO hA hS ht o).mp ho with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr ⟨o, h⟩
  · rintro (hfin | ⟨o, h⟩)
    · obtain ⟨ρ, hρ, x, hx, hxn⟩ := (fold_fin_iff hA ht).mp hfin
      obtain ⟨o, ho, hon⟩ := (fold_violation hS (fold_some hA he)).mpr
        (Or.inl ⟨ρ, hρ, x, hx, hxn⟩)
      exact ⟨o, (hO o).mpr ⟨ho, depth_noValue hon _⟩⟩
    · exact ⟨o, (ew_union hO hA hS ht o).mpr (Or.inr h)⟩

end Ew

/-! ## The search with the fixed entry of the list -/

/-- The fixed entry of the search of `elementwise`: the list place with its list. -/
def ewF (ρ : Place) (v : Value) : List Entry := [⟨ρ, .val v, []⟩]

theorem ofEntries_ewF (ρ x : Place) (v : Value) :
    Memo.ofEntries (ewF ρ v) x = if ρ = x then some (.val v) else none := by
  by_cases h : ρ = x
  · subst h
    simp [Memo.ofEntries, ewF]
  · simp [Memo.ofEntries, ewF, h]

theorem extOf_ewF {ρ : Place} {v : Value} {M : Memo} :
    Lemma.Link.QuerySearch.ExtOf (ewF ρ v) M ↔ M ρ = some (.val v) := by
  constructor
  · intro h
    exact h ρ _ (by rw [ofEntries_ewF]; simp)
  · intro h x y hx
    rw [ofEntries_ewF] at hx
    split at hx
    · rename_i hρ
      subst hρ
      rw [h, hx]
    · cases hx

/-- **The search in the mode `values`** with the fixed entry of the list, over element places that
are not `Top`: its outcomes are those of the operation on the values of the element places, within
the depth limit. -/
theorem witOutF_ew {π ρ : Place} {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} {R : Place → ARec} {v : Value}
    (hρ : ρ ∉ ps) (hel : ¬ π.IsElement)
    (hstep : ∀ M rs o, M ρ = some (.val v) →
      (Step w.ctx M π rs o ↔ rs = ρ :: ps ∧ ∃ os, Gets M ps os ∧ op os = some o))
    (hS : StrictLike ps op f) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) (o : Outcome) :
    Lemma.Link.QuerySearch.WitOutF w R .values (ewF ρ v) π o ↔ ValOut w ps f o ∧ o.DepthLE w.depthLimit := by
  have hnt : ∀ ρ ∈ ps, ∀ p, (R ρ).rep ≠ .top p := by
    intro ρ hρ p hp
    have := fold_notTop ht ρ hρ
    rw [hp] at this
    cases this
  have hne : ∀ r ∈ ps, Memo.ofEntries (ewF ρ v) r = none := by
    intro r hr
    rw [ofEntries_ewF]
    have : ρ ≠ r := fun h => hρ (h ▸ hr)
    simp [this]
  constructor
  · rintro ⟨-, M, rs, hF, hW, -, hs, hd⟩
    have hM := extOf_ewF.mp hF
    obtain ⟨rfl, os, hg, hop⟩ := (hstep M rs o hM).mp hs
    refine ⟨(fold_values hS w.ctx hA hnt o).mpr ⟨M, fun r hr => ?_, os, hg, hop⟩, hd⟩
    obtain ⟨x, hx⟩ := gets_mem_left hg hr
    exact ⟨x, hx, hW r (List.mem_cons_of_mem _ hr) (hne r hr) x hx⟩
  · rintro ⟨hv, hd⟩
    obtain ⟨M, hW, os, hg, hop⟩ := (fold_values hS w.ctx hA hnt o).mp hv
    have hg' := gets_congr (M' := setM M ρ (.val v)) hg
      (fun r hr => setM_ne _ (fun h => hρ (h ▸ hr)))
    refine ⟨hel, setM M ρ (.val v), ρ :: ps, extOf_ewF.mpr (setM_at _ _ _), ?_, ?_,
      (hstep _ _ o (setM_at _ _ _)).mpr ⟨rfl, os, hg', hop⟩, hd⟩
    · intro r hr hn x hx
      have hr' : r ∈ ps := by
        rcases List.mem_cons.mp hr with rfl | h
        · rw [ofEntries_ewF] at hn
          simp at hn
        · exact h
      rw [setM_ne (ρ := ρ) (r := r) _ (fun h => hρ (by rw [← h]; exact hr'))] at hx
      obtain ⟨y, hy, hw⟩ := hW r hr'
      rw [hx] at hy
      cases hy
      exact hw
    · intro r hr hn
      rcases List.mem_cons.mp hr with rfl | h
      · rw [ofEntries_ewF] at hn
        simp at hn
      · exact hA r h

end AbsStep

end Lemma.Ir
