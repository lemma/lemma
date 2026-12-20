module
public import Proofs.QueryRankStepIterBase

/-! The rules of `map`, `filter`, `sort`,
`find`, `any`, `all`, `sum` and `product` (`Step`), and `AStep.found`: at a good place they read
good places below it (the list operand, and the body at elements of its list), and give values
below it (`RKStep`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-- The list operand alone. -/
theorem RKI.reads_operand {Φ : Frame} {e l : Expr} {π : Place}
    (hop : GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩) (hr : π ∈ [(⟨Φ, l⟩ : Place)]) :
    GoodP w A π ∧ μ w A π < μ w A ⟨Φ, e⟩ := by
  simp only [List.mem_singleton] at hr
  subst hr
  exact hop

/-- The list operand and the body at the elements of its list. -/
theorem RKI.reads_elements (H : TS.Hyp w A) {Φ : Frame} {e l b : Expr} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b))
    (hop : GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩)
    (hts : ∀ t ∈ ts, RKI.ElemOK w A Φ l t) :
    ∀ r ∈ (⟨Φ, l⟩ : Place) :: elementPlaces e Φ ts b, GoodP w A r ∧ μ w A r < μ w A ⟨Φ, e⟩ := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hop
  · exact RKI.elementPlaces_good H hg hb hts r hr

/-- A value that is a list of elements of the list of the operand is below the operator. -/
theorem RKI.sublist_out {Φ : Frame} {e l : Expr} {ts us : List Thunk}
    (hlt : μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩) (hts : ∀ t ∈ ts, RKI.ElemOK w A Φ l t)
    (hsub : ∀ t ∈ us, t ∈ ts) : OutRk w A ⟨Φ, e⟩ (.val (.list us)) := by
  intro v hv
  cases hv
  exact GoodV.list fun t ht => (hts t (hsub t ht)).1.mono (le_of_lt hlt)

theorem RKI.stepR_map (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l b : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .map l b⟩ rs o) : RKStep w A M ⟨Φ, .map l b⟩ rs o := by
  intro hg hM
  have hbo : (Expr.map l b).bodyOp? = some (l, b) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | map hl hv =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    refine ⟨fun r hr => RKI.reads_operand hop hr, fun v' hv' => ?_⟩
    cases hv'
    refine GoodV.list fun t ht => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    have hb' := RKI.body_pos H hg hbo (hts _ (List.getElem_mem hi)) (Nat.succ_ne_zero i)
    exact GoodT.pending hb'.1 (le_of_lt hb'.2)
  | mapNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_filter (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l cond : Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .filter l cond⟩ rs o) :
    RKStep w A M ⟨Φ, .filter l cond⟩ rs o := by
  intro hg hM
  have hbo : (Expr.filter l cond).bodyOp? = some (l, cond) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | filter hl hv hG ho =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    refine ⟨RKI.reads_elements H hg hbo hop hts, ?_⟩
    rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
    · exact fun v hv => by cases hv
    · cases hvs
      exact RKI.sublist_out hop.2 hts fun t ht => FIter.keep_mem ht
  | filterNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_sort (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l key : Expr} {dir : Direction}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .sort l key dir⟩ rs o) :
    RKStep w A M ⟨Φ, .sort l key dir⟩ rs o := by
  intro hg hM
  have hbo : (Expr.sort l key dir).bodyOp? = some (l, key) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | sort hl hv hG ho =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    refine ⟨RKI.reads_elements H hg hbo hop hts, ?_⟩
    rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
    · exact fun v hv => by cases hv
    · cases hvs
      exact RKI.sublist_out hop.2 hts fun t ht => FIter.sortThunks_mem ht
  | sortNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_find (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l cond : Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .find l cond⟩ rs o) :
    RKStep w A M ⟨Φ, .find l cond⟩ rs o := by
  intro hg hM
  have hbo : (Expr.find l cond).bodyOp? = some (l, cond) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | find hl hv hf =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    have hF := RKI.finds H hg hts hf le_rfl
      (fun r hr o' hm => (hM r (List.mem_cons_of_mem _ hr) o' hm).2)
    refine ⟨fun r hr => ?_, hF.2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact hF.1 r hr
  | findNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_any (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l cond : Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .any l cond⟩ rs o) :
    RKStep w A M ⟨Φ, .any l cond⟩ rs o := by
  intro hg hM
  have hbo : (Expr.any l cond).bodyOp? = some (l, cond) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | any hl hv hG ho =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    refine ⟨fun r hr => ?_, outRk_rigid (QuerySimStepList.junction_scalar ho)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact RKI.elementPlaces_good H hg hbo hts r (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hG r hr)
  | anyNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_all (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l cond : Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .all l cond⟩ rs o) :
    RKStep w A M ⟨Φ, .all l cond⟩ rs o := by
  intro hg hM
  have hbo : (Expr.all l cond).bodyOp? = some (l, cond) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | all hl hv hG ho =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    refine ⟨fun r hr => ?_, outRk_rigid (QuerySimStepList.junction_scalar ho)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact RKI.elementPlaces_good H hg hbo hts r (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hG r hr)
  | allNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_sum (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l b : Expr} {ty : Elem}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .sum l b ty⟩ rs o) :
    RKStep w A M ⟨Φ, .sum l b ty⟩ rs o := by
  intro hg hM
  have hbo : (Expr.sum l b ty).bodyOp? = some (l, b) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | sum hl hv hG ho =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    refine ⟨RKI.reads_elements H hg hbo hop hts, ?_⟩
    rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
    · exact fun v hv => by cases hv
    · exact outRk_rigid fun v hv => QuerySimStepList.sumOut_scalar (hv ▸ hvs)
  | sumNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

theorem RKI.stepR_product (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l b : Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .product l b⟩ rs o) :
    RKStep w A M ⟨Φ, .product l b⟩ rs o := by
  intro hg hM
  have hbo : (Expr.product l b).bodyOp? = some (l, b) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  cases h with
  | product hl hv hG ho =>
    have hx := hM _ List.mem_cons_self _ hl
    have hts := RKI.elems H hg hbo hx.1 hx.2 hv
    have hreads := RKI.reads_elements H hg hbo hop hts
    refine ⟨hreads, ?_⟩
    rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hm, hvs⟩
    · exact fun v hv => by cases hv
    · intro v hv
      subst hv
      rcases QuerySimStepList.productOut_single hvs with hR | rfl
      · exact goodV_rigid hR
      · obtain ⟨r, hr', hMr⟩ := TS.forall₂_mem_right (Lemma.Ir.FPrim.Gets.values hG hm) v
          (List.mem_singleton_self _)
        have hrr := hreads r (List.mem_cons_of_mem _ hr')
        exact ((hM r (List.mem_cons_of_mem _ hr') _ hMr).2 hrr.1 v rfl).mono (le_of_lt hrr.2)
  | productNone hl hn => exact ⟨fun r hr => RKI.reads_operand hop hr, outRk_noValue hn⟩

/-- `AStep.found`: `find` of a list that may change reads its list, the conditions at the elements
up to the one it picks, and that element, all good and below it, and gives what the element gives. -/
theorem RKI.aStep_found (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value}
    {ts : List Thunk} {k : Nat} {t : Thunk} {rt : List Place} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hlR : RKOut w A ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) (ht : ts[k]? = some t) (h : Forces M t rt o) :
    RKStep w A M ⟨Φ, .find l cond⟩
      ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o := by
  intro hg hM
  have hbo : (Expr.find l cond).bodyOp? = some (l, cond) := rfl
  have hop := ranked_operand H hg (l := l) (Or.inl rfl)
  have hts := RKI.elems H hg hbo hl hlR hv
  have htk : t ∈ ts := List.mem_of_getElem? ht
  have hF := Lemma.Ir.QueryDepthW.Rank.RKR.forces h (hts t htk).1 hop.2
    (fun r hr o' hm => (hM r (List.mem_append_right _ hr) o' hm).2)
  refine ⟨fun r hr => ?_, hF.2⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact RKI.reads_elements H hg hbo hop
      (fun t' ht' => hts t' (List.mem_of_mem_take ht')) r hr
  · exact hF.1 r hr

end Rank

end QueryDepthW

end Lemma.Ir
