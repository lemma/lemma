import Proofs.FlowRequests
import Proofs.Passes

/-! The bound (`CORE.md` 6.6): no frames and no places of an evaluation are more than it. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning Specification

section

variable {p : Program} {request : Request} {frames : List Frame} {entries : List Entry}
  {m : Weight (analysisAt entries)}

/-! ## Larger numbers -/

/-- Numbers of terms that are not less. -/
def Within (f g : Nat → Nat) : Prop := ∀ a : Usize, f a.val ≤ g a.val

theorem sumOf_mono {f g : Nat → Nat} (h : Within f g) (es : List Usize) : sumOf f es ≤ sumOf g es :=
  List.sum_le_sum fun a _ => h a

theorem argumentsOf_mono {f g : Nat → Nat} (h : Within f g) (t : Usize) (node : Node) :
    argumentsOf p f t node ≤ argumentsOf p g t node := by
  unfold argumentsOf
  split
  · exact List.sum_le_sum fun a _ => h a.term
  · exact Nat.le_refl _

theorem sourceNumber_mono {f g : Nat → Nat} (h : Within f g) (P : Parameter) :
    sourceNumber p f P ≤ sourceNumber p g P :=
  Nat.add_le_add (Nat.add_le_add (h P.given) (sumOf_mono h _))
    (List.sum_le_sum fun node _ => argumentsOf_mono h P.term node)

theorem labelNumber_mono {f g : Nat → Nat} (h : Within f g) (label d : Usize) :
    labelNumber p f label d ≤ labelNumber p g label d := by
  unfold labelNumber
  cases p.definitions.val[d.val]? with
  | none => simp
  | some D =>
    cases hf : fieldOf D label with
    | none => simp [hf]
    | some x => simpa [hf] using h x.2.2

/-- What the values of terms count for. -/
noncomputable def totals (m : Weight (analysisAt entries)) (frames : List Frame) (e : Nat) : Nat :=
  totalOf m frames (index e)

theorem totals_within {number : Nat → Nat} (h : ∀ e : Usize, totalOf m frames e ≤ number e.val) :
    Within (totals m frames) number := fun a => by
  unfold totals
  rw [index_usize]
  exact h a

/-! ## The rules -/

/-- What the values of a term count for is at most what its rule gives. -/
theorem flow_le (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {number uses : Nat → Nat} (hnum : ∀ e : Usize, totalOf m frames e ≤ number e.val)
    (huse : ∀ w (e : Usize), totalOf (useWeight (analysisAt entries) w) frames e ≤ uses e.val)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) {n : Nat}
    (hr : flowNumber p uses number scope node.term = some n) : totalOf m frames e ≤ n := by
  have hw := totals_within hnum
  have hm : Scoped p e node := (premises_term hp hn).1
  obtain ⟨scope', hs', -, hm⟩ := hm
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  have source : ∀ {d x : Usize} {k : Nat}, parameterNumber p number d x = some k →
      ∃ D P, p.definitions.val[d.val]? = some D ∧ D.parameters.val[x.val]? = some P ∧
        sourceNumber p (totals m frames) P ≤ k := by
    intro d x k hk
    unfold parameterNumber at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨D, hD, P, hP, rfl⟩ := hk
    exact ⟨D, P, hD, hP, sourceNumber_mono hw P⟩
  cases ht : node.term with
  | Parameter x =>
    rw [ht] at hr
    cases scope with
    | Definition d =>
      obtain ⟨D, P, hD, hP, hle⟩ := source hr
      exact (total_parameter h hn ht hs hD hP).trans hle
    | _ => cases hr
  | Read l =>
    rw [ht] at hr
    have field : ∀ d, definitionOf scope = some d → NotBody scope →
        fieldNumber p number d l = some n → totalOf m frames e ≤ n := by
      intro d hd hb hf
      unfold fieldNumber at hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
      obtain ⟨D, hD, g, hg, rfl⟩ := hf
      exact (total_read h hp hn ht hs hb hd hD hg).trans (hnum _)
    cases scope with
    | Root => cases hr
    | Definition d => exact field d rfl (by intro a b; simp) hr
    | Provider d => exact field d rfl (by intro a b; simp) hr
    | Predicate d x => exact field d rfl (by intro a b; simp) hr
    | Body o d => cases hr
  | Binder k =>
    rw [ht] at hr
    cases scope with
    | Predicate d x =>
      obtain ⟨D, P, hD, hP, hle⟩ := source hr
      exact (total_refined h hp hn ht hs hD hP).trans hle
    | Body o d =>
      obtain ⟨outer, each, list, hon, hot, -, -⟩ := bodied hp _ o d hs
      simp only [flowNumber, binderNumber, eachOfTerm, hon, hot, Option.bind_eq_bind,
        Option.bind_some] at hr
      split_ifs at hr with hk
      cases hr
      exact (total_element h hn ht hs hon hot hk).trans (hnum _)
    | _ => cases hr
  | Project a label ds =>
    rw [ht] at hr
    cases hr
    refine (total_project h hp hn ht (uses := uses a.val) fun w => huse w a).trans ?_
    exact Nat.mul_le_mul_left _ (List.sum_le_sum fun d _ => labelNumber_mono hw label d)
  | Primitive op es =>
    rw [ht] at hr
    cases op with
    | Append =>
      cases hr
      exact (total_primitive h hp hn ht (.inl rfl)).trans (sumOf_mono hw es.val)
    | Top =>
      cases hr
      exact (total_primitive h hp hn ht (.inr rfl)).trans (sumOf_mono hw es.val)
    | _ => cases hr
  | Choose d bs =>
    rw [ht] at hr
    cases hr
    exact (total_choose h hn ht).trans (Nat.add_le_add (hnum d) (sumOf_mono hw _))
  | Veto k msg =>
    rw [total_veto h hn ht]
    exact Nat.zero_le _
  | Each each =>
    rw [ht] at hr
    obtain ⟨op, list, body, sc⟩ := each
    cases op with
    | Filter =>
      cases hr
      exact (total_filter h hp hn ht (.inl rfl)).trans (hnum _)
    | «Sort» b =>
      cases hr
      exact (total_filter h hp hn ht (.inr ⟨b, rfl⟩)).trans (hnum _)
    | Find y =>
      cases hr
      exact (total_find h hp hn ht rfl).trans (hnum _)
    | _ => cases hr
  | End last list =>
    rw [ht] at hr
    cases hr
    exact (total_end h hn ht).trans (hnum _)
  | _ => rw [ht] at hr; cases hr

theorem length_rule_le (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {rows : Nat} {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    {c : Specification.Counts}
    (hframes : ∀ s scope, p.scopes.val[s]? = some scope → framesAt frames s ≤ c.frames s)
    (hlen : ∀ e : Usize, totalOf (lengthWeight (analysisAt entries)) frames e ≤ c.lengths e.val)
    (huse : ∀ w (e : Usize), totalOf (useWeight (analysisAt entries) w) frames e ≤ c.uses e.val)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) {n : Nat}
    (hr : lengthRule p rows c node scope = some n) :
    totalOf (lengthWeight (analysisAt entries)) frames e ≤ n := by
  cases ht : node.term with
  | Given x =>
    simp only [lengthRule, ht, Option.some.injEq] at hr
    exact hr ▸ total_given h hp ho hn ht
  | List es =>
    simp only [lengthRule, ht, Option.some.injEq] at hr
    rw [← hr]
    refine (total_limit h hn (n := es.val.length) fun φ hφ v hv => ?_).trans
      (Nat.mul_le_mul_right _ (hframes _ _ hs))
    by_cases hne : (lengthWeight (analysisAt entries)).of v = 0
    · rw [hne]; exact Nat.zero_le _
    have hne' : (lengthWeight (analysisAt entries)).out
        (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0 := by rw [hv]; exact hne
    obtain ⟨u, n', frame, reads, hu, hn', -, -, hrule⟩ := h.counted hφ hne'
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    rw [ht] at hrule
    rw [hrule.1] at hv
    simp only [settledValue, Out.value.injEq] at hv
    subst hv
    rw [lengthWeight_list, List.length_map]
  | Each each =>
    obtain ⟨op, list, body, sc⟩ := each
    cases op with
    | Map =>
      simp only [lengthRule, ht, Option.some.injEq] at hr
      rw [← hr]
      refine le_trans (total_same fun φ hφ hne => ?_) (hlen list)
      obtain ⟨v, es, ks, hv, hes, hk, hof⟩ := h.operator hp hφ hn ht hne
      simp only [eachOf, settledValue, Out.value.injEq] at hof
      subst hof
      simp only at hes
      rw [hv, hes]
      simp only [Weight.out, lengthWeight_list, List.length_map, hk.1]
      exact Nat.le_refl _
    | _ =>
      refine flow_le h hp hlen huse hn hs ?_
      rw [ht]
      simpa [lengthRule, ht] using hr
  | _ =>
    refine flow_le h hp hlen huse hn hs ?_
    rw [ht]
    simpa [lengthRule, ht] using hr

theorem use_rule_le (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {c : Specification.Counts}
    (huse : ∀ w (e : Usize), totalOf (useWeight (analysisAt entries) w) frames e ≤ c.uses e.val)
    (w : Usize) {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) {n : Nat}
    (hr : useRule p c node scope = some n) :
    totalOf (useWeight (analysisAt entries) w) frames e ≤ n := by
  have hw := totals_within (huse w)
  cases ht : node.term with
  | Given x =>
    simp only [useRule, ht, Option.some.injEq] at hr
    exact hr ▸ use_given h hp hn ht w
  | Apply a =>
    simp only [useRule, ht, Option.some.injEq] at hr
    exact hr ▸ use_apply h hn ht w
  | List es =>
    simp only [useRule, ht, Option.some.injEq] at hr
    exact hr ▸ (total_literal h (useWeight_placed w) hn ht).trans (sumOf_mono hw es.val)
  | Each each =>
    obtain ⟨op, list, body, sc⟩ := each
    cases op with
    | Map =>
      simp only [useRule, ht, Option.some.injEq] at hr
      exact hr ▸ (total_map h hp (useWeight_placed w) hn ht rfl).trans (huse w body)
    | _ =>
      refine flow_le h hp (huse w) huse hn hs ?_
      rw [ht]
      simpa [useRule, ht] using hr
  | _ =>
    refine flow_le h hp (huse w) huse hn hs ?_
    rw [ht]
    simpa [useRule, ht] using hr

/-! ## The passes -/

/-- More frames, for elements of lists that are values. -/
structure Extended (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (more : List Frame) : Prop where
  prefix' : frames <+: more
  tree : FrameTree p request more
  listed : ∀ (k : Nat) f ψ o j node each, more[k]? = some f → f.origin = .Element ⟨ψ, o⟩ j →
    p.terms.val[o.val]? = some node → node.term = .Each each →
    ∃ es, (analysisAt entries ⟨ψ, each.list⟩).outcome = .value (.list es) ∧ j.val < es.length

theorem framesAt_prefix {more : List Frame} (h : frames <+: more) (s : Nat) :
    framesAt frames s ≤ framesAt more s := by
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨f, hf, hs⟩ := mem_positions.mp hi
  obtain ⟨t, rfl⟩ := h
  exact mem_positions.mpr ⟨f, get_extend t hf, hs⟩

/-- The counts are not less than what there is. -/
structure CountsHold (p : Program) (frames : List Frame) (entries : List Entry) (more : List Frame)
    (c : Specification.Counts) : Prop where
  scopes : ∀ s scope, p.scopes.val[s]? = some scope → framesAt more s ≤ c.frames s
  lengths : ∀ e : Usize,
    totalOf (lengthWeight (analysisAt entries)) frames e ≤ c.lengths e.val
  uses : ∀ w (e : Usize), totalOf (useWeight (analysisAt entries) w) frames e ≤ c.uses e.val

/-- The values of a term that is not of the program count for nothing. -/
theorem total_none (h : Filled p request frames entries) {e : Usize}
    (hn : p.terms.val[e.val]? = none) : totalOf m frames e = 0 := by
  refine Finset.sum_eq_zero fun φ hφ => ?_
  by_contra hne
  obtain ⟨v, n, frame, reads, hv, hn', -⟩ := h.counted (Finset.mem_range.mp hφ) hne
  rw [hn] at hn'
  cases hn'

/-- A number of every term, from one of the terms of the program. -/
theorem ofTerm_le (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {g : Nat → Node → Scope → Nat} (hg : ∀ (e : Usize) node scope,
      p.terms.val[e.val]? = some node → p.scopes.val[node.scope.val]? = some scope →
      totalOf m frames e ≤ g e.val node scope) (e : Usize) :
    totalOf m frames e ≤ ofTerm p (g e.val) e.val := by
  cases hn : p.terms.val[e.val]? with
  | none => rw [total_none h hn]; exact Nat.zero_le _
  | some node =>
    obtain ⟨scope, hs, -⟩ := (premises_term hp hn).1
    rw [ofTerm_eq hn hs]
    exact hg e node scope hn hs

theorem getD_le {t a : Nat} {r : Option Nat} (ha : t ≤ a) (hr : ∀ n, r = some n → t ≤ n) :
    t ≤ r.getD a := by
  cases r with
  | none => exact ha
  | some n => exact hr n rfl

theorem CountsHold.pass (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {rows : Nat} {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    {more : List Frame} (hx : Extended p request frames entries more) {c : Specification.Counts}
    (hc : CountsHold p frames entries more c) :
    CountsHold p frames entries more (Specification.pass p rows c) := by
  have hold : ∀ s scope, p.scopes.val[s]? = some scope → framesAt frames s ≤ c.frames s :=
    fun s scope hs => (framesAt_prefix hx.prefix' s).trans (hc.scopes s scope hs)
  refine ⟨fun s scope hs => ?_, fun e => ?_, fun w e => ?_⟩
  · simp only [Specification.pass, hs]
    cases scope with
    | Body o d =>
      obtain ⟨outer, each, list, hon, hot, -, -⟩ := bodied hp s o d hs
      have heo : eachOfTerm p o = some each := by simp [eachOfTerm, hon, hot]
      simp only [heo]
      refine Nat.le_min.mpr ⟨hc.scopes s _ hs, le_trans ?_ (hc.lengths each.list)⟩
      exact body_frames_le h hx.tree hs fun k f ψ j hf _ hor =>
        hx.listed k f ψ o j outer each hf hor hon hot
    | _ => exact hc.scopes s _ hs
  · refine ofTerm_le h hp (g := fun e node scope => lowered (c.lengths e)
      (c.frames node.scope.val * lengthOf node.ty) (lengthRule p rows c node scope))
      (fun e node scope hn hs => ?_) e
    refine Nat.le_min.mpr ⟨hc.lengths e, Nat.le_min.mpr ⟨?_, ?_⟩⟩
    · exact (length_limit h hn).trans (Nat.mul_le_mul_right _ (hold _ _ hs))
    · exact getD_le (hc.lengths e) fun n hr =>
        length_rule_le h hp ho hold hc.lengths hc.uses hn hs hr
  · refine ofTerm_le h hp (g := fun e node scope => lowered (c.uses e)
      (c.frames node.scope.val * instanceCount node.ty) (useRule p c node scope))
      (fun e node scope hn hs => ?_) e
    refine Nat.le_min.mpr ⟨hc.uses w e, Nat.le_min.mpr ⟨?_, ?_⟩⟩
    · exact (use_limit h hn w).trans (Nat.mul_le_mul_right _ (hold _ _ hs))
    · exact getD_le (hc.uses w e) fun n hr => use_rule_le h hp hc.uses w hn hs hr

theorem CountsHold.first (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {rows : Nat} {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    {more : List Frame} (hx : Extended p request frames entries more) {instances f : Nat → Nat}
    (hi : IsCount p rows instances) (hf : IsFrames p instances f) :
    CountsHold p frames entries more (firstCounts p f) := by
  have hframes : ∀ s scope, p.scopes.val[s]? = some scope → framesAt more s ≤ f s := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro scope hs
      have hfs := hf s
      rw [hs] at hfs
      rw [hfs]
      have old : ∀ d, definitionOf scope = some d → NotBody scope →
          framesAt more s ≤ instances d.val := fun d hd hb =>
        (framesAt_le hx.tree hs hb hd).trans (instancesOf_le hp ho hx.tree hi d)
      cases scope with
      | Root => exact framesAt_root hx.tree hs
      | Definition d => exact old d rfl (by intro a b; simp)
      | Provider d => exact old d rfl (by intro a b; simp)
      | Predicate d x => exact old d rfl (by intro a b; simp)
      | Body o d =>
        obtain ⟨outer, each, list, hon, hot, hlt, hl⟩ := bodied hp s o d hs
        simp only [framesOf, hon, hot, hl]
        obtain ⟨⟨sc, hsc, hparts, -⟩, -⟩ := premises_term hp hon
        obtain ⟨list', hl', hls, -⟩ := hparts each.list (by simp [hot, parts])
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        refine (body_frames_le h hx.tree hs fun k fr ψ j hk _ hor =>
          hx.listed k fr ψ o j outer each hk hor hon hot).trans ?_
        refine (length_limit h hl).trans (Nat.mul_le_mul_right _ ?_)
        rw [hls]
        exact (framesAt_prefix hx.prefix' _).trans (ih _ hlt sc hsc)
  have hold : ∀ s scope, p.scopes.val[s]? = some scope → framesAt frames s ≤ f s :=
    fun s scope hs => (framesAt_prefix hx.prefix' s).trans (hframes s scope hs)
  refine ⟨hframes, fun e => ?_, fun w e => ?_⟩
  · exact ofTerm_le h hp (g := fun _ node _ => f node.scope.val * lengthOf node.ty)
      (fun e node scope hn hs =>
        (length_limit h hn).trans (Nat.mul_le_mul_right _ (hold _ _ hs))) e
  · exact ofTerm_le h hp (g := fun _ node _ => f node.scope.val * instanceCount node.ty)
      (fun e node scope hn hs =>
        (use_limit h hn w).trans (Nat.mul_le_mul_right _ (hold _ _ hs))) e

/-- No scope has more frames than are counted. -/
theorem framesAt_counted (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {rows : Nat} {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    {more : List Frame} (hx : Extended p request frames entries more) {instances f : Nat → Nat}
    (hi : IsCount p rows instances) (hf : IsFrames p instances f) {s : Nat} {scope : Scope}
    (hs : p.scopes.val[s]? = some scope) : framesAt more s ≤ passedFrames p rows f s := by
  have key : ∀ n, CountsHold p frames entries more
      ((Specification.pass p rows)^[n] (firstCounts p f)) := by
    intro n
    induction n with
    | zero => exact CountsHold.first h hp ho hx hi hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact CountsHold.pass h hp ho hx ih
  exact (key passCount).scopes s scope hs

/-! ## The bound -/

/-- The frames of an evaluation, and their places, are no more than the bound. -/
theorem places_bound (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {rows : Nat} {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    {more : List Frame} (hx : Extended p request frames entries more) {n : Nat}
    (hn : IsBound p rows n) : (more.map fun frame => sizeOf p frame.scope.val + 1).sum ≤ n := by
  obtain ⟨instances, f, hi, hf, rfl⟩ := hn
  have hN : ∀ frame ∈ more, frame.scope.val < p.scopes.val.length := by
    intro frame hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨scope, hs⟩ := hx.tree.hasScope hi
    exact (List.getElem?_eq_some_iff.mp hs).1
  refine (sum_frames_le more (fun s => Specification.sizeOf p s + 1) hN).trans ?_
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_le_sum fun s hs => Nat.mul_le_mul_right _ ?_
  exact framesAt_counted h hp ho hx hi hf (List.getElem?_eq_getElem (Finset.mem_range.mp hs))

end

end Lemma.Proofs
