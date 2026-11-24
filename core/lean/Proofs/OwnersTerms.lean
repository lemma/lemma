import Proofs.OwnersRules

/-! The owners of the values of parameters, request values, fresh measures and primitives
(`CORE.md` 12, theorem 1). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Specification

section

variable {p : Program} {request : Request} {limits : planning.Limits} {answer : Answer}
  {α : Analyses} {path : Path} {v : Val}

theorem strict_const {ops : List Reading} {v₀ : Val}
    (h : (strict ops fun _ => .value v₀).outcome = .value v) : v = v₀ := by
  simp only [strict, Explanation.analysis_outcome, strictOut] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem origin_measure {T : Ty} (h : originOf T.base = some (.By path)) :
    ∃ m, measureOf T = some m ∧ m.owned = .By path := by
  unfold originOf at h
  split at h <;> rename_i m hb
  · exact ⟨m, by simp [measureOf, hb], by simpa using h⟩
  · exact ⟨m, by simp [measureOf, hb], by simpa using h⟩
  · simp at h

theorem scopeParameter_definition {d x : Usize} {definition : Definition} {parameter : Parameter}
    (hd : p.definitions.val[d.val]? = some definition)
    (h : scopeParameter p (.Definition d) x = some parameter) :
    definition.parameters.val[x.val]? = some parameter := by
  simpa [scopeParameter, hd] using h

/-! ## Parameters -/

/-- A value that is owned by the path of the type of its term, in the frame itself. -/
theorem PlaceOwned.fits {pl : Place} (h : PlaceOwned p answer pl v) {T : Ty}
    (ht : HasType p pl.term T) (ho : originOf T.base = some (.By path)) :
    AllOwned p answer pl.frame path v := by
  obtain ⟨n, hn, hf⟩ := ht
  obtain ⟨b, hb, hbf⟩ := origin_fits hf.2 ho
  exact (h n b hn hb).lead (.fits hbf)

/-- 7.8: what a parameter is before its predicates. -/
theorem raw_owned (h : AnswerOf p limits request answer)
    (hp : ∀ site, failing p site = none) {place : Place} {f : Frame} {d x : Usize}
    {definition : Definition} {parameter : Parameter}
    (hf : answer.frames.val[place.frame.val]? = some f)
    (hs : scopeAt p f = some (.Definition d)) (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter) {s : Place}
    (hraw : ∀ α, (Specification.raw p request α f parameter place x).reads = [(s, true)])
    (hv : (analysisAt answer.entries.val s).outcome = .value v) (hown : PlaceOwned p answer s v)
    (ho : originOf parameter.declared.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  obtain ⟨-, -, hty, -⟩ := premises_definition hp hd
  obtain ⟨-, -, -, -, -, -, hgiven, hdefault, -⟩ := hty parameter (List.mem_of_getElem? hx)
  have hraw := hraw (analysisAt answer.entries.val)
  unfold Specification.raw at hraw
  cases harg : argumentPlace p f place.frame x with
  | none =>
    rw [harg] at hraw
    simp only at hraw
    cases hg : provided request f x with
    | some g =>
      rw [hg] at hraw
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hraw
      subst hraw
      exact hown.fits hgiven ho
    | none =>
      rw [hg] at hraw
      simp only at hraw
      cases hdef : parameter.default with
      | none =>
        rw [hdef] at hraw
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hraw
        subst hraw
        exact hown.fits hgiven ho
      | some t =>
        rw [hdef] at hraw
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hraw
        subst hraw
        exact hown.fits (hdefault t hdef) ho
  | some a =>
    rw [harg] at hraw
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hraw
    subst hraw
    obtain ⟨w, outer, -, horig, -⟩ := h.good.instance_held hp hf (.inl hs)
    unfold argumentPlace at harg
    split at harg
    · rename_i q hq
      rw [hq] at horig
      generalize f.part = part at horig
      cases horig with
      | application hn ha hc =>
        rename_i node application caller
        rw [hn] at harg
        simp only [ha] at harg
        obtain ⟨arg, hfind, hplace⟩ := Option.map_eq_some_iff.mp harg
        obtain ⟨-, -, -, hty⟩ := premises_term hp hn
        simp only [Typed, ha] at hty
        obtain ⟨-, -, callee, hcallee, -, hargs⟩ := hty
        obtain rfl := Option.some.inj (hcallee.symm.trans hd)
        unfold argumentOf at hfind
        have hparam : arg.parameter = x := by simpa using List.find?_some hfind
        obtain ⟨parameter', hx', -, hcase⟩ := hargs arg (List.mem_of_find?_eq_some hfind)
        rw [hparam] at hx'
        obtain rfl := Option.some.inj (hx'.symm.trans hx)
        rcases hcase with ⟨ht, hl | hfree⟩ | ⟨n, k, m, hn', hveto⟩
        · rw [hl] at hplace
          simp only [ite_true] at hplace
          subst hplace
          exact hown.fits ht ho
        · exact absurd ho (origin_free hfree)
        · exfalso
          obtain ⟨e, he, hep, -⟩ := analysisAt_value hv
          obtain ⟨node', -, hn'', -, -, reads, -, hrule⟩ := h.isAnswer.ruled e he
          rw [hep, ← hplace] at hn''
          obtain rfl := Option.some.inj (hn''.symm.trans hn')
          rw [hveto] at hrule
          have hre := Explanation.analysisAt_entry h.isAnswer.once he
          rw [hep] at hre
          rw [hre, hrule.1] at hv
          cases k <;> simp [veto, fixed] at hv
    · cases harg

/-- 7.8: a parameter. -/
theorem parameter_owned (h : AnswerOf p limits request answer)
    (hp : ∀ site, failing p site = none) {place : Place} {f : Frame} {node : Node} {x : Usize}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : answer.frames.val[place.frame.val]? = some f) (hs : f.scope = node.scope)
    (ht : node.term = .Parameter x) (hty : Typed p node) {a : Reading}
    {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨f', definition, parameter, hf', hd, hx, hr⟩ := hr
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨d, hsc, hdd⟩ := Stability.parameter_site hp hn hf hs (.inl ht) hd
  obtain ⟨scope, parameter', hscope, hpar, hsub⟩ := hty
  obtain rfl : scope = .Definition d := by
    unfold scopeAt at hsc
    rw [hs, hscope] at hsc
    exact Option.some.inj hsc
  obtain rfl := Option.some.inj ((scopeParameter_definition hdd hpar).symm.trans hx)
  obtain ⟨b, hb, hbf⟩ := origin_fits hsub.2 ho
  obtain ⟨s, hsr⟩ := raw_place p request f' parameter' place x
  have key : (analysisAt answer.entries.val s).outcome = .value v ∧ (s, true) ∈ reads := by
    rcases hr with ⟨-, ha, hre⟩ | ⟨v₀, k, hv₀, -, -, ha, hre⟩
    · rw [ha, (hsr _).1] at hv
      exact ⟨hv, by rw [hre, (hsr _).2]; simp⟩
    · rw [ha, Explanation.dependent_outcome] at hv
      obtain rfl := strict_const hv
      rw [(hsr _).1] at hv₀
      exact ⟨hv₀, by rw [hre, (hsr _).2]; simp⟩
  exact (raw_owned h hp hf hsc hdd hx (fun α => (hsr α).2) key.1 (hreads _ key.2 v key.1) hb).lead
    (.fits hbf)

/-! ## Request values -/

theorem inUnit_value {F : Usize} {owner : Option Usize} {n s : ℚ}
    (h : inUnit F owner n s = .value v) : ∃ q, v = .measure q F owner := by
  unfold inUnit at h
  split_ifs at h
  cases h
  exact ⟨_, rfl⟩

/-- The measures of the value have the owner. -/
def AllOwner (v : Val) (owner : Option Usize) : Prop := ∀ o, HasOwner v o → o = owner

theorem givenEnd_owner {x : Reader} {e : GivenEnd} (h : givenEnd x e = .value v) :
    AllOwner v x.owner := by
  intro o ho
  cases e with
  | Magnitude r u =>
    obtain ⟨q, rfl⟩ := inUnit_value h
    cases ho
    rfl
  | _ =>
    simp only [givenEnd, Out.value.injEq] at h
    subst h
    cases ho

theorem range_owner {a b : Val} {owner : Option Usize} (ha : AllOwner a owner)
    (hb : AllOwner b owner) : AllOwner (.range a b) owner := by
  intro o ho
  cases ho with
  | lower ho => exact ha o ho
  | upper ho => exact hb o ho

theorem applyDates_range (a b : Val) : applyDates .Range [a, b] =
    some (match compareVals a b with
      | none => .veto (.computation .NoOrdering)
      | some .gt => .value (.range b a)
      | some _ => .value (.range a b)) := by
  cases a <;> cases b <;> rfl

theorem givenItem_owner {x : Reader} {i : GivenItem} (h : givenItem x i = .value v) :
    AllOwner v x.owner := by
  cases i with
  | Magnitude r u =>
    intro o ho
    obtain ⟨q, rfl⟩ := inUnit_value h
    cases ho
    rfl
  | Range a b =>
    simp only [givenItem] at h
    cases ha : givenEnd x a with
    | veto r => rw [ha] at h; simp [rangeOut] at h
    | value va =>
      cases hb : givenEnd x b with
      | veto r => rw [ha, hb] at h; simp [rangeOut] at h
      | value vb =>
        rw [ha, hb] at h
        simp only [rangeOut, applyDates_range, Option.getD_some] at h
        split at h
        · cases h
        · cases h; exact range_owner (givenEnd_owner hb) (givenEnd_owner ha)
        · cases h; exact range_owner (givenEnd_owner ha) (givenEnd_owner hb)
  | _ =>
    simp only [givenItem, Out.value.injEq] at h
    subst h
    intro o ho
    cases ho

theorem listOut_value {outs : List Out} (h : listOut outs = .value v) : ∃ es, v = .list es ∧
    ∀ x ∈ es, ∃ w, x = .ready w ∧ .value w ∈ outs := by
  unfold listOut at h
  split at h
  · cases h
  · cases h
    refine ⟨_, rfl, fun x hx => ?_⟩
    obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
    cases o with
    | veto r => simp at hox
    | value w =>
      simp only [Option.some.injEq] at hox
      exact ⟨w, hox.symm, ho⟩

/-- The measures of a request value have the owner that it is read with. -/
theorem givenOut_owned {x : Reader} {g : Given} (h : givenOut x g = .value v) {φ w : Usize}
    (hw : x.owner = some w) (hp : PathAt p answer φ path w) : AllOwned p answer φ path v := by
  have owns : ∀ {u}, AllOwner u x.owner → Owns p answer φ path u := by
    intro u hu o ho
    exact ⟨w, (hu o ho).trans hw, hp⟩
  cases g with
  | Item i =>
    refine .item (owns (givenItem_owner h)) ?_
    rintro es rfl
    have key : ∀ i, givenItem x i ≠ .value (.list es) := by
      intro i hi
      cases i with
      | Magnitude r u => obtain ⟨q, hq⟩ := inUnit_value hi; cases hq
      | Range a b =>
        simp only [givenItem] at hi
        cases ha : givenEnd x a with
        | veto r => rw [ha] at hi; simp [rangeOut] at hi
        | value va =>
          cases hb : givenEnd x b with
          | veto r => rw [ha, hb] at hi; simp [rangeOut] at hi
          | value vb =>
            rw [ha, hb] at hi
            simp only [rangeOut, applyDates_range, Option.getD_some] at hi
            split at hi <;> cases hi
      | _ => simp [givenItem] at hi
    exact key i h
  | List is =>
    obtain ⟨es, rfl, hes⟩ := listOut_value h
    refine .list fun y hy => ?_
    obtain ⟨u, rfl, hu⟩ := hes y hy
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hu
    exact owns (givenItem_owner hi)
  | Rows rows => simp [givenOut] at h

theorem instanceOf_some {a : Reading} {w : Usize} (h : instanceOf a = some w) :
    a.outcome = .value (.instance w) := by
  unfold instanceOf at h
  split at h
  · rename_i j hj
    cases h
    exact hj
  · cases h

/-- A term that spells the path of an owner, and is an instance. -/
theorem owner_path (h : AnswerOf p limits request answer) {φ e w : Usize}
    (hs : OwnerSpells p e path)
    (hw : instanceOf (analysisAt answer.entries.val ⟨φ, e⟩) = some w) :
    PathAt p answer φ path w :=
  spells_at h.isAnswer hs.2 (analysisAt_value (instanceOf_some hw))

theorem scaled_value {d family owner : Usize} {units : List Usize} {f : (Usize → ℚ) → Out}
    (h : (scaled p α d family units owner f).1.outcome = .value v) : ∃ scale, f scale = .value v := by
  obtain ⟨vs, -, hv, -⟩ := strict_value h
  exact ⟨_, hv⟩

/-- A head that is no instance has no value that an owner is needed for. -/
theorem no_instance (h : AnswerOf p limits request answer) {φ e : Usize}
    (hs : OwnerSpells p e path) (hn : instanceOf (analysisAt answer.entries.val ⟨φ, e⟩) = none) :
    (analysisAt answer.entries.val ⟨φ, e⟩).outcome ≠ .value v := by
  intro hv
  obtain ⟨⟨node, hnode, hl, hb⟩, -⟩ := hs
  obtain ⟨key, w, rfl, hw⟩ := h.value_typed hv hnode
  generalize node.ty = T at hl hb hw
  obtain ⟨list, base⟩ := T
  simp only at hl hb
  cases hw with
  | item _ hi =>
    simp only at hi
    cases hb with
    | instance' => cases hi <;> simp_all [baseKind, instanceOf, val, item]
    | rowInstance => cases hi <;> simp_all [baseKind, instanceOf, val, item]
  | list hl' => exact hl' hl

/-- 7.8: the request value of a parameter. -/
theorem given_owned (h : AnswerOf p limits request answer)
    (hp : ∀ site, failing p site = none) {place : Place} {f : Frame} {node : Node} {x : Usize}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : answer.frames.val[place.frame.val]? = some f) (hs : f.scope = node.scope)
    (ht : node.term = .Given x) (hty : Typed p node) {a : Reading} {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨f', definition, parameter, hf', hd, hx, hr⟩ := hr
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨d, hsc, hdd⟩ := Stability.parameter_site hp hn hf hs (.inr ht) hd
  obtain ⟨scope, parameter', hscope, hpar, hsub⟩ := hty
  obtain rfl : scope = .Definition d := by
    unfold scopeAt at hsc
    rw [hs, hscope] at hsc
    exact Option.some.inj hsc
  obtain rfl := Option.some.inj ((scopeParameter_definition hdd hpar).symm.trans hx)
  obtain ⟨b, hb, hbf⟩ := origin_fits hsub.2 ho
  refine AllOwned.lead ?_ (.fits hbf)
  obtain ⟨m, hm, hmo⟩ := origin_measure hb
  obtain ⟨-, -, hpt, -⟩ := premises_definition hp hdd
  obtain ⟨-, -, howner, -⟩ := hpt parameter' (List.mem_of_getElem? hx)
  obtain ⟨e, he, -, hspell⟩ := (howner m hm).1 b hmo
  have measure : ∀ g, GivenMeasure p answer.frames.val (analysisAt answer.entries.val) place
      (offsetOf request.instant) m.family parameter'.owner g a reads →
      AllOwned p answer place.frame b v := by
    intro g hg
    rw [he] at hg
    unfold GivenMeasure at hg
    simp only at hg
    split at hg
    · rename_i hnone
      rw [hg.1] at hv
      exact absurd hv (no_instance h hspell hnone)
    · rename_i w hw
      obtain ⟨d', -, hg⟩ := hg
      simp only [headed, Prod.mk.injEq] at hg
      rw [hg.1, Explanation.dependent_outcome] at hv
      obtain ⟨scale, hscale⟩ := scaled_value hv
      exact givenOut_owned hscale rfl (owner_path h hspell hw)
  split at hr
  · rename_i rows hg
    obtain ⟨-, d', is, hrow, -⟩ := hr
    exfalso
    unfold rowDefinition at hrow
    unfold measureOf at hm
    split at hrow
    · rename_i hb'; rw [hb'] at hm; cases hm
    · rename_i hb'; rw [hb'] at hm; cases hm
    · cases hrow
  · rename_i g hg hnr
    rw [hm] at hr
    exact measure g hr
  · obtain ⟨-, hr⟩ := hr
    split at hr
    · rw [hr] at hv; cases hv
    · rw [hr] at hv
      cases hv
      exact .list (by simp)

/-! ## Fresh measures -/

/-- 7.11: a measure literal. -/
theorem quantity_owned (h : AnswerOf p limits request answer) {place : Place} {node : Node}
    {q : Quantity} (ht : node.term = .Quantity q) (hty : Typed p node) {a : Reading}
    {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨m, ⟨-, hb⟩, -, -, -, horigin⟩ := hty
  rw [hb] at ho
  simp only [originOf, Option.some.injEq] at ho
  rw [ho] at horigin
  simp only [Rule, QuantityRule] at hr
  cases hqo : q.owner with
  | none => rw [hqo] at horigin; rcases horigin with h' | h' <;> cases h'
  | some e =>
    rw [hqo] at horigin hr
    obtain ⟨path', hpath, hspell⟩ := horigin
    cases hpath
    simp only at hr
    split at hr
    · rename_i hnone
      rw [hr.1] at hv
      exact absurd hv (no_instance h hspell hnone)
    · rename_i w hw
      obtain ⟨d, -, hr⟩ := hr
      simp only [headed, Prod.mk.injEq] at hr
      rw [hr.1, Explanation.dependent_outcome] at hv
      obtain ⟨scale, hscale⟩ := scaled_value hv
      obtain ⟨n, rfl⟩ := inUnit_value hscale
      exact .measure (owner_path h hspell hw)

theorem measured_value {F : Usize} {owner : Option Usize} {o : Out}
    (h : measured F owner o = .value v) : ∃ q, v = .measure q F owner := by
  unfold measured at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h
  · cases h

theorem forall₂_at {β γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') {j : Nat} {b : γ} (hj : l'[j]? = some b) :
    ∃ a, l[j]? = some a ∧ R a b := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have hl := h.length_eq
  refine ⟨l[j], List.getElem?_eq_getElem (by omega), ?_⟩
  exact h.get (i := j) (by omega) hlt

/-- 7.11: a primitive whose result is a measure. -/
theorem sized_owned (h : AnswerOf p limits request answer) {place : Place} {node : Node}
    {op : Operator} {es : alloc.vec.Vec Usize} {sizing : Sizing}
    (ht : node.term = .Sized op es sizing) (hty : Typed p node) {a : Reading}
    {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨m, ⟨-, hb⟩, hty⟩ := hty
  rw [hb] at ho
  simp only [originOf, Option.some.injEq] at ho
  simp only [Rule, SizedRule] at hr
  cases sizing with
  | Keep j =>
    simp only [Prod.mk.injEq] at hr hty
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨-, ⟨e, hej, n, b, hn, ⟨-, hnb⟩, hfits⟩, -⟩ := hty
    obtain ⟨vs, hvs, hout, hall⟩ := strict_value hv
    simp only [applySized] at hout
    split at hout
    · rename_i q F own hj
      obtain ⟨q', rfl⟩ := measured_value hout
      obtain ⟨pl, hpl, hplv⟩ := forall₂_at hvs hj
      rw [List.getElem?_map, hej] at hpl
      cases hpl
      have hmem : (⟨place.frame, e⟩ : Place) ∈ es.val.map (⟨place.frame, ·⟩) :=
        List.mem_map.mpr ⟨e, List.mem_of_getElem? hej, rfl⟩
      have hown := hreads.same (hall _ hmem) hplv hn (T := .Measure m) (path := path)
        (by rw [hnb]; exact .measure hfits) (by simp [originOf, ho])
      obtain ⟨w, rfl, hw⟩ := hown.owns own .measure
      exact .measure hw
    · cases hout
  | Fresh family owner =>
    obtain ⟨-, hmade⟩ := hty
    have horigin : OriginOf p owner m.owned := by
      have fresh : FreshTyped p op es.val owner m → OriginOf p owner m.owned := by
        rintro (⟨hs, -⟩ | ⟨-, -, h'⟩)
        · rw [ho] at hs; cases hs
        · exact h'
      cases op
      case SpanDuration => exact hmade.2.2
      case SpanCalendar => exact hmade.2.2
      all_goals exact fresh hmade
    rw [ho] at horigin
    cases owner with
    | none => rcases horigin with h' | h' <;> cases h'
    | some e =>
      obtain ⟨path', hpath, hspell⟩ := horigin
      cases hpath
      simp only at hr
      split at hr
      · rename_i hnone
        rw [hr.1] at hv
        exact absurd hv (no_instance h hspell hnone)
      · rename_i w hw
        simp only [headed, Prod.mk.injEq] at hr
        rw [hr.1, Explanation.dependent_outcome] at hv
        obtain ⟨vs, -, hout, -⟩ := strict_value hv
        obtain ⟨q, rfl⟩ := measured_value hout
        exact .measure (owner_path h hspell hw)

end

end Lemma.Proofs
