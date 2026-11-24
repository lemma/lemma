import Proofs.Dimensions
import Proofs.OwnersOperators

/-! The owners of the measures of an answer (`CORE.md` 12, theorem 1). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Specification

section

variable {p : Program} {request : Request} {limits : planning.Limits} {answer : Answer}
  {path : Path} {v : Val}

/-! ## Every rule -/

theorem kind_measure {T : Ty} {k : Specification.Kind} (h : kindOfType T = some k)
    (ho : originOf T.base = some (.By path)) : False := origin_kind h ho

/-- The value of an entry is owned by the instance of the path of its type, when the values that it
reads are. -/
theorem rule_owned (h : AnswerOf p limits request answer) (hp : ∀ site, failing p site = none)
    {m : Nat} {e : Entry} (he : answer.entries.val[m]? = some e) (hm : OwnedBefore p answer m)
    (hv : out e.analysis.outcome = .value v) : PlaceOwned p answer e.place v := by
  intro node path hn ho
  obtain ⟨node', f, hn', hf, hs, reads, hre, hr⟩ := h.isAnswer.ruled e (List.mem_of_getElem? he)
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨scope, hok⟩ := h.framesOk.each _ _ hf
  obtain ⟨-, -, -, hty⟩ := premises_term hp hn
  have hv : (reading e.analysis).outcome = .value v := hv
  have hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads := by
    intro x hx w hw
    obtain ⟨j, e₁, hj, he₁, hpl⟩ := Stability.read_before h.isAnswer he hre hx
    rw [← hpl] at hw ⊢
    rw [Explanation.analysisAt_entry h.isAnswer.once (List.mem_of_getElem? he₁)] at hw
    exact hm j e₁ hj he₁ w hw
  cases ht : node'.term with
  | Parameter x => exact parameter_owned h hp hn hf hs ht hty hr hreads hv ho
  | Read l => exact read_owned hp hf hok hs ht hty hr hreads hv ho
  | Given x => exact given_owned h hp hn hf hs ht hty hr hv ho
  | Binder k => exact binder_owned h hp he hm hf hs ht hty hr hreads hv ho
  | Implicit g =>
    simp only [Typed, ht] at hty
    obtain ⟨i, hi, hsub⟩ := hty
    obtain ⟨-, -, hfree, -⟩ := premises_implicit hp hi
    obtain ⟨c, hc, -⟩ := origin_fits hsub.2 ho
    exact absurd hc (origin_free hfree)
  | Project a label ds => exact project_owned h hp ht hty hr hreads hv ho
  | Apply application =>
    simp only [Typed, ht] at hty
    obtain ⟨⟨-, ds, hb, -⟩, -⟩ := hty
    rw [hb] at ho
    simp [originOf] at ho
  | Primitive op es => exact primitive_owned h ht hty hr hreads hv ho
  | Choose d bs =>
    rw [ht] at hr
    simp only [Typed, ht] at hty
    obtain ⟨ha, rfl⟩ := hr
    rw [ha] at hv
    obtain ⟨pl, b, hmem, hplv, hcase⟩ := choose_value (w := true) hv
    rcases hcase with hd | ⟨c, hc⟩
    · cases hd
      exact (hreads _ hmem v hplv).fits hty.1 ho
    · rw [List.mem_reverse] at hc
      obtain ⟨br, hbr, hcb⟩ := List.mem_map.mp hc
      cases hcb
      exact (hreads _ hmem v hplv).fits (hty.2 br hbr).2 ho
  | Veto k n =>
    rw [ht] at hr
    rw [hr.1] at hv
    cases k <;> simp [veto, fixed] at hv
  | List es =>
    rw [ht] at hr
    simp only [Typed, ht] at hty
    rw [hr.1] at hv
    cases hv
    refine .list fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨n, hna, hfit⟩ := hty.2.2 a ha
    intro n' hn'
    obtain rfl := Option.some.inj (hna.symm.trans hn')
    obtain ⟨c, hc, hcf⟩ := origin_fits hfit.2.2 ho
    exact ⟨c, hc, .fits hcf⟩
  | Each each => exact each_owned h hp hn hf hs ht hr hreads hv ho
  | End last list => exact end_owned h ht hty hr hreads hv ho
  | Own =>
    simp only [Typed, ht] at hty
    obtain ⟨d, -, -, ds, hb, -⟩ := hty
    rw [hb] at ho
    simp [originOf] at ho
  | Quantity q => exact quantity_owned h ht hty hr hv ho
  | Sized op es sizing => exact sized_owned h ht hty hr hreads hv ho
  | Boolean b => simp only [Typed, ht] at hty; exact (kind_measure hty ho).elim
  | Number q => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Ratio q => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Junction β es => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Probe a => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Magnitude q => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Text t => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Date d => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Time t => simp only [Typed, ht] at hty; exact (kind_measure hty.1 ho).elim
  | Instant => simp only [Typed, ht] at hty; exact (kind_measure hty ho).elim

theorem AnswerOf.place_owned (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) (hv : out e.analysis.outcome = .value v) :
    PlaceOwned p answer e.place v := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
  clear he
  induction m using Nat.strong_induction_on generalizing e v with
  | _ m ih => exact rule_owned h h.premises hm (fun n e' hn he' w hw => ih n hn hw he') hv

theorem measure_origin {T : Ty} {m : MeasureType} (h : measureOf T = some m) :
    originOf T.base = some m.owned := by
  unfold measureOf at h
  unfold originOf
  split at h <;> rename_i hb
  · cases h; rw [hb]
  · cases h; rw [hb]
  · cases h

/-! ## Values of an origin -/

/-- 12, theorem 1: a value of origin `one(π)`, and a range of such values, is owned by the instance
of `π`. -/
theorem AnswerOf.owned_by (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) (hp : m.owned = .By path)
    (hv : out e.analysis.outcome = .value v) {owner : Option Usize} (ho : HasOwner v owner) :
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w :=
  (h.place_owned he hv node path hn (by rw [measure_origin hm, hp])).owns owner ho

/-- The same of the ready elements of a list. -/
theorem AnswerOf.element_owned_by (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) (hp : m.owned = .By path)
    {es : List Thunk} (hv : out e.analysis.outcome = .value (.list es)) (hx : .ready v ∈ es)
    {owner : Option Usize} (ho : HasOwner v owner) :
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w :=
  (h.place_owned he hv node path hn (by rw [measure_origin hm, hp])).elements es rfl _ hx owner ho

/-- The same of the elements of a list that are places. -/
theorem AnswerOf.place_element_owned_by (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) (hp : m.owned = .By path)
    {es : List Thunk} (hv : out e.analysis.outcome = .value (.list es)) {x : Entry}
    (hx : x ∈ answer.entries.val) (hxe : .place x.place ∈ es)
    (hxv : out x.analysis.outcome = .value v) {owner : Option Usize} (ho : HasOwner v owner) :
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w := by
  obtain ⟨n, -, hxn, -⟩ := h.isAnswer.ruled x hx
  obtain ⟨path', hp', hl⟩ := (h.place_owned he hv node path hn
    (by rw [measure_origin hm, hp])).elements es rfl _ hxe n hxn
  obtain ⟨w, hw, hpw⟩ := (h.place_owned hx hxv n path' hxn hp').owns owner ho
  exact ⟨w, hw, hl w hpw⟩

theorem ItemIs.unowned {frames : List Frame} {i : Nat} {x : Item} {T : Base}
    (h : ItemIs p frames i x T) (hT : originOf T = some .None) {owner : Option Usize}
    (ho : HasOwner (item x) owner) : owner = none := by
  have ends : ∀ {y : End} {E : EndType}, ItemIs p frames i (endItem y) (endBase E) →
      originOf (endBase E) = some .None → ∀ o, HasOwner (endVal y) o → o = none := by
    intro y E hy hE o ho
    cases y with
    | Measure u =>
      cases E with
      | Measure m =>
        cases hy with
        | measure _ _ h3 =>
          cases ho
          simp only [endBase, originOf, Option.some.injEq] at hE
          exact h3.none hE
      | _ => cases hy
    | _ => cases ho
  cases h with
  | measure _ _ h3 =>
    cases ho
    simp only [originOf, Option.some.injEq] at hT
    exact h3.none hT
  | @range r E h1 h2 =>
    have hE : originOf (endBase E) = some .None := by
      cases E <;> simp [endBase, originOf] at hT ⊢
      exact hT
    cases ho with
    | lower ho => exact ends h1 hE _ ho
    | upper ho => exact ends h2 hE _ ho
  | _ => cases ho

/-- 12, theorem 1: a value of origin `·`, or a range of such values, has no owner. -/
theorem AnswerOf.unowned (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) (hp : m.owned = .None)
    (hv : out e.analysis.outcome = .value v) {owner : Option Usize} (ho : HasOwner v owner) :
    owner = none := by
  have ht := h.typed he node hn
  have hT := measure_origin hm
  rw [hp] at hT
  cases hx : e.analysis.outcome with
  | Veto r => rw [hx] at hv; simp [out] at hv
  | Value w =>
    rw [hx] at hv
    simp only [out, Out.value.injEq] at hv
    subst hv
    cases ht w hx with
    | item _ hi => exact hi.unowned hT ho
    | list => cases ho

/-- The same of the ready elements of a list. -/
theorem AnswerOf.element_unowned (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) (hp : m.owned = .None) {es : List Thunk}
    (hv : out e.analysis.outcome = .value (.list es)) (hmem : .ready v ∈ es)
    {owner : Option Usize} (ho : HasOwner v owner) : owner = none := by
  have ht := h.typed he node hn
  have hT := measure_origin hm
  rw [hp] at hT
  cases hx : e.analysis.outcome with
  | Veto r => rw [hx] at hv; simp [out] at hv
  | Value w =>
    rw [hx] at hv
    simp only [out, Out.value.injEq] at hv
    cases ht w hx with
    | item _ hi => exact absurd hv (item_not_list _ es)
    | list _ _ hes =>
      simp only [val, Val.list.injEq] at hv
      subst hv
      obtain ⟨el, hel, hele⟩ := List.mem_map.mp hmem
      have hi := hes el hel
      cases hi with
      | ready hi =>
        simp only [element, Thunk.ready.injEq] at hele
        subst hele
        exact hi.unowned hT ho
      | place => simp [element] at hele

/-! ## What an owner declares -/

theorem ItemIs.owner_declares {frames : List Frame} {i : Nat} {x : Item} {T : Ty} {m : MeasureType}
    (h : ItemIs p frames i x T.base) (hm : measureOf T = some m) {w : Usize}
    (ho : HasOwner (item x) (some w)) : ∃ f d, frames[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ Declares p m d := by
  rw [← baseMeasure_base] at hm
  generalize T.base = B at h hm
  have ends : ∀ {y : End}, ItemIs p frames i (endItem y) (.Measure m) →
      HasOwner (endVal y) (some w) → ∃ f d, frames[w.val]? = some f ∧
        scopeAt p f = some (.Definition d) ∧ Declares p m d := by
    intro y hy ho
    obtain ⟨v, rfl, -, -, h3⟩ := hy.end_measure
    generalize hw : some w = o at ho
    cases ho
    rw [← hw] at h3
    exact h3.declares
  cases h with
  | measure _ _ h3 =>
    cases hm
    generalize hw : some w = o at ho
    cases ho
    rw [← hw] at h3
    exact h3.declares
  | @range r E h1 h2 =>
    cases E <;> simp [baseMeasure] at hm
    subst hm
    cases ho with
    | lower ho => exact ends h1 ho
    | upper ho => exact ends h2 ho
  | _ => cases ho

/-- 12, theorem 1 (7.13): the owner of a measure, of an end of a range of measures, or of a ready
element of a list of either, is the instance frame of a definition that is an owner of the family
and declares every dynamic unit of the type of the term. -/
theorem AnswerOf.owner_declares (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) (hv : out e.analysis.outcome = .value v)
    {w : Usize} (ho : HasOwner v (some w) ∨
      ∃ es x, v = .list es ∧ .ready x ∈ es ∧ HasOwner x (some w)) :
    ∃ f d, answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      IsOwner p m.family d ∧ ∀ u ∈ m.units.val, IsDeclared p m.family u d := by
  have ht := h.typed he node hn
  cases hx : e.analysis.outcome with
  | Veto r => rw [hx] at hv; simp [out] at hv
  | Value y =>
    rw [hx] at hv
    simp only [out, Out.value.injEq] at hv
    cases ht y hx with
    | item _ hi =>
      rcases ho with ho | ⟨es, x, hes, -⟩
      · rw [← hv] at ho
        exact hi.owner_declares hm ho
      · exact absurd (hv.trans hes) (item_not_list _ es)
    | list _ _ hels =>
      rcases ho with ho | ⟨es, x, hes, hmem, ho⟩
      · rw [← hv] at ho
        cases ho
      · rw [← hv] at hes
        simp only [val, Val.list.injEq] at hes
        subst hes
        obtain ⟨el, hel, hele⟩ := List.mem_map.mp hmem
        cases hels el hel with
        | ready hi =>
          simp only [element, Thunk.ready.injEq] at hele
          subst hele
          exact hi.owner_declares hm ho
        | place => simp [element] at hele

/-- The same of the elements of a list that are places. -/
theorem AnswerOf.place_element_owner_declares (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : measureOf node.ty = some m) {es : List Thunk}
    (hv : out e.analysis.outcome = .value (.list es)) {x : Entry} (hx : x ∈ answer.entries.val)
    (hxe : .place x.place ∈ es) (hxv : out x.analysis.outcome = .value v) {w : Usize}
    (ho : HasOwner v (some w)) :
    ∃ f d, answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      IsOwner p m.family d ∧ ∀ u ∈ m.units.val, IsDeclared p m.family u d := by
  have ht := h.typed he node hn
  cases hy : e.analysis.outcome with
  | Veto r => rw [hy] at hv; simp [out] at hv
  | Value y =>
    rw [hy] at hv
    simp only [out, Out.value.injEq] at hv
    cases ht y hy with
    | item _ hi => exact absurd hv (item_not_list _ es)
    | list _ _ hels =>
      simp only [val, Val.list.injEq] at hv
      subst hv
      obtain ⟨el, hel, hele⟩ := List.mem_map.mp hxe
      cases hels el hel with
      | ready => simp [element] at hele
      | place hp =>
        simp only [element, Thunk.place.injEq] at hele
        subst hele
        obtain ⟨n, hxn, hl, hb⟩ := hp.typed
        cases hz : x.analysis.outcome with
        | Veto r => rw [hz] at hxv; simp [out] at hxv
        | Value z =>
          rw [hz] at hxv
          simp only [out, Out.value.injEq] at hxv
          subst hxv
          cases h.typed hx n hxn z hz with
          | item _ hi =>
            refine (hi.within (i' := 0) hb (.inl fun d hd => ?_)).owner_declares hm ho
            rw [← baseMeasure_base, hd] at hm
            simp [baseMeasure] at hm
          | list hne => exact absurd hl hne

/-! ## `keep` -/

theorem AnswerOf.kind_owner (h : AnswerOf p limits request answer) {x : Entry}
    (hx : x ∈ answer.entries.val) {q : ℚ} {F : Usize} {owner : Option Usize}
    (hv : out x.analysis.outcome = .value (.measure q F owner)) {k : Specification.Kind}
    (hk : HasKind p x.place.term k) : False := by
  obtain ⟨node, hn, hk⟩ := hk
  have hval : (analysisAt answer.entries.val x.place).outcome = .value (.measure q F owner) := by
    rw [Explanation.analysisAt_entry h.isAnswer.once hx]; exact hv
  obtain ⟨key, w, hwv, hw⟩ := h.value_typed hval hn
  cases hw with
  | item hl hi =>
    rw [kindOfType, ite_eq_left hl] at hk
    rename_i it
    cases it <;> simp [val, item, measureVal] at hwv
    generalize node.ty.base = B at hk hi
    cases hi with
    | measure => simp_all [baseKind]
  | list => simp [val] at hwv

/-- 12, theorem 1: a measure operand of a `keep` result has the owner of the result, or none. -/
theorem AnswerOf.keep_owner (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {op : Operator} {es : alloc.vec.Vec Usize} {j : Usize} (ht : node.term = .Sized op es (.Keep j))
    {q : ℚ} {F : Usize} {owner : Option Usize}
    (hv : out e.analysis.outcome = .value (.measure q F owner)) {x : Entry}
    (hx : x ∈ answer.entries.val) {a : Usize} (ha : a ∈ es.val)
    (hxp : x.place = ⟨e.place.frame, a⟩) {q' : ℚ} {F' : Usize} {owner' : Option Usize}
    (hxv : out x.analysis.outcome = .value (.measure q' F' owner')) :
    owner' = none ∨ owner' = owner := by
  obtain ⟨-, -, -, hty⟩ := premises_term h.premises hn
  simp only [Typed, ht] at hty
  obtain ⟨m, ⟨hl, hb⟩, hns, ⟨e₁, hj, n₁, b₁, hn₁, hb₁, hfit₁⟩, hcase⟩ := hty
  have hxa : x.place.term = a := by rw [hxp]
  have numeric : NumericTerm p a → False := by
    rintro (hk | hk)
    · exact h.kind_owner hx hxv (hxa ▸ hk)
    · exact h.kind_owner hx hxv (hxa ▸ hk)
  -- the type of the operand
  obtain ⟨n, b, hna, hnb, hob⟩ : ∃ n b, p.terms.val[a.val]? = some n ∧ IsMeasure n.ty b ∧
      (b.owned = .None ∨ OwnedFits b.owned m.owned) := by
    rcases hcase with ⟨-, -, hall⟩ | ⟨c, d, hes, ⟨hj0, -, hnum⟩ | ⟨hj1, -, hnum⟩⟩
    · obtain ⟨n, b, h1, h2, -, h3, -⟩ := hall a ha
      exact ⟨n, b, h1, h2, h3⟩
    · rw [hes] at ha hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [hj0] at hj
        cases hj
        exact ⟨n₁, b₁, hn₁, hb₁, .inr hfit₁.2⟩
      · exact (numeric hnum).elim
    · rw [hes] at ha hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (numeric hnum).elim
      · rw [hj1] at hj
        cases hj
        exact ⟨n₁, b₁, hn₁, hb₁, .inr hfit₁.2⟩
  have hxn : p.terms.val[x.place.term.val]? = some n := by rw [hxa]; exact hna
  have hbm : measureOf n.ty = some b := by simp [measureOf, hnb.2]
  have hmm : measureOf node.ty = some m := by simp [measureOf, hb]
  have unowned : b.owned = .None → owner' = none := fun hbo => h.unowned hx hxn hbm hbo hxv .measure
  rcases hob with hbo | hbo
  · exact .inl (unowned hbo)
  · cases hmo : m.owned with
    | None =>
      rw [hmo] at hbo
      refine .inl (unowned ?_)
      cases hbo' : b.owned <;> rw [hbo'] at hbo <;> cases hbo
    | Several => exact absurd hmo hns
    | By path =>
      rw [hmo] at hbo
      obtain ⟨path', hb', hf⟩ := owned_fits hbo rfl
      obtain ⟨w, rfl, hw⟩ := h.owned_by he hn hmm hmo hv .measure
      obtain ⟨w', rfl, hw'⟩ := h.owned_by hx hxn hbm hb' hxv .measure
      rw [hxp] at hw'
      exact .inr (by rw [PathAt.unique h.isAnswer (Leads.fits hf w' hw') hw])

/-! ## Scales -/

/-- The place is of the scale that a definition gives a dynamic unit of the family, in an instance
of that definition. -/
def ScaleIn (p : Program) (answer : Answer) (family : Usize) (units : List Usize) (pl : Place) :
    Prop :=
  ∃ f d u unit declarers, answer.frames.val[pl.frame.val]? = some f ∧
    scopeAt p f = some (.Definition d) ∧ u ∈ units ∧ unitOf p family u = some unit ∧
    unit.scale = .Dynamic declarers ∧ declarerOf declarers.val d = some pl.term

/-- The frame of an instance that is the value of a place. -/
theorem instance_at (h : AnswerOf p limits request answer) {pl : Place} {w : Usize}
    (hw : instanceOf (analysisAt answer.entries.val pl) = some w) :
    ∃ f d, answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) := by
  have hv := instanceOf_some hw
  obtain ⟨e, he, hp, -⟩ := analysisAt_value hv
  obtain ⟨n, -, hn, -⟩ := h.isAnswer.ruled e he
  rw [hp] at hn
  obtain ⟨key, u, hu, ht⟩ := h.value_typed hv hn
  cases ht with
  | item _ hi =>
    rename_i it _
    cases it <;> simp [val, item, measureVal] at hu
    subst hu
    generalize n.ty.base = B at hi
    cases hi with
    | instance' h1 h2 => exact ⟨_, _, h1, h2⟩
    | row h1 h2 => exact ⟨_, _, h1, h2⟩
  | list => simp [val] at hu

theorem owned_definition {w d : Usize} {f : Frame} {d' : Usize}
    (h : OwnedBy p answer.frames.val w d) (hf : answer.frames.val[w.val]? = some f)
    (hs : scopeAt p f = some (.Definition d')) : d' = d := by
  obtain ⟨f', s, hf', hs', hd⟩ := h
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  unfold scopeAt at hs
  obtain rfl := Option.some.inj (hs'.symm.trans hs)
  simpa [definitionOf] using hd

/-- The scales that are read for an owner are in it. -/
theorem scaled_in {α : Analyses} {d family w : Usize} {units : List Usize} {f : (Usize → ℚ) → Out}
    (ho : OwnedBy p answer.frames.val w d) (hw : ∃ f d, answer.frames.val[w.val]? = some f ∧
      scopeAt p f = some (.Definition d)) {x : Place × Bool}
    (hx : x ∈ (scaled p α d family units w f).2) :
    x.1.frame = w ∧ ScaleIn p answer family units x.1 := by
  have hm := (List.of_mem_zip hx).1
  unfold scalePlaces at hm
  obtain ⟨u, hu, hp⟩ := List.mem_filterMap.mp hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨unit, hunit, hp⟩ := hp
  split at hp
  · rename_i ds hds
    obtain ⟨t, ht, htp⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨g, d', hg, hgs⟩ := hw
    obtain rfl := owned_definition ho hg hgs
    have hmem : u ∈ units := by
      have key : ∀ (l acc : List Usize), u ∈ l.foldl (fun all u =>
          match unitOf p family u with
          | some unit => match unit.scale with
            | Scale.Dynamic _ => if u ∈ all then all else all ++ [u]
            | Scale.Literal _ => all
          | none => all) acc → u ∈ acc ∨ u ∈ l := by
        intro l
        induction l with
        | nil => intro acc h; exact .inl h
        | cons y l ih =>
          intro acc h
          rcases ih _ h with h | h
          · beta_reduce at h
            split at h
            · split at h
              · split_ifs at h
                · exact .inl h
                · rcases List.mem_append.mp h with h | h
                  · exact .inl h
                  · exact .inr (by simp [List.mem_singleton.mp h])
              · exact .inl h
            · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
      rcases key units [] hu with h | h
      · simp at h
      · exact h
    rw [← htp]
    exact ⟨rfl, g, d', u, unit, ds, hg, hgs, hmem, hunit, hds, ht⟩
  · simp at hp

/-- The entries that an entry reads are of the places that its rule reads. -/
theorem read_place {e : Entry} {reads : List (Place × Bool)}
    (hr : readPlaces answer.entries.val e.reads.val = reads.map fun r => (some r.1, r.2))
    {r : Read} (hm : r ∈ e.reads.val) {x : Entry}
    (hx : answer.entries.val[r.entry.val]? = some x) : ∃ y ∈ reads, y.1 = x.place := by
  have hp : (some x.place, r.demanded) ∈ readPlaces answer.entries.val e.reads.val :=
    List.mem_map.mpr ⟨r, hm, by rw [hx]; rfl⟩
  rw [hr] at hp
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hp
  exact ⟨y, hy, Option.some.inj (Prod.mk.inj hyx).1⟩

/-- 12, theorem 1: but for the owner, a measure literal reads scales only, in its owner, which is an
instance of a declarer of the unit. -/
theorem AnswerOf.quantity_scales (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {q : Quantity} (ht : node.term = .Quantity q) {r : Read} (hm : r ∈ e.reads.val) {x : Entry}
    (hx : answer.entries.val[r.entry.val]? = some x) : ∃ o, q.owner = some o ∧
      (x.place = ⟨e.place.frame, o⟩ ∨ (InstanceAt answer ⟨e.place.frame, o⟩ x.place.frame ∧
        ScaleIn p answer q.family [q.unit] x.place)) := by
  obtain ⟨node', f, hn', -, -, reads, hre, hr⟩ := h.isAnswer.ruled e he
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨y, hy, hyx⟩ := read_place hre hm hx
  rw [ht] at hr
  simp only [Rule, QuantityRule] at hr
  split at hr
  · rw [hr.2] at hy; simp at hy
  · rename_i o ho
    refine ⟨o, ho, ?_⟩
    rw [← hyx]
    split at hr
    · rw [hr.2] at hy
      exact .inl (by rw [List.mem_singleton.mp hy])
    · rename_i w hw
      obtain ⟨d, hd, hr⟩ := hr
      simp only [headed, Prod.mk.injEq] at hr
      rw [hr.2] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl rfl
      · obtain ⟨hfr, hsc⟩ := scaled_in hd (instance_at h hw) hy
        rw [hfr]
        exact .inr ⟨analysisAt_value (instanceOf_some hw), hsc⟩

/-- 12, theorem 1: but for the measure, a magnitude reads scales only, in the owner of the measure,
which is an instance of a declarer of the unit. -/
theorem AnswerOf.magnitude_scales (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : Magnitude} (ht : node.term = .Magnitude m) {r : Read} (hm : r ∈ e.reads.val) {x : Entry}
    (hx : answer.entries.val[r.entry.val]? = some x) : x.place = ⟨e.place.frame, m.measure⟩ ∨
      (ScaleIn p answer m.family [m.unit] x.place ∧ ∃ y ∈ answer.entries.val, ∃ q F,
        y.place = ⟨e.place.frame, m.measure⟩ ∧
        out y.analysis.outcome = .value (.measure q F (some x.place.frame))) := by
  obtain ⟨node', f, hn', -, -, reads, hre, hr⟩ := h.isAnswer.ruled e he
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨y, hy, hyx⟩ := read_place hre hm hx
  rw [ht] at hr
  simp only [Rule, MagnitudeRule] at hr
  rw [← hyx]
  split at hr
  · rename_i q F w hv
    obtain ⟨d, hd, hr⟩ := hr
    simp only [headed, Prod.mk.injEq] at hr
    rw [hr.2] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl rfl
    · obtain ⟨z, hz, hzp, hzv⟩ := analysisAt_value hv
      have hw : ∃ f d, answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) := by
        obtain ⟨n, -, hzn, -⟩ := h.isAnswer.ruled z hz
        rw [hzp] at hzn
        obtain ⟨key, u, hu, htu⟩ := h.value_typed hv hzn
        cases htu with
        | item _ hi =>
          rename_i it _
          cases it <;> simp [val, item, measureVal] at hu
          rename_i g
          generalize n.ty.base = B at hi
          cases hi with
          | @measure g T _ _ ho =>
            rw [hu.2.2] at ho
            exact ho.declares.imp fun f h => h.imp fun d h => ⟨h.1, h.2.1⟩
        | list => simp [val] at hu
      obtain ⟨hfr, hsc⟩ := scaled_in hd hw hy
      rw [hfr]
      exact .inr ⟨hsc, z, hz, q, F, hzp, hzv⟩
  · simp only [headed, Prod.mk.injEq] at hr
    rw [hr.2] at hy
    exact .inl (by rw [List.mem_singleton.mp hy])
  · rw [hr.2] at hy
    exact .inl (by rw [List.mem_singleton.mp hy])

/-- 12, theorem 1: but for the owner of its parameter, a request value reads scales only, in that
owner, which is an instance of a declarer of every unit whose scale is read. -/
theorem AnswerOf.given_scales (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {x : Usize} (ht : node.term = .Given x) {r : Read} (hm : r ∈ e.reads.val) {y : Entry}
    (hy : answer.entries.val[r.entry.val]? = some y) :
    ∃ frame definition parameter m g o, answer.frames.val[e.place.frame.val]? = some frame ∧
      definitionAt p answer.frames.val e.place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ provided request frame x = some g ∧
      measureOf parameter.declared = some m ∧ parameter.owner = some o ∧
      (y.place = ⟨e.place.frame, o⟩ ∨ (InstanceAt answer ⟨e.place.frame, o⟩ y.place.frame ∧
        ScaleIn p answer m.family (givenUnits g) y.place)) := by
  obtain ⟨node', f, hn', -, -, reads, hre, hr⟩ := h.isAnswer.ruled e he
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨z, hz, hzy⟩ := read_place hre hm hy
  rw [ht] at hr
  obtain ⟨frame, definition, parameter, hf, hd, hx, hr⟩ := hr
  split at hr
  · rw [hr.1] at hz; simp at hz
  · rename_i g _ hg
    split at hr
    · rename_i m hmo
      unfold GivenMeasure at hr
      split at hr
      · rw [hr.2] at hz; simp at hz
      · rename_i o ho
        refine ⟨frame, definition, parameter, m, g, o, hf, hd, hx, hg, hmo, ho, ?_⟩
        rw [← hzy]
        simp only at hr
        split at hr
        · rw [hr.2] at hz
          exact .inl (by rw [List.mem_singleton.mp hz])
        · rename_i w hw
          obtain ⟨d, hd, hr⟩ := hr
          simp only [headed, Prod.mk.injEq] at hr
          rw [hr.2] at hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact .inl rfl
          · obtain ⟨hfr, hsc⟩ := scaled_in hd (instance_at h hw) hz
            rw [hfr]
            exact .inr ⟨analysisAt_value (instanceOf_some hw), hsc⟩
    · rw [hr.2] at hz; simp at hz
  · rw [hr.1] at hz; simp at hz

/-- 12, theorem 1: a magnitude of a measure in a dynamic unit finds its scale: the measure has an
owner, an instance of a declarer of the unit, and the scale is read in it. -/
theorem AnswerOf.magnitude_found (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : Magnitude} (ht : node.term = .Magnitude m) {unit : programs.Unit}
    {declarers : alloc.vec.Vec Declarer} (hu : unitOf p m.family m.unit = some unit)
    (hds : unit.scale = .Dynamic declarers) {y : Entry} (hy : y ∈ answer.entries.val)
    (hyp : y.place = ⟨e.place.frame, m.measure⟩) {q : ℚ} {F : Usize} {owner : Option Usize}
    (hv : out y.analysis.outcome = .value (.measure q F owner)) :
    ∃ w f d t, owner = some w ∧ answer.frames.val[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ declarerOf declarers.val d = some t ∧
      ∃ r ∈ e.reads.val, ∃ x, answer.entries.val[r.entry.val]? = some x ∧ x.place = ⟨w, t⟩ := by
  have hp := h.premises
  obtain ⟨-, -, -, hty⟩ := premises_term hp hn
  simp only [Typed, ht] at hty
  obtain ⟨-, n, b, hnb, hb, hfam, hunit, -, hby⟩ := hty
  have hyn : p.terms.val[y.place.term.val]? = some n := by rw [hyp]; exact hnb
  have hval : (analysisAt answer.entries.val ⟨e.place.frame, m.measure⟩).outcome =
      .value (.measure q F owner) := by
    rw [← hyp, Explanation.analysisAt_entry h.isAnswer.once hy]; exact hv
  have hby : IsBy b.owned := by
    rcases hby with hby | ⟨unit', q', h1, h2⟩
    · exact hby
    · rw [hfam, hu] at h1
      cases h1
      rw [hds] at h2
      cases h2
  obtain ⟨path, hpath⟩ := hby
  -- the owner
  obtain ⟨w, f, d, rfl, hf, hs, hd⟩ : ∃ w f d, owner = some w ∧
      answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      d ∈ path.definitions.val := by
    obtain ⟨key, u, hu', htu⟩ := h.value_typed hval hnb
    cases htu with
    | item _ hi =>
      rename_i it _
      rw [hb.2] at hi
      cases it <;> simp [val, item, measureVal] at hu'
      cases hi with
      | measure _ _ ho =>
        rw [hu'.2.2] at ho
        obtain ⟨w, f, d, h1, h2, h3, -, h4⟩ := ho.by' hpath
        exact ⟨w, f, d, h1, h2, h3, h4⟩
    | list => simp [val] at hu'
  -- its definition gives the scale
  obtain ⟨t, hdt⟩ : ∃ t, declarerOf declarers.val d = some t := by
    obtain ⟨-, -, hwf, -⟩ := premises_term hp hnb
    unfold WellFormedType at hwf
    rw [hb.2] at hwf
    obtain ⟨-, -, hwf⟩ := hwf
    unfold OwnedIn at hwf
    rw [hpath] at hwf
    obtain ⟨-, -, hdecl⟩ := hwf
    obtain ⟨-, -, hdecl⟩ := hdecl d hd
    obtain ⟨unit', h1, h2⟩ := hdecl m.unit hunit
    rw [hfam, hu] at h1
    cases h1
    exact Option.ne_none_iff_exists'.mp (h2 declarers hds)
  refine ⟨w, f, d, t, rfl, hf, hs, hdt, ?_⟩
  obtain ⟨node', f', hn', -, -, reads, hre, hr⟩ := h.isAnswer.ruled e he
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  rw [ht] at hr
  simp only [Rule, MagnitudeRule] at hr
  rw [hval] at hr
  obtain ⟨d', hd', hr⟩ := hr
  obtain rfl := owned_definition hd' hf hs
  simp only [headed, Prod.mk.injEq] at hr
  have hmem : ((⟨w, t⟩ : Place), true) ∈ reads := by
    rw [hr.2]
    refine List.mem_cons_of_mem _ ?_
    have hunits : dynamicUnits p m.family [m.unit] = [m.unit] := by
      simp [dynamicUnits, hu, hds]
    simp only [scaled, hunits]
    have hplaces : scalePlaces p d m.family [m.unit] w = [⟨w, t⟩] := by
      simp [scalePlaces, hu, hds, hdt]
    rw [hplaces]
    simp only [primitiveReads, walkReads, List.map_cons, List.map_nil]
    unfold readUntil
    split_ifs <;> simp [readUntil, demandUntil]
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨r, x, hrk, hx, hxp⟩ := Constancy.read_at hre hk
  exact ⟨r, List.mem_of_getElem? hrk, x, hx, hxp⟩

end

end Lemma.Proofs
