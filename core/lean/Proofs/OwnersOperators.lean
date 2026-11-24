import Proofs.OwnersLists

/-! The owners of the values of primitives and list operators (`CORE.md` 12, theorem 1). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Specification

section

variable {p : Program} {request : Request} {limits : planning.Limits} {answer : Answer}
  {path : Path} {v : Val}

/-! ## Primitives -/

theorem forall₂_one {β γ : Type} {R : β → γ → Prop} {a : β} {l : List γ}
    (h : List.Forall₂ R [a] l) : ∃ x, l = [x] ∧ R a x := by
  cases h with
  | cons h1 h2 =>
    cases h2
    exact ⟨_, rfl, h1⟩

theorem forall₂_two {β γ : Type} {R : β → γ → Prop} {a b : β} {l : List γ}
    (h : List.Forall₂ R [a, b] l) : ∃ x y, l = [x, y] ∧ R a x ∧ R b y := by
  cases h with
  | cons h1 h2 =>
    obtain ⟨y, rfl, h3⟩ := forall₂_one h2
    exact ⟨_, _, rfl, h1, h3⟩

theorem endVal_not_list (e : End) (es : List Thunk) : endVal e ≠ .list es := by
  cases e <;> simp [endVal, measureVal]

theorem value_ends {frames : List Frame} {key : Key} {w : Value} {T : Ty} {x : EndType}
    (h : ValueIs p frames key w T) (hr : IsRange T x) :
    ∃ a b, val w = .range (endVal a) (endVal b) := by
  cases h with
  | item hl hi =>
    rw [hr.2] at hi
    cases hi with
    | range => exact ⟨_, _, rfl⟩
    | _ => simp_all [baseKind]
  | list h => exact absurd hr.1 h

theorem range_value (a b : Val) : applyBases .Range [a, b] = match compareVals a b with
    | none => .veto (.computation .NoOrdering)
    | some .gt => .value (.range b a)
    | some _ => .value (.range a b) := by
  have h : approximates .Range [a, b] = none := by cases a <;> cases b <;> rfl
  unfold applyBases apply
  rw [ite_eq_left (by simp), h, applyDates_range]
  rfl

theorem basesOut_of {op : Operator} {vs : List Val} {o : Out} (h1 : op ≠ .Range)
    (h2 : op ≠ .Member) (h : (approximates op (vs.map Specification.base)).or
      ((applyDates op (vs.map Specification.base)).or (applyPlain op (vs.map Specification.base))) = some o) :
    applyBases op vs = o := by
  unfold applyBases apply
  rw [ite_eq_right (by simp [h1, h2]), h]
  rfl

theorem append_value (a b : List Thunk) :
    applyBases .Append [.list a, .list b] = .value (.list (a ++ b)) :=
  basesOut_of (by simp) (by simp) rfl

theorem top_value {es : List Thunk} {x : Val} (h : applyBases .Top [.list es, x] = .value v) :
    ∃ n, v = .list (es.take n) := by
  have key : ∀ q, applyBases .Top [.list es, x] = top es q → ∃ n, v = .list (es.take n) := by
    intro q hq
    rw [hq] at h
    unfold top at h
    split_ifs at h
    cases h
    exact ⟨_, rfl⟩
  have veto : applyBases .Top [.list es, x] = .veto (.missing ∅) → ∃ n, v = .list (es.take n) := by
    intro hq
    rw [hq] at h
    cases h
  cases x with
  | number q => exact key q (basesOut_of (by simp) (by simp) rfl)
  | measure q F o => exact key q (basesOut_of (by simp) (by simp) rfl)
  | _ => exact veto (by unfold applyBases; rw [ite_eq_right (by simp)]; rfl)

theorem lower_value (a b : Val) : applyBases .Lower [.range a b] = .value a :=
  basesOut_of (by simp) (by simp) rfl

theorem upper_value (a b : Val) : applyBases .Upper [.range a b] = .value b :=
  basesOut_of (by simp) (by simp) rfl

theorem Owns.range {φ : Usize} {a b : Val} (ha : Owns p answer φ path a)
    (hb : Owns p answer φ path b) : Owns p answer φ path (.range a b) := by
  intro o ho
  cases ho with
  | lower ho => exact ha o ho
  | upper ho => exact hb o ho

theorem origin_end {x : EndType} (h : originOf (endBase x) = some (.By path)) :
    originOf (.Range x) = some (.By path) := by
  cases x <;> simp [endBase, originOf] at h ⊢
  exact h

theorem end_origin {x : EndType} (h : originOf (.Range x) = some (.By path)) :
    originOf (endBase x) = some (.By path) := by
  cases x <;> simp [endBase, originOf] at h ⊢
  exact h

/-- 7.4, 7.10, 7.12: a primitive. -/
theorem primitive_owned (h : AnswerOf p limits request answer) {place : Place} {node : Node}
    {op : Operator} {es : alloc.vec.Vec Usize} (ht : node.term = .Primitive op es)
    (hty : Typed p node) {a : Reading} {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨vs, hvs, hout, hall⟩ := strict_value hv
  have hread : ∀ e ∈ es.val, ((⟨place.frame, e⟩ : Place), true) ∈ primitiveReads
      (analysisAt answer.entries.val) (es.val.map (⟨place.frame, ·⟩)) :=
    fun e he => hall _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  have plain : (∃ ks k, List.Forall₂ (HasKind p) es.val ks ∧ Row op ks k ∧
      kindOfType node.ty = some k) ∨ MeasuresTyped p op es.val node.ty → False := by
    rintro (⟨ks, k, -, -, hk⟩ | ⟨-, hk, -⟩ | ⟨-, hk, -⟩)
    all_goals exact origin_kind hk ho
  have calendar : CalendarTyped p es.val node.ty → False := by
    rintro ⟨e, -, -, hr⟩
    rw [hr.2] at ho
    simp [originOf] at ho
  cases op
  case Append =>
    obtain ⟨a, b, n, m, hes, hn, hm, -, hnl, hml, hnf, hmf, -⟩ := hty
    rw [hes] at hvs
    obtain ⟨x, y, rfl, hx, hy⟩ := forall₂_two (by simpa using hvs)
    obtain ⟨key, w, rfl, hw⟩ := h.value_typed hx hn
    obtain ⟨key', w', rfl, hw'⟩ := h.value_typed hy hm
    obtain ⟨xs, hxs⟩ := value_list hw hnl
    obtain ⟨ys, hys⟩ := value_list hw' hml
    rw [hxs] at hx hout
    rw [hys] at hy hout
    rw [append_value] at hout
    cases hout
    have h1 := hreads.same (hread a (by rw [hes]; simp)) hx hn hnf ho
    have h2 := hreads.same (hread b (by rw [hes]; simp)) hy hm hmf ho
    refine .list fun t ht => ?_
    rcases List.mem_append.mp ht with ht | ht
    · exact h1.elements _ rfl t ht
    · exact h2.elements _ rfl t ht
  case Top =>
    obtain ⟨a, b, hes, hl, ⟨n, hn, hnf⟩, -⟩ := hty
    rw [hes] at hvs
    obtain ⟨x, y, rfl, hx, hy⟩ := forall₂_two (by simpa using hvs)
    obtain ⟨key, w, rfl, hw⟩ := h.value_typed hx hn
    obtain ⟨xs, hxs⟩ := value_list hw (fun e => hl ((listFits_none hnf.1).mp e))
    rw [hxs] at hx hout
    obtain ⟨i, rfl⟩ := top_value hout
    have h1 := hreads.same (hread a (by rw [hes]; simp)) hx hn hnf.2 ho
    exact .list fun t ht => h1.elements _ rfl t (List.mem_of_mem_take ht)
  case Range =>
    obtain ⟨a, b, x, hes, hrx, ⟨n, hn, hnf⟩, ⟨m, hm, hmf⟩⟩ := hty
    rw [hes] at hvs
    obtain ⟨u, w, rfl, hu, hw⟩ := forall₂_two (by simpa using hvs)
    rw [hrx.2] at ho
    have h1 := hreads.same (hread a (by rw [hes]; simp)) hu hn hnf.2 (end_origin ho)
    have h2 := hreads.same (hread b (by rw [hes]; simp)) hw hm hmf.2 (end_origin ho)
    rw [range_value] at hout
    split at hout
    · cases hout
    · cases hout; exact .item (h2.owns.range h1.owns) (by simp)
    · cases hout; exact .item (h1.owns.range h2.owns) (by simp)
  case Lower =>
    obtain ⟨e, hes, -, n, x, hn, hnx, hfit⟩ := hty
    rw [hes] at hvs
    obtain ⟨u, rfl, hu⟩ := forall₂_one (by simpa using hvs)
    obtain ⟨key, w, rfl, hw⟩ := h.value_typed hu hn
    obtain ⟨lo, hi, hr⟩ := value_ends hw hnx
    rw [hr] at hu hout
    rw [lower_value] at hout
    cases hout
    obtain ⟨c, hc, hcf⟩ := origin_fits hfit ho
    have h1 := hreads (⟨place.frame, e⟩, true) (hread e (by rw [hes]; simp)) _ hu n c hn
      (by rw [hnx.2]; exact origin_end hc)
    exact .item (Owns.lead (fun o hlo => h1.owns o (.lower hlo)) (.fits hcf)) (endVal_not_list lo)
  case Upper =>
    obtain ⟨e, hes, -, n, x, hn, hnx, hfit⟩ := hty
    rw [hes] at hvs
    obtain ⟨u, rfl, hu⟩ := forall₂_one (by simpa using hvs)
    obtain ⟨key, w, rfl, hw⟩ := h.value_typed hu hn
    obtain ⟨lo, hi, hr⟩ := value_ends hw hnx
    rw [hr] at hu hout
    rw [upper_value] at hout
    cases hout
    obtain ⟨c, hc, hcf⟩ := origin_fits hfit ho
    have h1 := hreads (⟨place.frame, e⟩, true) (hread e (by rw [hes]; simp)) _ hu n c hn
      (by rw [hnx.2]; exact origin_end hc)
    exact .item (Owns.lead (fun o hhi => h1.owns o (.upper hhi)) (.fits hcf)) (endVal_not_list hi)
  case Member => exact (origin_kind hty.1 ho).elim
  case ShiftDuration => exact (origin_kind hty.1 ho).elim
  case ShiftCalendar => exact (origin_kind hty.1 ho).elim
  case CalendarYear => exact (calendar hty).elim
  case CalendarMonth => exact (calendar hty).elim
  case CalendarWeek => exact (calendar hty).elim
  all_goals exact (plain hty).elim

/-! ## List operators -/

theorem mem_insertElement {descending : Bool} {x y : Val × Thunk} {l : List (Val × Thunk)}
    (h : y ∈ insertElement descending x l) : y = x ∨ y ∈ l := by
  induction l with
  | nil => simpa [insertElement] using h
  | cons z l ih =>
    have rest : y ∈ z :: insertElement descending x l → y = x ∨ y ∈ z :: l := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact .inr (by simp [h])
      · rcases ih h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    unfold insertElement at h
    generalize (if descending then Ordering.gt else .lt) = o at h
    split_ifs at h
    · simpa using h
    · exact rest h

theorem mem_sortElements {descending : Bool} {es : List Thunk} {keys : List Val} {x : Thunk}
    (h : x ∈ sortElements descending es keys) : x ∈ es := by
  have key : ∀ (l acc : List (Val × Thunk)) (y : Val × Thunk),
      y ∈ l.foldl (fun sorted x => insertElement descending x sorted) acc → y ∈ acc ∨ y ∈ l := by
    intro l
    induction l with
    | nil => intro acc y hy; exact .inl hy
    | cons z l ih =>
      intro acc y hy
      rcases ih _ y hy with hy | hy
      · rcases mem_insertElement hy with rfl | hy
        · exact .inr (by simp)
        · exact .inl hy
      · exact .inr (List.mem_cons_of_mem _ hy)
  unfold sortElements at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  rcases key _ _ y hy with hy | hy
  · simp at hy
  · exact (List.of_mem_zip hy).2

theorem mem_keepElements {es : List Thunk} {conditions : List Val} {x : Thunk}
    (h : x ∈ keepElements es conditions) : x ∈ es := by
  unfold keepElements at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (List.mem_filter.mp hy).1).2

/-- A frame of an element is of an element. -/
theorem elements_element {frames : List Frame} {ks : List Usize} {place : Place} {scope : Usize}
    {es : List Thunk} (h : AreElements frames ks place scope es) (hl : es.length ≤ Usize.max)
    {k : Usize} (hk : k ∈ ks) : ∃ j x, IsElement frames k place j scope x := by
  obtain ⟨i, hi, hki⟩ := List.getElem_of_mem hk
  have hlt : i < es.length := by rw [← h.1]; exact hi
  obtain ⟨j, rfl⟩ : ∃ j : Usize, j.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
  exact ⟨j, _, h.2 j k _ (by rw [List.getElem?_eq_getElem hi, hki]) (List.getElem?_eq_getElem hlt)⟩

/-- 7.10: a list operator. -/
theorem each_owned (h : AnswerOf p limits request answer)
    (hp : ∀ site, failing p site = none) {place : Place} {f : Frame} {node : Node} {each : Each}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : answer.frames.val[place.frame.val]? = some f) (hs : f.scope = node.scope)
    (ht : node.term = .Each each) {a : Reading} {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  obtain ⟨-, -, hwf, hty⟩ := premises_term hp hn
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨list, hlist, hll, -, -, hop⟩ := hty
  have hroot : RootWithin path.root f.variables.val.length := by
    rw [variables_count h hf, hs]
    exact origin_root hwf ho
  simp only [Rule, EachRule] at hr
  split at hr
  · rename_i es hes
    obtain ⟨ks, hks, ha, hre⟩ := hr
    rw [ha, Explanation.dependent_outcome] at hv
    obtain ⟨key, w, hwv, hw⟩ := h.value_typed hes hlist
    obtain ⟨xs, hxs⟩ := value_list hw hll
    rw [hwv] at hxs
    cases hxs
    have hmax : (xs.val.map element).length ≤ Usize.max := by
      rw [List.length_map]; exact xs.property
    -- paths of the frame of an element that are of the operator
    have inner : ∀ k ∈ ks, ∀ b : Path, PathFits b path →
        Leads p answer k b place.frame path := by
      intro k hk b hb
      obtain ⟨j, x, hel⟩ := elements_element hks hmax hk
      exact (Leads.fits hb).trans (Leads.root fun w hw => (element_root hel hf hroot w).mpr hw)
    have hlr : ((⟨place.frame, each.list⟩ : Place), true) ∈ reads := by rw [hre]; simp
    have sub : ∀ {T : Ty}, Specification.Subtype list.ty T → T = node.ty →
        ∀ x ∈ xs.val.map element, ElementOwns p answer place.frame path x := by
      intro T hsub hT x hx
      subst hT
      exact (hreads.same hlr hes hlist hsub.2 ho).elements _ rfl x hx
    have hbody : ∀ x ∈ (eachOf (analysisAt answer.entries.val) place.frame each.operator
        (xs.val.map element) ks each.body).2, x ∈ reads := by
      intro x hx; rw [hre]; exact List.mem_cons_of_mem _ hx
    cases hopt : each.operator
    case Map =>
      rw [hopt] at hv hop
      obtain ⟨bn, hbn, hfit, -⟩ := hop
      cases hv
      refine .list fun x hx => ?_
      obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpl
      intro n hn'
      obtain rfl := Option.some.inj (hbn.symm.trans hn')
      obtain ⟨c, hc, hcf⟩ := origin_fits hfit.2.2 ho
      exact ⟨c, hc, inner k hk c hcf⟩
    case Filter =>
      rw [hopt] at hv hop
      obtain ⟨vs, -, hout, -⟩ := strict_value hv
      cases hout
      exact .list fun x hx => sub hop.1 rfl x (mem_keepElements hx)
    case «Sort» d =>
      rw [hopt] at hv hop
      obtain ⟨vs, -, hout, -⟩ := strict_value hv
      unfold sortOut at hout
      split_ifs at hout
      cases hout
      exact .list fun x hx => sub hop.1 rfl x (mem_sortElements hx)
    case Find y =>
      rw [hopt] at hv hop hbody
      obtain ⟨⟨yn, hyn, hfit⟩, -⟩ := hop
      obtain ⟨pl, b, hmem, hplv, hd | ⟨c, hc⟩⟩ := choose_value (w := true) hv
      · cases hd
      · obtain ⟨k, hk, hkc⟩ := List.mem_map.mp hc
        cases hkc
        obtain ⟨b', hbf, hown⟩ := hreads.pass (hbody _ hmem) hplv hyn hfit.2 ho
        exact hown.lead (inner k hk b' hbf)
    case Junction β =>
      rw [hopt] at hop
      exact (origin_kind hop.1 ho).elim
    case Sum total =>
      rw [hopt] at hv hop
      cases total with
      | Amount kind => exact (origin_kind hop.1 ho).elim
      | Loose family =>
        obtain ⟨m, ⟨-, hb⟩, -, ⟨hso, -⟩ | ⟨hso, -⟩⟩ := hop <;> rw [hb] at ho <;>
          simp [originOf, hso] at ho
      | Owned family e =>
        obtain ⟨m, ⟨-, hb⟩, -, ⟨path', hpath, hspell⟩, -⟩ := hop
        rw [hb] at ho
        simp only [originOf, Option.some.injEq] at ho
        rw [ho] at hpath
        cases hpath
        simp only [eachOf, sumRule] at hv
        split at hv
        · rename_i hnone
          exact absurd hv (no_instance h hspell hnone)
        · rename_i w hw
          simp only [headed, Explanation.dependent_outcome] at hv
          obtain ⟨vs, -, hout, -⟩ := strict_value hv
          obtain ⟨q, rfl⟩ := measured_value hout
          exact .measure (owner_path h hspell hw)
    case Product kind =>
      rw [hopt] at hop
      exact (origin_kind hop.1 ho).elim
  · rename_i hno
    exfalso
    rw [hr.1] at hv
    obtain ⟨key, w, hwv, hw⟩ := h.value_typed hv hlist
    obtain ⟨xs, hxs⟩ := value_list hw hll
    exact hno _ (by rw [hv, ← hwv, hxs])

/-- 7.10: the first or the last element of a list. -/
theorem end_owned (h : AnswerOf p limits request answer) {place : Place} {node : Node}
    {last : Bool} {e : Usize} (ht : node.term = .End last e) (hty : Typed p node) {a : Reading}
    {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨list, hlist, hll, -, hfit⟩ := hty
  simp only [Rule, EndRule] at hr
  split at hr
  · rename_i es hes
    obtain ⟨ha, hre⟩ := hr
    rw [ha, Explanation.dependent_outcome] at hv
    obtain ⟨key, w, hwv, hw⟩ := h.value_typed hes hlist
    obtain ⟨xs, hxs⟩ := value_list hw hll
    rw [hwv] at hxs
    cases hxs
    have hlr : ((⟨place.frame, e⟩ : Place), true) ∈ reads := by rw [hre]; simp
    have hown := hreads.same hlr hes hlist hfit ho
    have hmem : ∀ x, (if last then (xs.val.map element).getLast? else
        (xs.val.map element).head?) = some x → x ∈ xs.val.map element := by
      intro x hx
      split_ifs at hx
      · exact List.mem_of_getLast? hx
      · exact List.mem_of_head? hx
    split at hv
    · rename_i x hx
      have hxo := hown.elements _ rfl x (hmem x hx)
      cases x with
      | ready u =>
        simp only [force, settledValue, Out.value.injEq] at hv
        subst hv
        obtain ⟨el, -, hel⟩ := List.mem_map.mp (hmem _ hx)
        exact .item hxo (element_item hel)
      | place pl =>
        simp only [force] at hv
        have hpr : (pl, true) ∈ reads := by
          rw [hre, hx]; simp [force]
        obtain ⟨en, hen, hep, -⟩ := analysisAt_value hv
        obtain ⟨n, -, hn, -⟩ := h.isAnswer.ruled en hen
        rw [hep] at hn
        obtain ⟨path', hpo, hl⟩ := hxo n hn
        exact (hreads _ hpr v hv n path' hn hpo).lead hl
    · simp [fixed] at hv
  · rename_i hno
    exfalso
    rw [hr.1] at hv
    obtain ⟨key, w, hwv, hw⟩ := h.value_typed hv hlist
    obtain ⟨xs, hxs⟩ := value_list hw hll
    exact hno _ (by rw [hv, ← hwv, hxs])

end

end Lemma.Proofs
