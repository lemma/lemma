import Proofs.WrittenTypesTerms

/-! An accepted program is accepted with the types it is written with (`CORE.md` 4 and 6). Here are
the list operators, the terms, and the program. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

namespace WrittenTypes

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {Γ : Meaning.Scope}
  {r : Meaning.Reader} {e : Usize} {node : Node}

/-! ## List operators -/

/-- A type that is well formed mentions no variable that is not of the scope. -/
theorem escape_in {E : Meaning.Base} (h : Meaning.BaseIn P Γ E) :
    E.mapOrigin (Meaning.Origin.escape Γ.binders.length) = E := by
  have hm : ∀ m, Meaning.MeasureIn P Γ m →
      { m with origin := Meaning.Origin.escape Γ.binders.length m.origin } = m := by
    intro m h
    have ho := h.origin
    obtain ⟨F, U, o⟩ := m
    simp only [Meaning.MeasureType.mk.injEq, true_and]
    cases o with
    | one π ds =>
      refine ite_eq_right fun hr => ?_
      have := ho.1
      rw [hr] at this
      exact absurd this (lt_irrefl _)
    | _ => rfl
  cases E with
  | measure m => simp only [Meaning.Base.mapOrigin, hm m h]
  | range x =>
    cases x with
    | scalar => rfl
    | measure m => simp only [Meaning.Base.mapOrigin, hm m h]
  | _ => rfl

/-- What reads in the body of a list operator. -/
def inner (r : Meaning.Reader) : Meaning.Reader := { r with bound := r.bound ++ [r.level.rank] }

theorem bind_more {E E' : Meaning.Base} (h : Meaning.BaseIn P Γ E) :
    Meaning.BaseIn P (Γ.bind E') E :=
  base_more (Γ := Γ) (Γ' := Γ.bind E') rfl (by simp [Meaning.Scope.bind]) h

/-- The scope of the body of a list operator. -/
theorem body_scope (h : At p P e node Γ r) {a : Each} (ht : node.term = .Each a) {l : Node}
    (hl : p.terms.val[a.list.val]? = some l) (hf : Meaning.BaseIn P Γ (writtenBase (countOf p Γ) l.ty.base)) :
    ScopeIs p P a.scope (Γ.bind (writtenBase (countOf p Γ) l.ty.base)) (inner r) := by
  obtain ⟨⟨scope, hs, -, hsc⟩, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hsc hrk hty
  obtain ⟨⟨d, hd, hsd⟩, -, -, hcount, -⟩ := hsc
  obtain ⟨-, ⟨outer, houter, hlevels⟩, -⟩ := hrk
  obtain ⟨l', hl', -, hvars, ⟨w, hw, hwf⟩, -⟩ := hty
  rw [hl] at hl'
  obtain rfl := Option.some.inj hl'
  have hreads := h.scope.reads hs
  refine ⟨⟨_, hsd, ?_, fun hn => absurd rfl (hn e d), hreads.ranking, fun _ h => Scope.noConfusion h,
    ?_, ?_⟩, h.scope.inside, ?_, ?_, ?_, ?_⟩
  · have := h.scope.definition hs
    rw [hd] at this
    exact this
  · simp [inner, Meaning.Scope.bind, hreads.count]
  · intro k b hk
    simp only [inner] at hk ⊢
    rcases Nat.lt_or_ge k r.bound.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk
      rcases hreads.bound k b hk with ⟨v, hv, hle⟩ | ⟨-, hle⟩
      · left
        have hv' : outer.val[k]? = some v := by
          simpa only [variableLevels, houter] using hv
        obtain ⟨w', hw', hm⟩ := hlevels k v hv'
        refine ⟨w', hw', ?_⟩
        unfold Specification.Level.AtMost levelOf at hm
        simp only at hm
        omega
      · exact .inr ⟨⟨_, _, rfl⟩, hle⟩
    · rw [List.getElem?_append_right hge] at hk
      right
      refine ⟨⟨_, _, rfl⟩, ?_⟩
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlt
      rw [show k - r.bound.length = 0 by omega] at hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      omega
  · simp only [Meaning.Scope.bind, h.scope.reader, Option.map_some, inner]
  · simp only [Meaning.Scope.bind, List.length_append, List.length_cons, List.length_nil, hcount,
      h.scope.count]
  · intro k T v hT hv
    have hc : countOf p (Γ.bind (writtenBase (countOf p Γ) l.ty.base)) = countOf p Γ := rfl
    rw [hc]
    simp only [Meaning.Scope.bind] at hT
    rcases Nat.lt_or_ge k Γ.binders.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hT
      have hlt' : k < (variablesOf p node.scope).length := by rw [← h.scope.count]; exact hlt
      have hv' := List.getElem?_eq_getElem hlt'
      exact type_trans (h.scope.fits k T _ hT hv') (type_fits (hvars k _ _ hv' hv))
    · rw [List.getElem?_append_right hge] at hT
      have hlt := (List.getElem?_eq_some_iff.mp hT).1
      simp only [List.length_cons, List.length_nil] at hlt
      have hk : k = Γ.binders.length := by omega
      rw [hk, Nat.sub_self] at hT
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hT
      rw [hk, h.scope.count, hw] at hv
      obtain rfl := Option.some.inj hv
      rw [← hT, item_type hwf.2.1]
      exact .item (base_fits hwf.2.2)
  · intro k T hT
    simp only [Meaning.Scope.bind] at hT
    rcases Nat.lt_or_ge k Γ.binders.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hT
      exact type_more (Γ := Γ) (Γ' := Γ.bind _) rfl (by simp [Meaning.Scope.bind])
        (h.scope.binders k T hT)
    · rw [List.getElem?_append_right hge] at hT
      have hlt := (List.getElem?_eq_some_iff.mp hT).1
      simp only [List.length_cons, List.length_nil] at hlt
      rw [show k - Γ.binders.length = 0 by omega] at hT
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hT
      rw [← hT]
      exact bind_more hf

/-- What the typing of a list operator starts from: its list, and its body. -/
structure EachIs (p : Program) (P : Meaning.Program) (S : Meaning.Signature) (Γ : Meaning.Scope)
    (node : Node) (a : Each) (t b : Meaning.Term) (l : Node) : Prop where
  found : p.terms.val[a.list.val]? = some l
  lists : l.ty.list ≠ none
  inside : Γ.definition ≠ none
  list : Meaning.HasType P S Γ t (.list (writtenBase (countOf p Γ) l.ty.base) (lengthOf l.ty))
  body : OperandIs p P S (Γ.bind (writtenBase (countOf p Γ) l.ty.base)) a.body b
  typed : OperatorTyped p a.operator l.ty a.body node.ty

theorem each_is (h : At p P e node Γ r) {a : Each} (ht : node.term = .Each a) {t b : Meaning.Term}
    (hl : WrittenTerm p (countOf p Γ) a.list t) (il : Thesis p P S (countOf p Γ) a.list t)
    (hb : WrittenTerm p (countOf p Γ) a.body b) (ib : Thesis p P S (countOf p Γ) a.body b) :
    ∃ l, EachIs p P S Γ node a t b l := by
  have hlist : OperandIs p P S Γ a.list t := h.part (by rw [ht]; simp [parts]) hl il
  obtain ⟨⟨scope, hs, -, hsc⟩, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hsc hrk hty
  obtain ⟨⟨d, hd, hsd⟩, -, hbody, -⟩ := hsc
  obtain ⟨hbelow, -⟩ := hrk
  obtain ⟨l, hl', hll, -, -, hop⟩ := hty
  have tl := operand_node hlist hl'
  rw [list_type hll] at tl
  have hin : Γ.definition ≠ none := by
    rw [h.scope.definition hs, hd]
    simp
  exact ⟨l, hl', hll, hin, tl, part_typed (body_scope h ht hl' (has_formed tl)) hbody
    (below_trans (low_below hbelow) h.below) hb ib, hop⟩

/-- 6.3: a list operator. -/
theorem each_typed (h : At p P e node Γ r) {a : Each} (ht : node.term = .Each a)
    {t b : Meaning.Term} {op : Meaning.ListOperator} (hop : WrittenList a.operator op)
    (hl : WrittenTerm p (countOf p Γ) a.list t) (il : Thesis p P S (countOf p Γ) a.list t)
    (hb : WrittenTerm p (countOf p Γ) a.body b) (ib : Thesis p P S (countOf p Γ) a.body b) :
    Meaning.HasType P S Γ (.each op t b) (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨l, hl', hll, hin, tl, tb, htyped⟩ := each_is h ht hl il hb ib
  have hw := h.formed
  have hB : Meaning.BaseIn P Γ (writtenBase (countOf p Γ) node.ty.base) := by
    have := hw
    unfold Meaning.WellFormed at this
    rwa [type_base] at this
  have kind : ∀ {k}, HasKind p a.body k → Meaning.HasType P S
      (Γ.bind (writtenBase (countOf p Γ) l.ty.base)) b (.item (kindBase k)) :=
    fun hk => operand_kind tb hk
  have hcount : countOf p (Γ.bind (writtenBase (countOf p Γ) l.ty.base)) = countOf p Γ := rfl
  have list_in : ∀ {T : Ty}, Subtype l.ty T → T.list ≠ none := by
    intro T hs h0
    have := hs.1
    rw [h0] at this
    cases hx : l.ty.list with
    | none => exact hll hx
    | some n => rw [hx] at this; exact this
  generalize ho : a.operator = o at hop htyped
  cases hop with
  | map =>
    obtain ⟨n, hn, ⟨h1, h2, h3⟩, hle⟩ := htyped
    have t1 := operand_node tb hn
    rw [item_type h1, hcount] at t1
    rw [list_type h2] at hw ⊢
    refine .fits (.map hin tl (has_fits t1 (.item (base_fits h3)) (bind_more hB))) ?_
      (.list (by rw [escape_in hB]; exact .same) hle) hw
    rw [escape_in hB]
    exact hB
  | filter =>
    obtain ⟨hs, hk⟩ := htyped
    have hf := type_fits (c := countOf p Γ) hs
    rw [list_type hll] at hf
    exact .fits (.filter hin tl (kind hk)) (has_formed tl) hf hw
  | sort =>
    obtain ⟨hs, hk⟩ := htyped
    have hf := type_fits (c := countOf p Γ) hs
    rw [list_type hll] at hf
    rcases hk with ⟨k, hord, hk⟩ | hm
    · have tk := kind hk
      have : ∃ j, kindBase k = .scalar j ∧ j.Ordered := by
        cases k <;> simp [Ordered] at hord <;>
          exact ⟨_, rfl, by simp [Meaning.Kind.Ordered]⟩
      obtain ⟨j, hj, hj'⟩ := this
      rw [hj] at tk
      exact .fits (.sort hin tl tk hj') (has_formed tl) hf hw
    · obtain ⟨m, -, tm⟩ := operand_measure tb hm
      exact .fits (.sortMeasure hin tl tm) (has_formed tl) hf hw
  | @find y =>
    obtain ⟨⟨ny, hny, hsub⟩, hk⟩ := htyped
    obtain ⟨⟨scope, hs, -, hsc⟩, -, -, hty⟩ := premises_term h.premises h.found
    rw [ht] at hsc
    obtain ⟨-, -, -, -, hfind⟩ := hsc
    rw [ho] at hfind
    obtain ⟨⟨ny', hny', hys, -⟩, ny'', k, hny'', hyt, hyk⟩ := hfind
    rw [hny] at hny' hny''
    obtain rfl := Option.some.inj hny'
    obtain rfl := Option.some.inj hny''
    have hyt' := (premises_term h.premises hny).2.2.2
    unfold Typed at hyt'
    rw [hyt] at hyt'
    obtain ⟨v, hv, hvs⟩ := hyt'
    rw [hys] at hv
    have hbs := body_scope h ht hl' (has_formed tl)
    have hT : (Γ.bind (writtenBase (countOf p Γ) l.ty.base)).binders[k.val]? =
        some (.item (writtenBase (countOf p Γ) l.ty.base)) := by
      rw [hyk, ← h.scope.count]
      simp [Meaning.Scope.bind]
    have hfit := hbs.fits k.val _ v hT hv
    rw [hcount] at hfit
    exact .fits (.find hin tl (kind hk))
      (show Meaning.BaseIn P Γ (writtenBase (countOf p Γ) l.ty.base) from has_formed tl)
      (type_trans hfit (type_trans (type_fits hvs) (type_fits hsub))) hw
  | junction =>
    obtain ⟨hk, hb⟩ := htyped
    rw [kind_type hk]
    exact has_rule (.quantifier hin tl (kind hb)) trivial
  | @sum k =>
    obtain ⟨hk, hb⟩ := htyped
    rw [kind_type hk]
    cases k with
    | number => exact has_rule (.sum (kind := .number) hin tl (kind hb)) trivial
    | ratio => exact has_rule (.sum (kind := .ratio) hin tl (kind hb)) trivial
  | @product k =>
    obtain ⟨hk, hb⟩ := htyped
    rw [kind_type hk]
    cases k with
    | number => exact has_rule (.product (kind := .number) hin tl (kind hb)) trivial
    | ratio => exact has_rule (.product (kind := .ratio) hin tl (kind hb)) trivial
  | unique =>
    obtain ⟨hk, n, x, hn, hx, hle, -⟩ := htyped
    have t1 := operand_node tb hn
    rw [index_type hx] at t1
    rw [kind_type hk]
    have hx' : Meaning.BaseIn P (Γ.bind (writtenBase (countOf p Γ) l.ty.base))
      (.index (numbersOf x.definitions.val) (x.key.val.map writtenPart) 1) := has_formed t1
    exact has_rule (.unique hin tl (has_fits t1 (.item (.index (fun _ h => h) hle)) hx')) trivial
  | index =>
    obtain ⟨y, hy, hlen, n, x, hn, hx, hle, hs, hkey⟩ := htyped
    have t1 := operand_node tb hn
    rw [index_type hx, hkey] at t1
    rw [index_type hy] at hw ⊢
    have hB' : Meaning.BaseIn P Γ (.index (numbersOf y.definitions.val)
      (y.key.val.map writtenPart) y.length.val) := hw
    exact .fits (.index hin tl (has_fits t1
      (.item (.index (numbers_subset hs) hle)) (bind_more (Γ := Γ) (E := .index _ _ 1) hB'))) hB'
      (.item (.index (fun _ h => h) hlen)) hw

/-- 6.3: a sum of measures. -/
theorem total_typed (h : At p P e node Γ r) {a : Each} (ht : node.term = .Each a)
    {t b : Meaning.Term} {F : Usize} {owner : Option Usize} {ω : Option Meaning.Term}
    (hop : (owner = none ∧ a.operator = .Sum (.Loose F)) ∨
      ∃ o, owner = some o ∧ a.operator = .Sum (.Owned F o))
    (hω : List.Forall₂ (fun a t => WrittenTerm p (countOf p Γ) a t ∧
      Thesis p P S (countOf p Γ) a t) owner.toList ω.toList)
    (hl : WrittenTerm p (countOf p Γ) a.list t) (il : Thesis p P S (countOf p Γ) a.list t)
    (hb : WrittenTerm p (countOf p Γ) a.body b) (ib : Thesis p P S (countOf p Γ) a.body b) :
    Meaning.HasType P S Γ (.total F.val ω t b) (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨l, hl', hll, hin, tl, tb, htyped⟩ := each_is h ht hl il hb ib
  have hbs := body_scope h ht hl' (has_formed tl)
  have hw := h.formed
  obtain ⟨⟨scope, hs, -, hsc⟩, ⟨-, hrk⟩, hwf, hty⟩ := premises_term h.premises h.found
  rw [ht] at hsc hrk
  obtain ⟨-, -, -, -, hsc⟩ := hsc
  obtain ⟨-, -, -, hrk⟩ := hrk
  have measure3 : ∀ {m}, IsMeasure node.ty m → MeasureIn p node.scope m := by
    intro m hm
    unfold WellFormedType at hwf
    rw [hm.2] at hwf
    exact hwf
  have more : ∀ m, Meaning.MeasureIn P Γ m →
      Meaning.MeasureIn P (Γ.bind (writtenBase (countOf p Γ) l.ty.base)) m := fun m hm =>
    bind_more (E := .measure m) hm
  rcases hop with ⟨rfl, hop⟩ | ⟨o, rfl, hop⟩
  · rw [hop] at htyped
    have hω' : ω = none := by
      cases ω with
      | none => rfl
      | some t => cases hω
    subst hω'
    obtain ⟨m, hm, rfl, hcase⟩ := htyped
    have hm' := measure_in h.written h.scope (measure3 hm)
    rw [measure_type hm]
    rcases hcase with ⟨hsev, hb'⟩ | ⟨hnone, hb'⟩
    · have hwm : writtenMeasure (countOf p Γ) m =
          ⟨m.family.val, numbersOf m.units.val, .several⟩ := by
        unfold writtenMeasure
        rw [hsev]
        rfl
      obtain ⟨o', t'⟩ := loose_operand tb hb' (more _ hm') (by
        rintro ⟨π, hπ⟩
        rw [hsev] at hπ
        cases hπ)
      rw [hwm]
      exact has_rule (.looseTotal hin tl t') (hwm ▸ hm')
    · have hwm : writtenMeasure (countOf p Γ) m =
          ⟨m.family.val, numbersOf m.units.val, .none⟩ := by
        unfold writtenMeasure
        rw [hnone]
        rfl
      have t' := measure_operand tb hb' (more _ hm')
      have t' : Meaning.HasType P S _ b (.item (.measure (writtenMeasure (countOf p Γ) m))) := t'
      rw [hwm] at t' ⊢
      exact has_rule (.total hin tl .nobody t') (hwm ▸ hm')
  · rw [hop] at htyped hsc hrk
    obtain ⟨m, hm, rfl, hor, hb'⟩ := htyped
    have hm3 := measure3 hm
    have hm' := measure_in h.written h.scope hm3
    have hω' := parts_are h.scope (es := [o]) (by simpa using hsc.2)
      (by simpa using below_trans (low_below hrk) h.below) hω
    obtain ⟨o', h1, h2, h3, -, ho'⟩ := owner_typed h.written h.scope (owner := some o) hω' hm3 hor
    obtain rfl := ho' (by
      rintro rfl
      cases hω)
    rw [measure_type hm]
    exact has_rule (.total hin tl h1 (measure_operand tb hb' (more _ hm'))) hm'

/-! ## Terms -/

theorem unit_below (hP : WrittenProgram p P) {F u rank : Usize}
    (h : UnitRanked p (rankingOf p) F u rank) {n : Nat} (hn : rank.val ≤ n) :
    Meaning.UnitBelow P (ranks p) F.val u.val n := by
  intro xs hx
  obtain ⟨unit, hu, h⟩ := h
  obtain ⟨unit', ds, hu', hs⟩ := dynamic_unit hP hx
  rw [hu] at hu'
  obtain rfl := Option.some.inj hu'
  obtain ⟨k, hk, hlt⟩ := h ds hs
  rw [ranks_unit hk]
  omega

theorem At.unit_below (h : At p P e node Γ r) {F u : Usize}
    (hu : UnitRanked p (rankingOf p) F u (levelAt p e).rank) : Γ.UnitBelow P F.val u.val := by
  intro r' hr'
  rw [h.scope.reader] at hr'
  obtain rfl := Option.some.inj hr'
  rw [h.scope.ranking]
  exact WrittenTypes.unit_below h.written hu (below_rank h.below)

theorem quantity_typed (h : At p P e node Γ r) {q : Quantity} (ht : node.term = .Quantity q)
    {ω : Option Meaning.Term}
    (hω : List.Forall₂ (fun a t => WrittenTerm p (countOf p Γ) a t ∧
      Thesis p P S (countOf p Γ) a t) q.owner.toList ω.toList) :
    Meaning.HasType P S Γ (.quantity (rational q.number) q.family.val q.unit.val ω)
      (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨-, ⟨-, hrk⟩, hwf, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hrk hty
  obtain ⟨m, hm, hx, hf, hu, hor⟩ := hty
  have hm3 : MeasureIn p node.scope m := by
    unfold WellFormedType at hwf
    rw [hm.2] at hwf
    exact hwf
  have ho := h.parts (by rw [ht]; simp [parts]) hω
  obtain ⟨o, h1, h2, h3, h4, -⟩ := owner_typed h.written h.scope ho hm3 hor
  rw [measure_type hm, ← hf]
  refine .fits (.quantity (fits_iff_meaning.mp (exact_fits hx)) (mem_numbers.mpr hu.1) h1 ?_ ?_) h2
    (.item (.measure ⟨rfl, fun _ h => h, h3⟩)) (measure_in h.written h.scope hm3)
  · intro hn
    exact literal_unit h.written (hu.2.2.resolve_left (h4 hn))
  · exact h.unit_below (hf ▸ hrk)

theorem magnitude_typed (h : At p P e node Γ r) {m : Magnitude} (ht : node.term = .Magnitude m)
    {t : Meaning.Term} (hw : WrittenTerm p (countOf p Γ) m.measure t)
    (ih : Thesis p P S (countOf p Γ) m.measure t) :
    Meaning.HasType P S Γ (.magnitude t m.family.val m.unit.val)
      (writtenType (countOf p Γ) node.ty) := by
  have ho := h.part (by rw [ht]; simp [parts]) hw ih
  obtain ⟨-, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hrk hty
  obtain ⟨hk, hm⟩ := hty
  obtain ⟨n, ⟨hf, hu⟩, hn⟩ := operand_measure ho hm
  rw [kind_type hk, ← hf]
  refine has_rule (.magnitude hn (mem_numbers.mpr hu.1) ?_ (h.unit_below (hf ▸ hrk))) trivial
  rcases hu.2.2 with hb | hl
  · exact .inr (by_one hb)
  · exact .inl (literal_unit h.written hl)

theorem read_typed (hS : WrittenSignature p S) (h : At p P e node Γ r) {l : Usize}
    (ht : node.term = .Read l) {t : Meaning.Term}
    (hl : (l.val < countOf p Γ ∧ t = .parameter l.val) ∨
      ∃ n, l.val = countOf p Γ + n ∧ t = .result n) :
    Meaning.HasType P S Γ t (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨⟨scope, hs, -⟩, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hrk hty
  obtain ⟨definition, f, hd, hf, hsub⟩ := hty
  obtain ⟨definition', f', hd', hf', hbelow⟩ := hrk
  rw [hd] at hd'
  obtain rfl := Option.some.inj hd'
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  unfold scopeDefinition at hd
  simp only [hs, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hd
  obtain ⟨d, hd, hdef⟩ := hd
  obtain ⟨definition', hdef', hΓ, hcount⟩ := h.scope.in_definition hs hd
  rw [hdef] at hdef'
  obtain rfl := Option.some.inj hdef'
  obtain ⟨D, hD, hDw⟩ := written_definition h.written hdef
  obtain ⟨-, -, hct, hot, -⟩ := premises_definition h.premises hdef
  have hwell : ∀ {T : Ty}, WellFormedType p definition.scope T →
      Meaning.WellFormed P Γ (writtenType (countOf p Γ) T) := by
    intro T hT
    have := well_formed h.written (definition_scope (P := P) h.premises hdef ⟨0, 0⟩) hT
    rw [count_of hdef rfl] at this
    rw [hcount]
    exact type_more (Γ := (Meaning.Scope.of d.val).ranked (some (ranks p)) false fun _ => ⟨0, 0⟩)
      hΓ (Nat.zero_le _) this
  unfold fields at hf
  rcases hl with ⟨hl, rfl⟩ | ⟨n, hl, rfl⟩
  · rw [hcount] at hl
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map,
      List.getElem?_eq_getElem hl] at hf
    obtain rfl := Option.some.inj hf
    have hx := List.getElem?_eq_getElem hl
    have hSx := hS.parameter _ _ _ _ hdef hx
    rw [← hcount] at hSx
    refine .fits (T' := S.parameter d.val l.val) (.parameter hΓ hD
      (by rw [← hDw.parameters.length_eq]; exact hl) ?_) ?_ ?_ h.formed
    · intro r' hr'
      rw [h.scope.reader] at hr'
      obtain rfl := Option.some.inj hr'
      show (r.ranking.parameter d.val l.val).Below r.level
      rw [h.scope.ranking, ranks_parameter hdef hx]
      exact below_trans (low_below hbelow) h.below
    · rw [hSx]
      exact hwell (hct _ (List.mem_of_getElem? hx)).1.1
    · rw [hSx]
      exact type_fits hsub
  · rw [hcount] at hl
    rw [List.getElem?_append_right (by simp [hl]), List.getElem?_map, List.length_map, hl,
      Nat.add_sub_cancel_left] at hf
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hSx := hS.result _ _ _ _ hdef ho
    rw [← hcount] at hSx
    refine .fits (T' := S.result d.val n) (.result hΓ hD
      (by rw [← hDw.results.length_eq]; exact (List.getElem?_eq_some_iff.mp ho).1) ?_) ?_ ?_ h.formed
    · intro r' hr'
      rw [h.scope.reader] at hr'
      obtain rfl := Option.some.inj hr'
      show (r.ranking.result d.val n).Below r.level
      rw [h.scope.ranking, ranks_result hdef ho]
      exact below_trans (high_below hbelow) h.below
    · rw [hSx]
      exact hwell (hot _ (List.mem_of_getElem? ho)).1
    · rw [hSx]
      exact type_fits hsub

/-- The own term of a parameter. -/
theorem own_typed (hS : WrittenSignature p S) (h : At p P e node Γ r) {x : Usize}
    (ht : node.term = .Parameter x) :
    Meaning.HasType P S Γ (.parameter x.val) (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨⟨scope, hs, -, hsc⟩, -, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hsc hty
  obtain ⟨q, hq, he⟩ := hsc
  obtain ⟨scope', q', hs', hq', hsub⟩ := hty
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  rw [hq] at hq'
  obtain rfl := Option.some.inj hq'
  cases hsd : scope with
  | Definition d =>
    rw [hsd] at hq hs
    simp only [scopeParameter, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
    obtain ⟨definition, hdef, hx⟩ := hq
    obtain ⟨definition', hdef', hΓ, hcount⟩ := h.scope.in_definition hs rfl
    rw [hdef] at hdef'
    obtain rfl := Option.some.inj hdef'
    obtain ⟨D, hD, hDw⟩ := written_definition h.written hdef
    obtain ⟨-, -, hct, -⟩ := premises_definition h.premises hdef
    have hSx := hS.parameter _ _ _ _ hdef hx
    rw [← hcount] at hSx
    refine .fits (T' := S.parameter d.val x.val) (.parameter hΓ hD
      (by rw [← hDw.parameters.length_eq]; exact (List.getElem?_eq_some_iff.mp hx).1) ?_) ?_ ?_
      h.formed
    · intro r' hr'
      rw [h.scope.reader] at hr'
      obtain rfl := Option.some.inj hr'
      show (r.ranking.parameter d.val x.val).Below r.level
      rw [h.scope.ranking, ranks_parameter hdef hx, he]
      exact h.below
    · have := well_formed h.written (definition_scope (P := P) h.premises hdef ⟨0, 0⟩)
        (hct _ (List.mem_of_getElem? hx)).1.1
      rw [count_of hdef rfl] at this
      rw [hSx, hcount]
      exact type_more (Γ := (Meaning.Scope.of d.val).ranked (some (ranks p)) false fun _ => ⟨0, 0⟩)
        hΓ (Nat.zero_le _) this
    · rw [hSx]
      exact type_fits hsub
  | Root => rw [hsd] at hq; simp [scopeParameter] at hq
  | Provider => rw [hsd] at hq; simp [scopeParameter] at hq
  | Predicate => rw [hsd] at hq; simp [scopeParameter] at hq
  | Body => rw [hsd] at hq; simp [scopeParameter] at hq

theorem binder_typed (h : At p P e node Γ r) {k : Usize} (ht : node.term = .Binder k) :
    Meaning.HasType P S Γ (.binder k.val) (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨⟨scope, hs, -⟩, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hrk hty
  obtain ⟨v, hv, hsub⟩ := hty
  obtain ⟨w, hw, hle⟩ := hrk
  have hlt : k.val < Γ.binders.length := by
    rw [h.scope.count]
    exact (List.getElem?_eq_some_iff.mp hv).1
  have hT := List.getElem?_eq_getElem hlt
  refine .fits (.binder hT ?_) (h.scope.binders _ _ hT)
    (type_trans (h.scope.fits _ _ v hT hv) (type_fits hsub)) h.formed
  intro r' hr'
  rw [h.scope.reader] at hr'
  obtain rfl := Option.some.inj hr'
  have hreads := h.scope.reads hs
  have hlt' : k.val < r.bound.length := by rw [hreads.count]; exact hlt
  have hb := List.getElem?_eq_getElem hlt'
  refine ⟨_, hb, ?_⟩
  rcases hreads.bound _ _ hb with ⟨w', hw', hle'⟩ | ⟨-, hle'⟩
  · rw [hw] at hw'
    obtain rfl := Option.some.inj hw'
    unfold Specification.Level.AtMost levelOf at hle
    simp only at hle
    have := below_rank h.below
    simp only [low] at this
    omega
  · exact hle'

theorem implicit_typed (hS : WrittenSignature p S) (h : At p P e node Γ r) {g : Usize}
    (ht : node.term = .Implicit g) :
    Meaning.HasType P S Γ (.implicit g.val) (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨-, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hrk hty
  obtain ⟨i, hi, hsub⟩ := hty
  obtain ⟨j, hj, hlt⟩ := hrk
  obtain ⟨-, -, hfree, hwf, -⟩ := premises_implicit h.premises hi
  have hSg : S.implicit g.val = writtenType (countOf p Γ) i.declared := by
    rw [hS.implicit _ _ hi]
    exact pathless_count hfree.2
  refine .fits (T' := S.implicit g.val) (.implicit
    (by rw [implicits_length h.written]; exact (List.getElem?_eq_some_iff.mp hi).1) ?_) ?_
    (by rw [hSg]; exact type_fits hsub) h.formed
  · intro r' hr'
    rw [h.scope.reader] at hr'
    obtain rfl := Option.some.inj hr'
    rw [h.scope.ranking, ranks_implicit hj]
    have := below_rank h.below
    simp only [low] at this
    omega
  · have := well_formed h.written (root_scope (P := P) h.premises ⟨0, 0⟩) hwf
    have := free_in (Γ' := Γ) (free_type hfree) this
    rw [hSg]
    rwa [pathless_count (c' := countOf p Γ) hfree.2] at this

/-- The implicit parameter is bound to applications only, where the ranking has that. -/
def AppliedIs (p : Program) (P : Meaning.Program) : Prop := ∀ (g : Nat) i,
  (rankingOf p).implicits.val[g]? = some i → i.applied = true → Meaning.Applied P g

theorem project_typed (hS : WrittenSignature p S) (hA : AppliedIs p P) (h : At p P e node Γ r)
    {a label : Usize} {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds)
    {t : Meaning.Term} (hw : WrittenTerm p (countOf p Γ) a t)
    (ih : Thesis p P S (countOf p Γ) a t) :
    Meaning.HasType P S Γ (.project t label.val) (writtenType (countOf p Γ) node.ty) := by
  have ho := h.part (by rw [ht]; simp [parts]) hw ih
  obtain ⟨-, ⟨-, hrk⟩, -, hty⟩ := premises_term h.premises h.found
  unfold Typed at hty
  rw [ht] at hrk hty
  obtain ⟨⟨operand, hn, hl, hb⟩, hfields⟩ := hty
  have t1 := operand_node ho hn
  rw [item_type hl] at t1
  -- The field in every definition fits.
  have hfit : ∀ d ∈ ds.val, Meaning.FieldFits P S d.val label.val t
      (writtenType (countOf p Γ) node.ty) := by
    intro d hd
    obtain ⟨definition, f, hdef, hf, hlift⟩ := hfields d hd
    obtain ⟨D, hD, hDw⟩ := written_definition h.written hdef
    have hl := lift_fits hDw hw hlift
    rcases written_label hDw hf with ⟨x, q, hx, rfl, hfx⟩ | ⟨n, o, hx, rfl, hfx⟩
    · exact ⟨D, _, hD, .parameter hD hfx, by rw [hS.parameter _ _ _ _ hdef hx]; exact hl⟩
    · exact ⟨D, _, hD, .result hD hfx, by rw [hS.result _ _ _ _ hdef hx]; exact hl⟩
  -- Its rank is lower, or not higher in a recursion.
  have hbelow : ∀ d ∈ ds.val, ∀ recursive : Prop,
      (MayRecur p (rankingOf p) node a → recursive) → Γ.FieldBelow P d.val label.val recursive := by
    intro d hd recursive hrec r' hr' n hrank
    rw [h.scope.reader] at hr'
    obtain rfl := Option.some.inj hr'
    obtain ⟨definition, f, hdef, hf, l, hlev, hle⟩ := hrk d hd
    obtain ⟨D, hD, hDw⟩ := written_definition h.written hdef
    have hown := below_rank h.below
    simp only [low] at hown
    have hn' : n = l.rank.val := by
      rw [h.scope.ranking] at hrank
      rcases written_label hDw hf with ⟨x, q, hx, rfl, hfx⟩ | ⟨m, o, hx, rfl, hfx⟩
      · cases hrank with
        | parameter hD' hfx' =>
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hfx] at hfx'
          obtain rfl : x = _ := by simpa using hfx'
          rw [ranks_parameter hdef hx]
          simp only [low, levelAt_eq hlev]
        | result hD' hfx' =>
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hfx] at hfx'
          simp at hfx'
      · cases hrank with
        | parameter hD' hfx' =>
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hfx] at hfx'
          simp at hfx'
        | result hD' hfx' =>
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hfx] at hfx'
          obtain rfl : m = _ := by simpa using hfx'
          rw [ranks_result hdef hx]
          simp only [high, levelAt_eq hlev]
    rw [hn']
    rcases hle with hlt | ⟨hm, heq⟩
    · exact .inl (by omega)
    · refine .inr ⟨hrec hm, ?_⟩
      rw [heq]
      exact hown
  by_cases hrow : ∃ d, operand.ty.base = .Row d
  · obtain ⟨d, hd⟩ := hrow
    rw [hd] at hb t1
    have hmem : d ∈ ds.val := by
      cases hb with
      | rowInstance h => exact h
    exact has_rule (.projectRow t1 (hfit d hmem) (hbelow d hmem True fun _ => trivial)) h.formed
  · have hds : Meaning.DefinitionsIn P (numbersOf ds.val) := by
      have hin := has_formed t1
      refine ⟨?_, fun n hn => ?_⟩
      · generalize operand.ty.base = E at *
        cases hb with
        | instance' hs =>
          obtain ⟨n, hn⟩ := (show Meaning.BaseIn P Γ _ from hin).1
          exact ⟨n, numbers_subset hs hn⟩
        | rowInstance => exact absurd ⟨_, rfl⟩ hrow
      · obtain ⟨d, hd, rfl⟩ := mem_numbers'.mp hn
        obtain ⟨definition, f, hdef, -⟩ := hfields d hd
        rw [definitions_length h.written]
        exact (List.getElem?_eq_some_iff.mp hdef).1
    refine has_rule (.project (ds := numbersOf ds.val)
      (has_fits t1 (.item (base_fits (c := countOf p Γ) hb)) hds) ?_ ?_) h.formed
    · intro n hn
      obtain ⟨d, hd, rfl⟩ := mem_numbers'.mp hn
      exact hfit d hd
    · intro n hnum
      obtain ⟨d, hd, rfl⟩ := mem_numbers'.mp hnum
      refine hbelow d hd _ ?_
      rintro ⟨operand', hn', hm⟩
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rcases hm with hm | ⟨⟨d', hin⟩, g, i, hg, hi, happ⟩
      · exact absurd (by simpa [Specification.Rowless] using hm) hrow
      · have hf := form_at hw hn
        rw [hg] at hf
        cases hf
        refine ⟨?_, ?_, g.val, rfl, hA _ _ hi happ⟩
        · intro r' hr'
          rw [h.scope.reader] at hr'
          obtain rfl := Option.some.inj hr'
          exact (h.scope.reads hin).provider d' rfl
        · obtain ⟨scope', hs', -, h3, -⟩ := h.scope.scope
          rw [hin] at hs'
          obtain rfl := Option.some.inj hs'
          exact h3 fun _ _ h => Scope.noConfusion h

theorem date_placed {d : WrittenDate} (h : Calendar.ValidDate d.date) :
    ((dateOf d.date).placed d.placed 0).Valid := by
  have h := (valid_means d.date).mpr h
  unfold Meaning.Date.placed
  split
  · exact h
  · generalize dateOf d.date = x at *
    cases x <;> simp only [Meaning.Date.Valid, Meaning.Date.at, Meaning.Date.wall,
      Meaning.Date.offset] at * <;> omega

theorem time_placed {t : WrittenTime} (h : Calendar.ValidTime t.time) :
    ((timeOf t.time).placed t.placed 0).Valid := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Calendar.ValidOffset at h3
  unfold Meaning.Time.placed timeOf
  split
  · exact ⟨h1, h2, h3.1, h3.2⟩
  · exact ⟨h1, h2, show (-1440 : Int) < 0 by decide, show (0 : Int) < 1440 by decide⟩

theorem text_written {t : alloc.vec.Vec U32} (h : Specification.IsText t.val) :
    Meaning.IsText (pointsOf t.val) := by
  constructor
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact h x hx
  · have hlen : (pointsOf t.val).length = t.val.length := List.length_map _
    have hm : t.val.length ≤ Usize.max := t.property
    have hu : Usize.max < 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, Usize.numBits, h]
    have hb : (2 : Nat) ^ 64 ≤ 2 ^ Meaning.bits :=
      Nat.pow_le_pow_right (by decide) (by decide)
    rw [hlen]
    refine ⟨?_, ?_⟩
    · rw [Rat.num_natCast, Int.natAbs_natCast]
      omega
    · rw [Rat.den_natCast]
      omega

/-- Every written term has the type of the term it is written for. -/
theorem typed (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hA : AppliedIs p P) {count : Nat} {e : Usize} {t : Meaning.Term}
    (hw : WrittenTerm p count e t) : Thesis p P S count e t := by
  induction hw with
  | boolean hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    rw [kind_type hty]
    exact has_rule .boolean trivial
  | number hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    rw [kind_type hty.1]
    exact has_rule (.number (fits_iff_meaning.mp (exact_fits hty.2))) trivial
  | ratio hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    rw [kind_type hty.1]
    exact has_rule (.ratio (fits_iff_meaning.mp (exact_fits hty.2))) trivial
  | text hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    rw [kind_type hty.1]
    exact has_rule (.text (text_written hty.2)) trivial
  | date hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    rw [kind_type hty.1]
    exact has_rule (.date (date_placed hty.2)) trivial
  | time hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    rw [kind_type hty.1]
    exact has_rule (.time (time_placed hty.2)) trivial
  | instant hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain ⟨⟨scope, hs, -, hsc⟩, -, -, hty⟩ := premises_term hp hn
    unfold Typed at hty
    rw [ht] at hty hsc
    simp only at hsc
    rw [kind_type hty]
    refine has_rule (.instant ?_) trivial
    rw [hΓ.definition hs, hsc]
    rfl
  | own hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact own_typed hS ⟨hp, hP, hn, hΓ, hb⟩ ht
  | parameter hn ht hl =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact read_typed hS ⟨hp, hP, hn, hΓ, hb⟩ ht (.inl ⟨hl, rfl⟩)
  | result hn ht hl =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact read_typed hS ⟨hp, hP, hn, hΓ, hb⟩ ht (.inr ⟨_, hl, rfl⟩)
  | binder hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact binder_typed ⟨hp, hP, hn, hΓ, hb⟩ ht
  | primitive hn ht hl hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    exact primitive_typed hP hS h.formed (h.parts (by rw [ht]; simp [parts])
      (forall_of hl fun i a t h1 h2 => ⟨hw i a t h1 h2, ih i a t h1 h2⟩)) hty
  | junction hn ht hl hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    have ho := h.parts (by rw [ht]; simp [parts])
      (forall_of hl fun i a t h1 h2 => ⟨hw i a t h1 h2, ih i a t h1 h2⟩)
    rw [kind_type hty.1]
    refine has_rule (.junction fun t' ht' => ?_) trivial
    obtain ⟨a, ha, hoa⟩ := forall_mem ho ht'
    exact operand_kind hoa (hty.2 a ha)
  | @choose count e node d bs t ts hn ht hd hl hc hb ihd ihc ihb =>
    intro node' Γ r hn' hΓ hcount hbelow
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hcount
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hbelow⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    have hbranch : List.Forall₂ (fun (b : Branch) (x : Meaning.Term × Meaning.Term) =>
        b ∈ bs.val ∧ OperandIs p P S Γ b.condition x.1 ∧ OperandIs p P S Γ b.body x.2)
        bs.val ts := by
      refine forall_of hl fun i b x h1 h2 => ?_
      have hm := List.mem_of_getElem? h1
      refine ⟨hm, h.part ?_ (hc i b x h1 h2) (ihc i b x h1 h2),
        h.part ?_ (hb i b x h1 h2) (ihb i b x h1 h2)⟩
      · rw [ht]
        simp only [parts, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨b, hm, by simp⟩
      · rw [ht]
        simp only [parts, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨b, hm, by simp⟩
    refine has_rule (.choose (operand_type (h.part (by rw [ht]; simp [parts]) hd ihd) hty.1
      h.formed) (fun x hx => ?_) fun x hx => ?_) h.formed
    · obtain ⟨b, -, hm, h1, -⟩ := forall_mem hbranch hx
      exact operand_kind h1 (hty.2 b hm).1
    · obtain ⟨b, -, hm, -, h2⟩ := forall_mem hbranch hx
      exact operand_type h2 (hty.2 b hm).2 h.formed
  | veto hn ht =>
    intro node Γ r hn' hΓ hc hb
    subst hc
    exact has_rule .veto (At.formed (e := _) ⟨hp, hP, hn', hΓ, hb⟩)
  | isVeto hn ht hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    obtain ⟨-, n, hna, hta⟩ := h.part (by rw [ht]; simp [parts]) hw ih
    rw [kind_type hty.1]
    exact has_rule (.isVeto hta) trivial
  | self hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    obtain ⟨d, hd, hl, ds, hbase, hmem⟩ := hty
    have hdef := hΓ.definitionIn
    rw [hd] at hdef
    have hw := h.formed
    rw [item_type hl, hbase] at hw ⊢
    refine .fits (.self hdef.symm) ⟨by simp, fun x hx => ?_⟩
      (.item (.inst (by simpa using mem_numbers.mpr hmem))) hw
    obtain rfl := Finset.mem_singleton.mp hx
    rw [definitions_length hP]
    exact hΓ.inside _ hdef.symm
  | project hn ht hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact project_typed hS hA ⟨hp, hP, hn, hΓ, hb⟩ ht hw ih
  | list hn ht hl hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    have ho := h.parts (by rw [ht]; simp [parts])
      (forall_of hl fun i a t h1 h2 => ⟨hw i a t h1 h2, ih i a t h1 h2⟩)
    obtain ⟨hlist, hle, hall⟩ := hty
    have hf := h.formed
    rw [list_type hlist] at hf ⊢
    refine .fits (.list fun t' ht' => ?_) hf (.list .same (by rw [← hl]; exact hle)) hf
    obtain ⟨a, ha, hoa⟩ := forall_mem ho ht'
    obtain ⟨n, hna, h1, -, h2⟩ := hall a ha
    have ta := operand_node hoa hna
    rw [item_type h1] at ta
    exact has_fits ta (.item (base_fits h2)) hf
  | each hn ht hop hl hb ihl ihb =>
    intro node Γ r hn' hΓ hc hbelow
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact each_typed ⟨hp, hP, hn, hΓ, hbelow⟩ ht hop hl ihl hb ihb
  | end' hn ht hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    have hty := (premises_term hp hn).2.2.2
    unfold Typed at hty
    rw [ht] at hty
    obtain ⟨n, hna, h1, h2, h3⟩ := hty
    have ta := operand_node (h.part (by rw [ht]; simp [parts]) hw ih) hna
    rw [list_type h1] at ta
    have hf := h.formed
    rw [item_type h2] at hf ⊢
    exact has_rule (.end (has_fits ta (.list (base_fits h3) le_rfl) hf)) hf
  | quantity hn ht ho =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact quantity_typed ⟨hp, hP, hn, hΓ, hb⟩ ht (by rw [ho]; exact .nil)
  | owned hn ht ho hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact quantity_typed ⟨hp, hP, hn, hΓ, hb⟩ ht (by rw [ho]; exact .cons ⟨hw, ih⟩ .nil)
  | magnitude hn ht hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact magnitude_typed ⟨hp, hP, hn, hΓ, hb⟩ ht hw ih
  | keep hn ht hl hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    obtain ⟨-, -, hwf, hty⟩ := premises_term hp hn
    unfold Typed at hty
    rw [ht] at hty
    obtain ⟨m, hm, hty⟩ := hty
    unfold WellFormedType at hwf
    rw [hm.2] at hwf
    rw [measure_type hm]
    exact keep_typed hP (measure_in hP hΓ hwf) (h.parts (by rw [ht]; simp [parts])
      (forall_of hl fun i a t h1 h2 => ⟨hw i a t h1 h2, ih i a t h1 h2⟩)) hty
  | fresh hn ht hl hw ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    obtain ⟨-, -, hwf, hty⟩ := premises_term hp hn
    unfold Typed at hty
    rw [ht] at hty
    obtain ⟨m, hm, rfl, hty⟩ := hty
    unfold WellFormedType at hwf
    rw [hm.2] at hwf
    rw [measure_type hm]
    exact fresh_typed hP hS hΓ hwf (h.parts (by rw [ht]; simp [parts])
      (forall_of hl fun i a t h1 h2 => ⟨hw i a t h1 h2, ih i a t h1 h2⟩)) .nil hty
  | freshOwned hn ht hl hωw hw ihω ih =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    have h : At p P _ _ Γ r := ⟨hp, hP, hn, hΓ, hb⟩
    obtain ⟨-, -, hwf, hty⟩ := premises_term hp hn
    unfold Typed at hty
    rw [ht] at hty
    obtain ⟨m, hm, rfl, hty⟩ := hty
    unfold WellFormedType at hwf
    rw [hm.2] at hwf
    rw [measure_type hm]
    have hω := h.part (by rw [ht]; simp [parts]) hωw ihω
    exact fresh_typed hP hS hΓ hwf (h.parts (by rw [ht]; simp +contextual [parts])
      (forall_of hl fun i a t h1 h2 => ⟨hw i a t h1 h2, ih i a t h1 h2⟩))
      (owner := some _) (ω := some _) (.cons hω .nil) hty
  | total hn ht ho hl hb ihl ihb =>
    intro node Γ r hn' hΓ hc hbelow
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact total_typed ⟨hp, hP, hn, hΓ, hbelow⟩ ht (.inl ⟨rfl, ho⟩) .nil hl ihl hb ihb
  | totalOwned hn ht ho hω hl hb ihω ihl ihb =>
    intro node Γ r hn' hΓ hc hbelow
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact total_typed ⟨hp, hP, hn, hΓ, hbelow⟩ ht (.inr ⟨_, rfl, ho⟩) (.cons ⟨hω, ihω⟩ .nil)
      hl ihl hb ihb
  | implicit hn ht =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact implicit_typed hS ⟨hp, hP, hn, hΓ, hb⟩ ht
  | apply hn ht hl h1 h2 h3 hl' h4 h5 ih2 ih3 ih5 =>
    intro node Γ r hn' hΓ hc hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    subst hc
    exact apply_typed hS ⟨hp, hP, hn, hΓ, hb⟩ ht
      (forall_of hl fun i a b ha hb => ⟨(h1 i a b ha hb).1, (h1 i a b ha hb).2,
        fun hx => ⟨h2 i a b ha hb hx, ih2 i a b ha hb hx⟩,
        fun hx d hd => ⟨h3 i a b ha hb hx d hd, ih3 i a b ha hb hx d hd⟩⟩)
      (forall_of hl' fun i a b ha hb => ⟨h4 i a b ha hb, h5 i a b ha hb, ih5 i a b ha hb⟩)

/-! ## The terms of a program -/

/-- The number of the parameters of a definition, or none of the root. -/
def countAtD (p : Program) : Option Nat → Nat
  | none => 0
  | some f => match p.definitions.val[f]? with
    | some d => d.parameters.val.length
    | none => 0

theorem count_at {f : Nat} {definition : Definition}
    (h : p.definitions.val[f]? = some definition) :
    countAtD p (some f) = definition.parameters.val.length := by
  simp only [countAtD, h]

/-- The term is written for a term of a scope of the definition, or of the root. -/
def Inside (p : Program) (d : Option Nat) (t : Meaning.Term) : Prop :=
  ∃ e node scope, WrittenTerm p (countAtD p d) e t ∧ p.terms.val[e.val]? = some node ∧
    p.scopes.val[node.scope.val]? = some scope ∧ (definitionOf scope).map (·.val) = d

theorem inside_scope {d : Option Nat} {e s : Usize} {t : Meaning.Term} {scope : Scope}
    (hs : p.scopes.val[s.val]? = some scope) (hd : (definitionOf scope).map (·.val) = d)
    (he : HasScope p e s) (hw : WrittenTerm p (countAtD p d) e t) : Inside p d t := by
  obtain ⟨node, hn, rfl, -⟩ := he
  exact ⟨e, node, scope, hw, hn, hs, hd⟩

/-- No application is in the term. -/
def Flat (t : Meaning.Term) : Prop := ∀ f n arguments providers,
  ¬ Meaning.Occurs t (.apply f n arguments providers)

theorem occurs_cases {t u : Meaning.Term} (h : Meaning.Occurs t u) :
    t = u ∨ ∃ s ∈ t.parts, Meaning.Occurs s u := by
  cases h with
  | self => exact .inl rfl
  | part hs h => exact .inr ⟨_, hs, h⟩

theorem path_flat : ∀ (t : Meaning.Term) (π : Meaning.Path), t.path = some π → Flat t
  | .project t label, π, hπ => by
    intro f n arguments providers h
    rcases occurs_cases h with h | ⟨s, hs, ho⟩
    · cases h
    · simp only [Meaning.Term.path, Option.map_eq_some_iff] at hπ
      obtain ⟨π', hπ', -⟩ := hπ
      rw [List.mem_singleton.mp hs] at ho
      exact path_flat t π' hπ' f n arguments providers ho
  | .self, _, _ | .parameter _, _, _ | .result _, _, _ | .binder _, _, _ => by
    intro f n arguments providers h
    rcases occurs_cases h with h | ⟨s, hs, -⟩
    · cases h
    · simp [Meaning.Term.parts] at hs
  | .boolean _, _, h | .number _, _, h | .ratio _, _, h | .text _, _, h | .date _ _, _, h
  | .time _ _, _, h | .instant, _, h | .primitive _ _, _, h | .junction _ _, _, h
  | .choose _ _, _, h | .veto _, _, h | .isVeto _, _, h | .apply _ _ _ _, _, h
  | .implicit _, _, h | .list _, _, h | .each _ _ _, _, h | .end _ _, _, h
  | .quantity _ _ _ _, _, h | .magnitude _ _ _, _, h | .keep _ _ _, _, h
  | .fresh _ _ _ _, _, h | .total _ _ _ _, _, h => by
    simp [Meaning.Term.path] at h

theorem quantity_flat (hp : Premises p) {count : Nat} {a : Usize} {t : Meaning.Term}
    (h : Specification.IsQuantity p a) (hw : WrittenTerm p count a t) : Flat t := by
  obtain ⟨node, q, hn, ht⟩ := h
  have hf := form_at hw hn
  have hty := (premises_term hp hn).2.2.2
  unfold Typed at hty
  rw [ht] at hf hty
  cases hf with
  | @quantity _ ω hω =>
    obtain ⟨m, -, -, -, -, hor⟩ := hty
    intro f n arguments providers ho
    rcases occurs_cases ho with ho | ⟨s, hs, ho⟩
    · cases ho
    · cases hq : q.owner with
      | none =>
        rw [hq] at hω
        cases ω with
        | none => simp [Meaning.Term.parts] at hs
        | some => cases hω
      | some o =>
        rw [hq] at hω hor
        obtain ⟨t', ht', hwo⟩ := single (a := o) hω
        simp only [Meaning.Term.parts, ht', List.mem_singleton] at hs
        rw [hs] at ho
        obtain ⟨π, -, -, hsp⟩ := hor
        exact path_flat _ _ (spelled hsp hwo) f n arguments providers ho

theorem literal_flat (hp : Premises p) {count : Nat} {a : Usize} {t : Meaning.Term}
    (h : LiteralTerm p a) (hw : WrittenTerm p count a t) : Flat t := by
  rcases h with h | ⟨node, es, x, y, hn, ht, he, hx, hy⟩
  · exact quantity_flat hp h hw
  · have hf := form_at hw hn
    rw [ht] at hf
    cases hf with
    | @primitive _ op _ ts ho hts =>
      rw [he] at hts
      obtain ⟨u, v, rfl, h1, h2⟩ := two hts
      intro f n arguments providers ho
      rcases occurs_cases ho with ho | ⟨s, hs, hsu⟩
      · cases ho
      · simp only [Meaning.Term.parts, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with hs | hs
        · rw [hs] at hsu
          exact quantity_flat hp hx h1 f n arguments providers hsu
        · rw [hs] at hsu
          exact quantity_flat hp hy h2 f n arguments providers hsu

/-- A part of a term of a definition is one, or has no application. -/
theorem inside_part (hp : Premises p) {d : Option Nat} {t u : Meaning.Term} (h : Inside p d t)
    (hu : u ∈ t.parts) : Inside p d u ∨ Flat u := by
  obtain ⟨e, node, scope, hw, hn, hs, hd⟩ := h
  have hf := form_at hw hn
  obtain ⟨⟨scope', hs', hparts, hsc⟩, -⟩ := premises_term hp hn
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  have part : ∀ {a u}, a ∈ parts node.term → WrittenTerm p (countAtD p d) a u →
      Inside p d u ∨ Flat u := fun ha hw => .inl (inside_scope hs hd (hparts _ ha) hw)
  have list : ∀ {es : List Usize} {ts : List Meaning.Term}, (∀ a ∈ es, a ∈ parts node.term) →
      List.Forall₂ (WrittenTerm p (countAtD p d)) es ts → u ∈ ts → Inside p d u ∨ Flat u := by
    intro es ts hes hts hu
    obtain ⟨a, ha, hw⟩ := forall_mem hts hu
    exact part (hes a ha) hw
  have body : ∀ {a : Each} {u}, node.term = .Each a → WrittenTerm p (countAtD p d) a.body u →
      Inside p d u ∨ Flat u := by
    intro a u ht hw
    rw [ht] at hsc
    obtain ⟨⟨d', hd', hsd⟩, -, hb, -⟩ := hsc
    exact .inl (inside_scope hsd (by rw [← hd, hd']; rfl) hb hw)
  generalize hterm : node.term = term at *
  cases hf with
  | primitive _ hts => exact list (fun a ha => ha) hts hu
  | junction hts => exact list (fun a ha => ha) hts hu
  | list hts => exact list (fun a ha => ha) hts hu
  | choose hd' hbs =>
    simp only [Meaning.Term.parts, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | ⟨x, hx, hu⟩
    · exact part (by simp [parts]) hd'
    · obtain ⟨b, hb, h1, h2⟩ := forall_mem hbs hx
      rcases hu with rfl | rfl
      · refine part ?_ h1
        simp only [parts, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨b, hb, by simp⟩
      · refine part ?_ h2
        simp only [parts, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨b, hb, by simp⟩
  | isVeto ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | project ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | end' ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | magnitude ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | quantity hω => exact list (fun a ha => ha) hω hu
  | keep _ hts => exact list (fun a ha => by simp [parts, ha]) hts hu
  | fresh _ hts hω =>
    rcases List.mem_append.mp hu with hu | hu
    · exact list (fun a ha => by simp only [parts, List.mem_append]; exact .inr ha) hω hu
    · exact list (fun a ha => by simp only [parts, List.mem_append]; exact .inl ha) hts hu
  | each _ hl hb =>
    simp only [Meaning.Term.parts, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact part (by simp [parts]) hl
    · exact body rfl hb
  | loose _ hl hb =>
    simp only [Meaning.Term.parts, Option.toList, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact part (by simp [parts]) hl
    · exact body rfl hb
  | @total a F o ω t b hop hω hl hb =>
    simp only [Meaning.Term.parts, Option.toList, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp only at hsc
      obtain ⟨-, -, -, -, hsc⟩ := hsc
      rw [hop] at hsc
      exact .inl (inside_scope hs hd hsc.2 hω)
    · exact part (by simp [parts]) hl
    · exact body rfl hb
  | @apply a args providers hargs hprov =>
    obtain ⟨-, ⟨hps, -⟩, callee, hc, hasc, -⟩ := hsc
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b, hb, hlit, -, h1, h2⟩ := forall_mem hargs hx
      obtain ⟨h3, h4, -⟩ := hasc b hb
      cases hxl : x.2.1 with
      | false =>
        rw [hlit, hxl] at h3
        exact .inl (inside_scope hs hd (by simpa using h3) (h1 hxl))
      | true =>
        exact .inr (literal_flat hp (h4 (hlit.trans hxl)) (h2 hxl callee hc))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b, hb, -, hw⟩ := forall_mem hprov hx
      exact .inl (inside_scope hs hd (hps b hb).1 hw)
  | _ => simp [Meaning.Term.parts] at hu

theorem inside_occurs (hp : Premises p) {d : Option Nat} {t : Meaning.Term} {f n : Nat}
    {arguments : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)}
    (ho : Meaning.Occurs t (.apply f n arguments providers)) (h : Inside p d t) :
    Inside p d (.apply f n arguments providers) := by
  generalize hu : Meaning.Term.apply f n arguments providers = u at ho
  induction ho with
  | self => exact h
  | part hs ho ih =>
    rcases inside_part hp h hs with h | h
    · exact ih h hu
    · subst hu
      exact absurd ho (h _ _ _ _)

/-- The terms of a definition, or of the root, are written for terms of its scopes. -/
theorem inside_terms (hp : Premises p) (hP : WrittenProgram p P) {d : Option Nat}
    {t : Meaning.Term} (h : t ∈ P.terms d) : Inside p d t := by
  cases d with
  | none =>
    obtain ⟨i, hi, hw⟩ := forall_mem hP.implicits h
    obtain ⟨g, hg, hgi⟩ := List.getElem_of_mem hi
    obtain ⟨u, rfl⟩ := exists_index p.implicits hg
    obtain ⟨hs, -⟩ := premises_implicit hp (g := u) (by rw [List.getElem?_eq_getElem hg, hgi])
    exact inside_scope (show p.scopes.val[(0#usize : Usize).val]? = some .Root from
      (premises_root hp).1.1) rfl hs hw
  | some f =>
    simp only [Meaning.Program.terms, List.mem_append, List.mem_flatMap] at h
    have definition_of : ∀ {D}, P.definitions[f]? = some D → ∃ (d : Usize) (definition : Definition),
        d.val = f ∧ p.definitions.val[d.val]? = some definition ∧
        WrittenDefinition p definition D := by
      intro D hD
      have hlt := (List.getElem?_eq_some_iff.mp hD).1
      rw [definitions_length hP] at hlt
      obtain ⟨u, rfl⟩ := exists_index p.definitions hlt
      obtain ⟨D', hD', hw⟩ := written_definition hP (List.getElem?_eq_getElem hlt)
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      exact ⟨u, _, rfl, List.getElem?_eq_getElem hlt, hw⟩
    rcases h with ⟨D, hD, h⟩ | ⟨units, hunits, s, hs, h⟩
    · obtain ⟨u, definition, rfl, hd, hw⟩ := definition_of (Option.mem_toList.mp hD)
      obtain ⟨⟨h1, h2, -, -, -, hps, hos, ⟨hbs, -⟩, -⟩, -⟩ := premises_definition hp hd
      have hcount := count_at hd
      rcases h with ((⟨q, hq, h⟩ | h) | h)
      · obtain ⟨x, hx, hwq⟩ := forall_mem hw.parameters hq
        obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
        obtain ⟨v, rfl⟩ := exists_index definition.parameters hi
        obtain ⟨-, -, hdef, hpred, -, hcond, -⟩ := hps v x (by rw [List.getElem?_eq_getElem hi, hix])
        rcases h with h | h
        · have hm := hwq.default
          rw [Option.mem_toList.mp h] at hm
          cases hdx : x.default with
          | none => rw [hdx] at hm; exact absurd hm id
          | some t' =>
            rw [hdx] at hm
            exact inside_scope h1 rfl (hdef t' hdx) (hcount ▸ hm)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
          obtain ⟨c', hc', -, hwc⟩ := forall_mem hwq.predicates hc
          exact inside_scope hpred rfl (hcond c' hc') (hcount ▸ hwc)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        obtain ⟨o, ho, -, hwo⟩ := forall_mem hw.results hq
        exact inside_scope h1 rfl (hos o ho) (hcount ▸ hwo)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        obtain ⟨b, hb, -, hwb⟩ := forall_mem hw.providers hq
        exact inside_scope h2 rfl (hbs b hb).1 (hcount ▸ hwb)
    · obtain ⟨family, hf, hall⟩ := forall_mem hP.families hunits
      obtain ⟨unit, hu, hws⟩ := forall_mem hall hs
      obtain ⟨i, hi, hif⟩ := List.getElem_of_mem hf
      obtain ⟨v, rfl⟩ := exists_index p.families hi
      have hfam := hp (.Family v)
      simp only [failing, List.getElem?_eq_getElem hi, hif] at hfam
      obtain ⟨hfs, -, -⟩ := firstOf_all hfam
      generalize hsc : unit.scale = scale at hws
      cases hws with
      | literal => simp at h
      | @dynamic ds xs hds =>
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at h
        obtain ⟨x, ⟨hx, rfl⟩, rfl⟩ := h
        obtain ⟨y, hy, hy1, definition, hdef, hwy⟩ := forall_mem hds hx
        obtain ⟨-, hscoped, -⟩ := hfs unit hu ds hsc
        obtain ⟨definition', hdef', hscope⟩ := hscoped y hy
        rw [hdef] at hdef'
        obtain rfl := Option.some.inj hdef'
        obtain ⟨⟨h1, -⟩, -⟩ := premises_definition hp hdef
        rw [← hy1]
        exact inside_scope h1 rfl hscope (count_at hdef ▸ hwy)

/-- An application of a program is written for a term that is one. -/
theorem applies_node (hp : Premises p) (hP : WrittenProgram p P) {d : Option Nat} {f n : Nat}
    {arguments : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)}
    (h : Meaning.Applies P d f n arguments providers) :
    Inside p d (.apply f n arguments providers) := by
  obtain ⟨t, ht, ho⟩ := h
  exact inside_occurs hp ho (inside_terms hp hP ht)

/-! ## The ranking has what binds implicit parameters -/

theorem apply_form {count : Nat} {a : Usize} {t : Meaning.Term} (h : IsApply p a)
    (hw : WrittenTerm p count a t) : ∃ f n arguments providers,
      t = .apply f n arguments providers := by
  obtain ⟨node, application, hn, ht⟩ := h
  have hf := form_at hw hn
  rw [ht] at hf
  cases hf
  exact ⟨_, _, _, _, rfl⟩

theorem applied_is (hp : Premises p) (hP : WrittenProgram p P) : AppliedIs p P := by
  intro g i hi ha t hb
  have bound : ∀ {count : Nat} {b : Usize} {h : Usize}, h.val = g →
      BoundBelow p (rankingOf p) b h → WrittenTerm p count b t →
      ∃ f n arguments providers, t = Meaning.Term.apply f n arguments providers := by
    rintro count b h rfl ⟨j, hj, -, happ⟩ hw
    rw [hi] at hj
    obtain rfl := Option.some.inj hj
    exact apply_form (happ ha) hw
  cases hb with
  | root ht =>
    have hlt := (List.getElem?_eq_some_iff.mp ht).1
    rw [implicits_length hP] at hlt
    obtain ⟨u, rfl⟩ := exists_index p.implicits hlt
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.implicits
    obtain ⟨-, hbound, -⟩ := premises_implicit hp (List.getElem?_eq_getElem hlt)
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp ht
    exact bound rfl hbound (hget u.val hlt hlt')
  | definition hD hx =>
    obtain ⟨definition, hd, hw⟩ := forall_mem hP.definitions hD
    obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd
    obtain ⟨u, rfl⟩ := exists_index p.definitions hk
    obtain ⟨-, ⟨-, hr⟩, -⟩ := premises_definition hp (d := u) (definition := definition)
      (by rw [List.getElem?_eq_getElem hk, hkd])
    obtain ⟨b, hb, hbx, hwb⟩ := forall_mem hw.providers hx
    exact bound hbx (hr b hb) hwb
  | application h hx =>
    obtain ⟨e, node, scope, hw, hn, -⟩ := applies_node hp hP h
    obtain ⟨node', a, hn', ht, -, -, -, hprov⟩ := written_apply hw
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain ⟨-, ⟨-, hrk⟩, -⟩ := premises_term hp hn
    rw [ht] at hrk
    obtain ⟨b, hb, hbx, hwb⟩ := forall_mem hprov hx
    exact bound hbx (hrk.1 b hb) hwb

/-! ## Programs -/

theorem ranked_formed {T : Meaning.Ty} {R : Option Meaning.Ranking} {b : Bool}
    {L : Meaning.Ranking → Meaning.Level} (h : Meaning.WellFormed P Γ T) :
    Meaning.WellFormed P (Γ.ranked R b L) T :=
  type_more (Γ := Γ) (Γ' := Γ.ranked R b L) rfl le_rfl h

theorem formed_ranked {T : Meaning.Ty} {R : Option Meaning.Ranking} {b : Bool}
    {L : Meaning.Ranking → Meaning.Level} (h : Meaning.WellFormed P (Γ.ranked R b L) T) :
    Meaning.WellFormed P Γ T :=
  type_more (Γ := Γ.ranked R b L) (Γ' := Γ) rfl le_rfl h

/-- A term of a scope of the program that fits a type has it, read just above it. -/
theorem term_typed (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {s a : Usize} {t : Meaning.Term} (hΓ : ScopeIs p P s Γ r) (hs : HasScope p a s)
    (hb : (low p a).Below r.level) (hw : WrittenTerm p (countOf p Γ) a t) :
    OperandIs p P S Γ a t :=
  part_typed hΓ hs hb hw (typed hp hP hS (applied_is hp hP) hw)

/-- A term of a definition is typed below a rank that its rank is below. -/
theorem typed_below (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {d : Usize} {definition : Definition} (hd : p.definitions.val[d.val]? = some definition)
    {a : Usize} {t : Meaning.Term} {T : Ty} (hs : HasScope p a definition.scope)
    (hT : Specification.HasType p a T) (hw : WrittenTerm p definition.parameters.val.length a t)
    (hwf : Meaning.WellFormed P (.of d.val) (writtenType definition.parameters.val.length T))
    {rank : Meaning.Ranking → Nat} (hr : (levelAt p a).rank.val < rank (ranks p)) :
    Meaning.TypedBelow P S (some (ranks p)) (.of d.val) false rank t
      (writtenType definition.parameters.val.length T) := by
  refine ⟨high p a, fun R hR => ?_, ?_⟩
  · obtain rfl := Option.some.inj hR
    exact hr
  · have hΓ := definition_scope (P := P) hp hd (high p a)
    have hc : countOf p ((Meaning.Scope.of d.val).ranked (some (ranks p)) false
        fun _ => high p a) = definition.parameters.val.length := count_of hd rfl
    have ho := term_typed hp hP hS hΓ hs (below_high a) (by rw [hc]; exact hw)
    have := operand_type ho hT (by rw [hc]; exact ranked_formed hwf)
    rwa [hc] at this

theorem formed_of (hp : Premises p) (hP : WrittenProgram p P) {d : Usize}
    {definition : Definition} (hd : p.definitions.val[d.val]? = some definition) {T : Ty}
    (hT : WellFormedType p definition.scope T) :
    Meaning.WellFormed P (.of d.val) (writtenType definition.parameters.val.length T) := by
  have := well_formed hP (definition_scope (P := P) hp hd ⟨0, 0⟩) hT
  rw [count_of hd rfl] at this
  exact formed_ranked this

theorem rows_of {c : Nat} {T : Ty} {d : Usize} (h : rowDefinition T = some d) :
    Meaning.RowsOf (writtenType c T) d.val := by
  unfold rowDefinition at h
  split at h
  · next n d' hl hb =>
    obtain rfl := Option.some.inj h
    rw [list_type (by simp [hl]), hb]
    exact .row
  · next n ds hl hb =>
    split at h
    · next d' hds =>
      obtain rfl := Option.some.inj h
      rw [list_type (by simp [hl]), hb]
      simp only [writtenBase, hds, numbersOf, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq]
      exact .inst
    · simp at h
  · simp at h

theorem definition_of_rows {c : Nat} {T : Ty} {d : Nat}
    (hn : ∀ ds, T.list ≠ none → T.base = .Instance ds → ds.val.Nodup)
    (h : Meaning.RowsOf (writtenType c T) d) : (rowDefinition T).map (·.val) = some d := by
  have hl : T.list ≠ none := by
    intro hl
    rw [item_type hl] at h
    cases h
  rw [list_type hl] at h
  unfold rowDefinition
  generalize hE : T.base = E at *
  cases hT : T.list with
  | none => exact absurd hT hl
  | some n =>
    generalize hm : lengthOf T = m at h
    generalize hb : writtenBase c E = B at h
    cases h with
    | row =>
      cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.row.injEq] at hb
      simp [hb]
    | inst =>
      cases E <;> simp only [writtenBase, reduceCtorEq, Meaning.Base.inst.injEq] at hb
      next ds =>
        have hnd := hn ds hl rfl
        have hall : ∀ x ∈ ds.val, x.val = d := by
          intro x hx
          have := mem_numbers.mpr hx
          rw [hb] at this
          exact Finset.mem_singleton.mp this
        have hmem : d ∈ numbersOf ds.val := by rw [hb]; simp
        obtain ⟨x, hx, hxd⟩ := mem_numbers'.mp hmem
        cases hds : ds.val with
        | nil => rw [hds] at hx; simp at hx
        | cons y ys =>
          rw [hds] at hall hnd
          cases ys with
          | nil => simp [hds, hall y (by simp)]
          | cons z zs =>
            have hyz : y = z := UScalar.eq_of_val_eq
              ((hall y (by simp)).trans (hall z (by simp)).symm)
            rw [hyz] at hnd
            simp at hnd

theorem given_node (hp : Premises p) {d x : Usize} {definition : Definition} {q : Parameter}
    (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some q) :
    ∃ node scope, p.terms.val[q.term.val]? = some node ∧ node.term = .Parameter x ∧
      p.scopes.val[node.scope.val]? = some scope ∧ scopeParameter p scope x = some q := by
  obtain ⟨⟨h1, -, -, -, -, hps, -⟩, -⟩ := premises_definition hp hd
  obtain ⟨⟨node, hn, hs, ht⟩, -⟩ := hps x q hx
  refine ⟨node, _, hn, ht, by rw [hs]; exact h1, ?_⟩
  simp only [scopeParameter, hd, Option.bind_eq_bind, Option.bind_some, hx]

/-- What the own term of a parameter and that of its request value are above. -/
theorem parameter_ranked (hp : Premises p) {d x : Usize} {definition : Definition}
    {q : Parameter} (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some q) :
    (levelAt p q.given).rank.val < (levelAt p q.term).rank.val ∧
    (∀ t, q.default = some t → (levelAt p t).rank.val < (levelAt p q.term).rank.val) ∧
    (∀ c ∈ q.predicates.val, (low p c.condition).Below (low p q.term)) ∧
    (∀ o, q.owner = some o → (low p o).Below (low p q.given)) ∧
    ∀ m, measureOf q.declared = some m → IsBy m.owned → ∀ u ∈ m.units.val,
      UnitRanked p (rankingOf p) m.family u (levelAt p q.given).rank := by
  obtain ⟨node, scope, hn, ht, hs, hq⟩ := given_node hp hd hx
  obtain ⟨-, ⟨-, hrk⟩, -⟩ := premises_term hp hn
  rw [ht] at hrk
  obtain ⟨scope', q', hs', hq', h1, h2, h3⟩ := hrk
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  rw [hq] at hq'
  obtain rfl := Option.some.inj hq'
  obtain ⟨⟨hsc, -, -, -, -, hps, -⟩, -⟩ := premises_definition hp hd
  obtain ⟨-, ⟨gnode, hg, hgs, hgt⟩, -⟩ := hps x q hx
  obtain ⟨-, ⟨-, hrk⟩, -⟩ := premises_term hp hg
  rw [hgt] at hrk
  obtain ⟨scope', q', hs', hq', h4, h5⟩ := hrk
  rw [hgs, hsc] at hs'
  obtain rfl := Option.some.inj hs'
  simp only [scopeParameter, hd, Option.bind_eq_bind, Option.bind_some, hx] at hq'
  obtain rfl := Option.some.inj hq'
  exact ⟨rank_below h1, fun t ht => rank_below (h2 t ht), fun c hc => low_below (h3 c hc),
    fun o ho => low_below (h4 o ho), h5⟩

/-- The scope of the predicates of a parameter. -/
theorem predicate_scope (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {d x : Usize} {definition : Definition} {q : Parameter}
    (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some q) :
    ScopeIs p P q.scope
      ((Meaning.Scope.predicate d.val (S.parameter d.val x.val)).ranked (some (ranks p)) false
        (·.parameter d.val x.val))
      ⟨ranks p, [((ranks p).parameter d.val x.val).rank], false,
        (ranks p).parameter d.val x.val⟩ := by
  obtain ⟨⟨-, -, -, -, -, hps, -⟩, ⟨hvs, -⟩, hct, -⟩ := premises_definition hp hd
  obtain ⟨-, -, -, hsc, hone, -⟩ := hps x q hx
  have hm := List.mem_of_getElem? hx
  obtain ⟨⟨hwf, -⟩, -, -, -, ⟨w, hw, hsub⟩, -⟩ := hct q hm
  obtain ⟨v, l, hv, hl, hle⟩ := hvs q hm
  have hΓd : countOf p ((Meaning.Scope.predicate d.val (S.parameter d.val x.val)).ranked
      (some (ranks p)) false (·.parameter d.val x.val)) = definition.parameters.val.length :=
    count_of hd rfl
  have hSx := hS.parameter _ _ _ _ hd hx
  refine ⟨⟨_, hsc, rfl, fun _ => rfl, rfl, fun _ h => (Scope.noConfusion h), rfl, ?_⟩, ?_, rfl,
    by rw [hone]; rfl, ?_, ?_⟩
  · intro k b hk
    cases k with
    | succ k => simp at hk
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      left
      rw [hv]
      refine ⟨v, rfl, ?_⟩
      rw [← hk, ranks_parameter hd hx]
      simp only [low, levelAt_eq hl]
      exact hle
  · intro d' hd'
    obtain rfl := Option.some.inj hd'
    exact (List.getElem?_eq_some_iff.mp hd).1
  · intro k T w' hT hw'
    rw [hΓd]
    rw [hw] at hw'
    cases k with
    | succ k => simp at hw'
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw'
      simp only [Meaning.Scope.ranked, Meaning.Scope.predicate, List.getElem?_cons_zero,
        Option.some.injEq] at hT
      rw [← hT, ← hw', hSx]
      exact type_fits hsub
  · intro k T hT
    cases k with
    | succ k => simp [Meaning.Scope.ranked, Meaning.Scope.predicate] at hT
    | zero =>
      simp only [Meaning.Scope.ranked, Meaning.Scope.predicate, List.getElem?_cons_zero,
        Option.some.injEq] at hT
      rw [← hT, hSx]
      exact ranked_formed (type_more (Γ := .of d.val) (Γ' := .predicate d.val _) rfl
        (Nat.zero_le _) (formed_of hp hP hd hwf))

/-- The definitions of the instances of a list parameter are a set: none is listed twice. -/
def RowsListed (p : Program) : Prop := ∀ definition ∈ p.definitions.val,
  ∀ x ∈ definition.parameters.val, ∀ ds, x.declared.list ≠ none → x.declared.base = .Instance ds →
  ds.val.Nodup

theorem parameter_fits (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hrows : RowsListed p) {d x : Usize} {definition : Definition} {q : Parameter}
    (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some q) {q' : Meaning.Parameter}
    (hw : WrittenParameter p definition.parameters.val.length q q') :
    Meaning.ParameterFits P S (some (ranks p)) d.val x.val q'
      (writtenType definition.parameters.val.length q.declared) := by
  have hm := List.mem_of_getElem? hx
  obtain ⟨-, -, hct, -⟩ := premises_definition hp hd
  obtain ⟨⟨hwf, -⟩, -, hown, -⟩ := hct q hm
  have hmeasure := hw.measure
  have hmt := measured_type definition.parameters.val.length q.declared
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw.list]
    cases hl : q.declared.list with
    | none => simp [item_type hl]
    | some n => simp [list_type (T := q.declared) (by simp [hl])]
  · intro n
    rw [← hw.rows]
    constructor
    · intro h
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
      exact rows_of hd'
    · exact definition_of_rows fun ds => hrows definition (List.mem_of_getElem? hd) q hm ds
  · intro hn
    rw [hmt] at hn
    rw [Option.map_eq_none_iff.mp hn] at hmeasure
    cases hq : q'.measure with
    | none => rfl
    | some => rw [hq] at hmeasure; exact absurd hmeasure id
  · intro m hmm ho
    rw [hmt] at hmm
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hmm
    rw [hm'] at hmeasure
    have hnone := (hown m' hm').2 (by
      rintro ⟨π, hπ⟩
      exact ho (writtenPath definition.parameters.val.length π) (numbersOf π.definitions.val)
        (by simp only [writtenMeasure, hπ, writtenOrigin]))
    cases hq : q'.measure with
    | none => rw [hq] at hmeasure; exact absurd hmeasure id
    | some y =>
      obtain ⟨F, ω⟩ := y
      rw [hq] at hmeasure
      obtain ⟨hF, hω⟩ := hmeasure
      rw [hnone] at hω
      cases ω with
      | none => simp only [writtenMeasure, ← hF]
      | some t => exact absurd hω id
  · intro m π ds hmm ho
    rw [hmt] at hmm
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hmm
    rw [hm'] at hmeasure
    simp only [writtenMeasure] at ho ⊢
    cases hmo : m'.owned with
    | None => rw [hmo] at ho; cases ho
    | Several => rw [hmo] at ho; cases ho
    | By π' =>
      rw [hmo] at ho
      simp only [writtenOrigin, Meaning.Origin.one.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      obtain ⟨o, hoq, hos, hsp⟩ := (hown m' hm').1 π' hmo
      cases hq : q'.measure with
      | none => rw [hq] at hmeasure; exact absurd hmeasure id
      | some y =>
        obtain ⟨F, ω⟩ := y
        rw [hq] at hmeasure
        obtain ⟨hF, hω⟩ := hmeasure
        rw [hoq] at hω
        cases ω with
        | none => exact absurd hω id
        | some t =>
          obtain ⟨hr1, -, -, hr2, hr3⟩ := parameter_ranked hp hd hx
          have hΓ := definition_scope (P := P) hp hd (low p q.given)
          have hc : countOf p ((Meaning.Scope.of d.val).ranked (some (ranks p)) false
              fun _ => low p q.given) = definition.parameters.val.length := count_of hd rfl
          have hopd := term_typed hp hP hS hΓ hos (hr2 o hoq) (by rw [hc]; exact hω)
          have hm3 : MeasureIn p definition.scope m' := by
            unfold WellFormedType at hwf
            unfold measureOf at hm'
            split at hm'
            · next hb =>
              obtain rfl := Option.some.inj hm'
              rw [hb] at hwf
              exact hwf
            · next hb =>
              obtain rfl := Option.some.inj hm'
              rw [hb] at hwf
              exact hwf
            · simp at hm'
          obtain ⟨h1, h2⟩ := owner_spells hopd hsp (path_definitions hP hm3 hmo)
          rw [hc] at h1
          refine ⟨t, by rw [← hF], h1, low p q.given, fun R hR => ?_, h2⟩
          obtain rfl := Option.some.inj hR
          refine ⟨?_, fun n hn => ?_⟩
          · rw [ranks_parameter hd hx]
            exact hr1
          · obtain ⟨u, hu, rfl⟩ := mem_numbers'.mp hn
            exact unit_below hP (hr3 m' hm' ⟨π', hmo⟩ u hu) le_rfl

theorem parameter_typed (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hrows : RowsListed p) {d x : Usize} {definition : Definition} {q : Parameter}
    (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some q) {q' : Meaning.Parameter}
    (hw : WrittenParameter p definition.parameters.val.length q q') :
    Meaning.ParameterTyped P S (some (ranks p)) d.val x.val q' (S.parameter d.val x.val) := by
  have hm := List.mem_of_getElem? hx
  have hSx := hS.parameter _ _ _ _ hd hx
  have hscope := predicate_scope hp hP hS hd hx
  rw [hSx] at hscope ⊢
  obtain ⟨⟨-, -, -, -, -, hps, -⟩, -, hct, -⟩ := premises_definition hp hd
  obtain ⟨-, -, hds, -, -, hcs, -⟩ := hps x q hx
  obtain ⟨⟨hwf, hidx⟩, hrow, hown, -, -, -, -, hdt, hpt⟩ := hct q hm
  obtain ⟨-, hr1, hr2, -⟩ := parameter_ranked hp hd hx
  refine ⟨formed_of hp hP hd hwf, ?_, ?_, parameter_fits hp hP hS hrows hd hx hw, ?_, ?_⟩
  · intro n hn
    rw [type_base] at hn
    cases hE : q.declared.base <;> rw [hE] at hn <;>
      simp only [writtenBase, reduceCtorEq, Meaning.Base.row.injEq] at hn
    next d' =>
      rcases hrow with hrow | ⟨hl, hdef⟩
      · exact absurd hE (hrow d')
      · refine ⟨?_, ?_⟩
        · rw [list_type hl, hE, ← hn]
          exact .row
        · have := hw.default
          rw [hdef] at this
          cases hq : q'.default with
          | none => rfl
          | some t => rw [hq] at this; exact absurd this id
  · intro ds ps n hn
    rw [type_base] at hn
    cases hE : q.declared.base <;> rw [hE] at hn <;>
      simp only [writtenBase, reduceCtorEq] at hn
    exact hidx _ hE
  · intro t ht
    have := hw.default
    rw [ht] at this
    cases hq : q.default with
    | none => rw [hq] at this; exact absurd this id
    | some t' =>
      rw [hq] at this
      refine typed_below hp hP hS hd (hds t' hq) (hdt t' hq) this (formed_of hp hP hd hwf) ?_
      rw [ranks_parameter hd hx]
      exact hr1 t' hq
  · intro c hc
    obtain ⟨c', hc', -, hwc⟩ := forall_mem hw.predicates hc
    refine operand_kind (k := .Boolean) (term_typed hp hP hS hscope (hcs c' hc') ?_ ?_) (hpt c' hc')
    · show (low p c'.condition).Below ((ranks p).parameter d.val x.val)
      rw [ranks_parameter hd hx]
      exact hr2 c' hc'
    · rw [count_of hd rfl]
      exact hwc

theorem definition_typed (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hrows : RowsListed p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {D : Meaning.Definition}
    (hw : WrittenDefinition p definition D) :
    Meaning.DefinitionTyped P S (some (ranks p)) d.val D := by
  obtain ⟨⟨h1, h2, -, -, hlabels, -, hos, ⟨hbs, hsorted⟩, -⟩, ⟨-, hbr⟩, hct, hot, hbt⟩ :=
    premises_definition hp hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 := forall_map (f := fun q : Parameter => q.label.val) hw.parameters
      fun a b hab => hab.label
    have e2 := forall_map (f := fun q : Outlet => q.label.val) hw.results fun a b hab => hab.1
    rw [← e1, ← e2]
    have := hlabels.map (f := fun u : Usize => u.val) fun a b h => UScalar.eq_of_val_eq h
    simpa only [fields, List.map_append, List.map_map, Function.comp_def] using this
  · intro x q hx
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    rw [← hw.parameters.length_eq] at hlt
    obtain ⟨u, rfl⟩ := exists_index definition.parameters hlt
    obtain ⟨q', hq', hwq⟩ := written_parameter hw (List.getElem?_eq_getElem hlt)
    rw [hx] at hq'
    obtain rfl := Option.some.inj hq'
    exact parameter_typed hp hP hS hrows hd (List.getElem?_eq_getElem hlt) hwq
  · intro n q hn
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    rw [← hw.results.length_eq] at hlt
    have ho := List.getElem?_eq_getElem hlt
    obtain ⟨q', hq', -, hwq⟩ := written_result hw ho
    rw [hn] at hq'
    obtain rfl := Option.some.inj hq'
    have hmo := List.mem_of_getElem? ho
    obtain ⟨hwf, hT⟩ := hot _ hmo
    rw [hS.result _ _ _ _ hd ho]
    have hf := formed_of hp hP hd hwf
    refine ⟨hf, ?_⟩
    have hΓ := definition_scope (P := P) hp hd ((ranks p).result d.val n)
    have hc : countOf p ((Meaning.Scope.of d.val).ranked (some (ranks p)) false
        fun _ => (ranks p).result d.val n) = definition.parameters.val.length := count_of hd rfl
    have hopd := term_typed hp hP hS hΓ (hos _ hmo)
      (by
        show (low p _).Below ((ranks p).result d.val n)
        rw [ranks_result hd ho]
        exact below_high _) (by rw [hc]; exact hwq)
    have := operand_type hopd hT (by rw [hc]; exact ranked_formed hf)
    rw [hc] at this
    exact this
  · rw [← forall_map (f := fun b : Provider => b.implicit.val) hw.providers fun b x hbx => hbx.1]
    exact sorted_nodup hsorted
  · intro x hx
    obtain ⟨b, hb, hbx, hwb⟩ := forall_mem hw.providers hx
    obtain ⟨hsb, i, hi, hfix⟩ := hbs b hb
    obtain ⟨i', hi', hT⟩ := hbt b hb
    rw [hi] at hi'
    obtain rfl := Option.some.inj hi'
    obtain ⟨-, -, hfree, hwf, -⟩ := premises_implicit hp hi
    obtain ⟨j, hj, hlt, -⟩ := hbr b hb
    rw [← hbx]
    refine ⟨?_, fun hfixed => ?_, high p b.term, fun R hR => ?_, ?_⟩
    · rw [implicits_length hP]
      exact (List.getElem?_eq_some_iff.mp hi).1
    · have := (hS.fixed _ _ hi).mp hfixed
      rw [hfix] at this
      cases this
    · obtain rfl := Option.some.inj hR
      show (high p b.term).rank < (ranks p).implicit b.implicit.val
      rw [ranks_implicit hj]
      exact rank_below hlt
    · have hΓ := provider_scope (P := P) hp hd (high p b.term)
      have hc : countOf p ((Meaning.Scope.of d.val).ranked (some (ranks p)) true
          fun _ => high p b.term) = definition.parameters.val.length := count_of hd rfl
      have hopd := term_typed hp hP hS hΓ hsb (below_high _) (by rw [hc]; exact hwb)
      have hf := free_in (Γ' := (Meaning.Scope.of d.val).ranked (some (ranks p)) true
        fun _ => high p b.term) (free_type hfree)
        (well_formed hP (root_scope (P := P) hp ⟨0, 0⟩) hwf)
      rw [pathless_count (c' := definition.parameters.val.length) hfree.2] at hf
      have := operand_type hopd hT (by rw [hc]; exact hf)
      rw [hc] at this
      rw [hS.implicit _ _ hi, pathless_count (c' := definition.parameters.val.length) hfree.2]
      exact this

theorem scale_typed (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {F u : Nat} {scale : Meaning.Scale} (h : P.unit F u = some scale) :
    Meaning.ScaleTyped P S (some (ranks p)) F u scale := by
  obtain ⟨units, hF, hu⟩ : ∃ units, P.families[F]? = some units ∧ units[u]? = some scale := by
    simpa only [Meaning.Program.unit, Option.bind_eq_bind, Option.bind_eq_some_iff] using h
  have hF' := (List.getElem?_eq_some_iff.mp hF).1
  rw [families_length hP] at hF'
  obtain ⟨f, rfl⟩ := exists_index p.families hF'
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.families
  obtain ⟨hF'', rfl⟩ := List.getElem?_eq_some_iff.mp hF
  have hfam := hp (.Family f)
  have hff := List.getElem?_eq_getElem hF'
  simp only [failing, hff] at hfam
  obtain ⟨hfs, ⟨rs, hrs, hfr⟩, hft⟩ := firstOf_all hfam
  have hall := hget f.val hF' hF''
  simp only [List.get_eq_getElem] at hall
  obtain ⟨hulen, huget⟩ := List.forall₂_iff_get.mp hall
  obtain ⟨hu', rfl⟩ := List.getElem?_eq_some_iff.mp hu
  have hu3 : u < (p.families.val[f.val]).units.val.length := by omega
  have hws := huget u hu3 hu'
  simp only [List.get_eq_getElem] at hws
  have hmem : (p.families.val[f.val]).units.val[u] ∈ (p.families.val[f.val]).units.val :=
    List.getElem_mem _
  have hty := hft _ hmem
  generalize hsc : (p.families.val[f.val]).units.val[u].scale = sc at hws
  rw [hsc] at hty
  generalize P.families[f.val][u] = scale' at hws ⊢
  cases hws with
  | literal => exact ⟨hty.2, fits_iff_meaning.mp (exact_fits hty.1)⟩
  | @dynamic ds xs hds =>
    obtain ⟨hne, hscoped, hsorted⟩ := hfs _ hmem ds hsc
    obtain ⟨rank, hrank, hbelow⟩ := hfr u _ (List.getElem?_eq_getElem hu3) ds hsc
    have hnamed := forall_map (f := fun x : Declarer => x.definition.val) hds fun a b hab => hab.1
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      cases hd0 : ds.val with
      | nil => exact hne hd0
      | cons => rw [hd0] at hds; cases hds
    · rw [← hnamed]
      exact sorted_nodup hsorted
    · intro x hx
      obtain ⟨y, hy, hy1, definition, hdef, hwy⟩ := forall_mem hds hx
      obtain ⟨definition', hdef', hscope⟩ := hscoped y hy
      rw [hdef] at hdef'
      obtain rfl := Option.some.inj hdef'
      rw [← hy1]
      refine ⟨by rw [definitions_length hP]; exact (List.getElem?_eq_some_iff.mp hdef).1, ?_⟩
      obtain ⟨node, hn, hk⟩ := hty y hy
      have := typed_below (S := S) (T := ⟨none, .Number⟩) (rank := (·.unit f.val u)) hp hP hS hdef
        hscope ⟨node, hn, by
          unfold kindOfType at hk
          split at hk
          · next hl =>
            refine ⟨by rw [hl]; trivial, ?_⟩
            generalize node.ty.base = E at *
            cases E <;> simp only [baseKind, Option.some.injEq, reduceCtorEq] at hk
            exact .number
          · simp at hk⟩ hwy trivial ?_
      · exact this
      · show (levelAt p y.term).rank.val < (ranks p).unit f.val u
        simp only [ranks, hrs, Option.bind_some, hrank]
        exact rank_below (hbelow y hy)

theorem instances_given (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hrows : RowsListed p) : Meaning.InstancesGiven P S := by
  intro f D x q ds hD hx hT
  have hlt := (List.getElem?_eq_some_iff.mp hD).1
  rw [definitions_length hP] at hlt
  obtain ⟨d, rfl⟩ := exists_index p.definitions hlt
  have hd := List.getElem?_eq_getElem hlt
  obtain ⟨D', hD', hw⟩ := written_definition hP hd
  rw [hD] at hD'
  obtain rfl := Option.some.inj hD'
  have hxlt := (List.getElem?_eq_some_iff.mp hx).1
  rw [← hw.parameters.length_eq] at hxlt
  obtain ⟨y, rfl⟩ := exists_index _ hxlt
  have hy := List.getElem?_eq_getElem hxlt
  obtain ⟨q', hq', hwq⟩ := written_parameter hw hy
  rw [hx] at hq'
  obtain rfl := Option.some.inj hq'
  rw [hS.parameter _ _ _ _ hd hy] at hT
  generalize (p.definitions.val[d.val]).parameters.val[y.val] = parameter at *
  have hinst : IsInstanceType parameter.declared := by
    cases hl : parameter.declared.list with
    | some n => rw [list_type (by simp [hl])] at hT; cases hT
    | none =>
      rw [item_type hl] at hT
      refine ⟨hl, ?_⟩
      generalize parameter.declared.base = E at *
      cases E <;> simp only [writtenBase, Meaning.Ty.item.injEq, reduceCtorEq] at hT
      exact ⟨_, rfl⟩
  by_cases hdef : parameter.default = none
  · right
    have provided : ∀ {arguments}, Provided (p.definitions.val[d.val]) arguments →
        argumentOf arguments y ≠ none := fun h =>
      (h y parameter hy).resolve_right fun h => h.elim (absurd hdef) (absurd hinst)
    refine ⟨?_, ?_, ?_⟩
    · intro d' n arguments providers happ
      obtain ⟨e, node, scope, hwe, hn, -⟩ := applies_node hp hP happ
      obtain ⟨node', a, hn', ht, ha, -, hargs, -⟩ := written_apply hwe
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      have hty := (premises_term hp hn).2.2.2
      unfold Typed at hty
      rw [ht] at hty
      obtain ⟨-, -, callee, hc, hpr, -⟩ := hty
      rw [ha, hd] at hc
      obtain rfl := Option.some.inj hc
      have hsome := provided hpr
      cases hb : argumentOf a.arguments.val y with
      | none => exact absurd hb hsome
      | some b =>
        unfold argumentOf at hb
        have h1 := List.find?_some hb
        simp only [decide_eq_true_eq] at h1
        obtain ⟨z, hz, -, hbz, -⟩ := forall_mem' hargs (List.mem_of_find?_eq_some hb)
        rw [← h1, hbz]
        exact List.mem_map_of_mem hz
    · intro f' D' z hD' hz hro
      have hlt' := (List.getElem?_eq_some_iff.mp hD').1
      rw [definitions_length hP] at hlt'
      obtain ⟨d', rfl⟩ := exists_index p.definitions hlt'
      have hd' := List.getElem?_eq_getElem hlt'
      obtain ⟨D'', hD'', hw'⟩ := written_definition hP hd'
      rw [hD'] at hD''
      obtain rfl := Option.some.inj hD''
      rw [← hw'.parameters.length_eq] at hz
      have hz' := List.getElem?_eq_getElem hz
      rw [hS.parameter _ _ _ _ hd' hz'] at hro
      have hmz := List.mem_of_getElem? hz'
      have hrd := definition_of_rows (fun ds => hrows _ (List.mem_of_getElem? hd') _ hmz ds) hro
      obtain ⟨c, hc, hcd⟩ := Option.map_eq_some_iff.mp hrd
      obtain rfl : c = d := UScalar.eq_of_val_eq hcd
      obtain ⟨-, -, hct, -⟩ := premises_definition hp hd'
      obtain ⟨-, -, -, hrp, -⟩ := hct _ hmz
      obtain ⟨callee, hcallee, hpr⟩ := hrp c hc
      rw [hd] at hcallee
      obtain rfl := Option.some.inj hcallee
      exact provided hpr rfl
    · intro hroot
      obtain ⟨-, definition, hdr, hpr⟩ := premises_root hp
      rw [← hP.root] at hroot
      rw [← hroot, hd] at hdr
      obtain rfl := Option.some.inj hdr
      exact provided hpr rfl
  · left
    intro hq
    have := hwq.default
    rw [hq] at this
    cases hdd : parameter.default with
    | none => exact hdef hdd
    | some t => rw [hdd] at this; exact this

/-- 6.4, 6.5: the program is well typed and ranked, when its names are those of occurrences. -/
theorem typed_with (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hrows : RowsListed p) (hnames : NamedOnce P) : Meaning.TypedWith P S (some (ranks p)) := by
  refine ⟨?_, ?_, fun F u s h => scale_typed hp hP hS h, ?_, instances_given hp hP hS hrows, hnames⟩
  · rw [definitions_length hP, ← hP.root]
    exact (premises_root hp).1.2.2.2.1
  · intro f D hD
    have hlt := (List.getElem?_eq_some_iff.mp hD).1
    rw [definitions_length hP] at hlt
    obtain ⟨d, rfl⟩ := exists_index p.definitions hlt
    obtain ⟨D', hD', hw⟩ := written_definition hP (List.getElem?_eq_getElem hlt)
    rw [hD] at hD'
    obtain rfl := Option.some.inj hD'
    exact definition_typed hp hP hS hrows (List.getElem?_eq_getElem hlt) hw
  · intro g t ht
    have hlt := (List.getElem?_eq_some_iff.mp ht).1
    rw [implicits_length hP] at hlt
    obtain ⟨u, rfl⟩ := exists_index p.implicits hlt
    have hi := List.getElem?_eq_getElem hlt
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.implicits
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp ht
    have hw := hget u.val hlt hlt'
    simp only [List.get_eq_getElem] at hw
    obtain ⟨hs, ⟨j, hj, hrank, -⟩, hfree, hwf, hT⟩ := premises_implicit hp hi
    rw [hS.implicit _ _ hi]
    have hΓ := root_scope (P := P) hp (high p (p.implicits.val[u.val]).root)
    have hf := well_formed hP hΓ hwf
    refine ⟨free_type hfree, formed_ranked hf, high p (p.implicits.val[u.val]).root, fun R hR => ?_, ?_⟩
    · obtain rfl := Option.some.inj hR
      show (high p _).rank < (ranks p).implicit u.val
      rw [ranks_implicit hj]
      exact rank_below hrank
    · exact operand_type (term_typed hp hP hS hΓ hs (below_high _) hw) hT hf

end WrittenTypes

end Lemma.Proofs
