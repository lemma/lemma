module
public import Proofs.QueryFiniteBase
public import Proofs.QueryElemReads

/-! Split into parts. `finBranch` of a ranked
world follows by well-founded induction on `μ` (part (d), `fin_branch_of_parts`) from:

- (a) `finStepSkel`: the lists that a rule (`AStep`) at a good place may give are finitely many, when
  the places below it are finite (`finIH`);
- (b) `finStepReads`: the places that a rule at a good place reads are finitely many, under the same
  hypothesis; `finSupReads`: the same for the places that reading a supplied value reads
  (`MayRead'.supplied`);
- (c) `finChainLen` and `finChains`: the chains of `AInstanceAt` whose places a good place reads are
  of bounded length, and finitely many.

The lists of a value are those that a place may pass on (`finSkel`): a list, the rows of a keyed
value, an instance as the list of itself, and those of the ends of a range. A rigid value has none,
so the places that may be any rigid value (`free`, `split`, `opened`, `unknown`, `pickFree`,
`changing`) add none. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-- The lists of a value that a place may pass on: a list, the rows of a keyed value as instances,
an instance as the list of itself, and those of the ends of a range. -/
inductive finSkel : Value → List Thunk → Prop where
  | list {ts : List Thunk} : finSkel (.list ts) ts
  | keyed {rows : List (Instance × List Value)} :
      finSkel (.keyed rows) (rows.map fun r => Thunk.ready (.inst r.1))
  | inst {j : Instance} : finSkel (.inst j) [.ready (.inst j)]
  | lo {a b : Value} {x : List Thunk} (h : finSkel a x) : finSkel (.range a b) x
  | hi {a b : Value} {x : List Thunk} (h : finSkel b x) : finSkel (.range a b) x

/-- The lists that the outcomes of a place may pass on. -/
def finSkelOut (w : World) (π : Place) (x : List Thunk) : Prop :=
  ∃ v, MayOut w π (.val v) ∧ finSkel v x

/-- The lists that forcing a thunk may pass on. -/
def finThunkSkel (w : World) (t : Thunk) (x : List Thunk) : Prop :=
  ∃ v, ForceOut w t (.val v) ∧ finSkel v x

/-- A place is finite: it reads finitely many places, its outcomes pass on finitely many lists, and
it has finitely many elements. -/
def finP (w : World) (π : Place) : Prop :=
  {ρ | MayRead' w π ρ}.Finite ∧ {x | finSkelOut w π x}.Finite ∧ {t | ElemFrom w π t}.Finite

/-- Every good place below `π` is finite. -/
def finIH (w : World) (A : Annotations) (π : Place) : Prop :=
  ∀ ρ, GoodP w A ρ → μ w A ρ < μ w A π → finP w ρ

/-- (a) The lists that a rule at a good place may give are finitely many. -/
def finStepSkel (w : World) (A : Annotations) : Prop :=
  ∀ π, GoodP w A π → finIH w A π →
    {x | ∃ M rs v, AStep w M π rs (.val v) ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧
      finSkel v x}.Finite

/-- (b) The places that a rule at a good place reads are finitely many. -/
def finStepReads (w : World) (A : Annotations) : Prop :=
  ∀ π, GoodP w A π → finIH w A π →
    {ρ | ∃ M rs o, AStep w M π rs o ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧
      ρ ∈ rs}.Finite

/-- (b) The places that reading a supplied value at a good place reads are finitely many. -/
def finSupReads (w : World) (A : Annotations) : Prop :=
  ∀ π, GoodP w A π → finIH w A π →
    {ρ | ∃ Φ l fb D m rv f rs, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
      w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      w.ctx.req (Φ.keyOf l) = some rv ∧ Shape w.ctx Φ.instance.definition l m.ty rv ∧
      rv.Names f ∧ UnitReads w f rs ∧ ρ ∈ rs}.Finite

/-- (c) The chains of `AInstanceAt` whose places a good place reads are at most `B` long. -/
def finChainLen (w : World) (A : Annotations) (B : Nat) : Prop :=
  ∀ π κ i rs, GoodP w A π → AInstanceAt w κ i rs → (∀ ρ ∈ rs, MayRead' w π ρ) → κ.length ≤ B

/-- (c) The chains of `AInstanceAt` whose places a good place reads are finitely many. -/
def finChains (w : World) (A : Annotations) : Prop :=
  ∀ π, GoodP w A π → finIH w A π →
    {x : Key × Instance × List Place | AInstanceAt w x.1 x.2.1 x.2.2 ∧
      ∀ ρ ∈ x.2.2, MayRead' w π ρ}.Finite

/-! ## The lists of a value -/

/-- A value passes on finitely many lists. -/
theorem fin_skel_finite : ∀ v : Value, {x | finSkel v x}.Finite
  | .range a b => by
    refine ((fin_skel_finite a).union (fin_skel_finite b)).subset ?_
    intro x hx
    cases hx with
    | lo h => exact Or.inl h
    | hi h => exact Or.inr h
  | .list ts => (Set.finite_singleton ts).subset fun x hx => by cases hx; rfl
  | .keyed rows => (Set.finite_singleton _).subset fun x hx => by cases hx; rfl
  | .inst j => (Set.finite_singleton _).subset fun x hx => by cases hx; rfl
  | .bool _ => Set.finite_empty.subset fun x hx => by cases hx
  | .num _ => Set.finite_empty.subset fun x hx => by cases hx
  | .amt _ _ => Set.finite_empty.subset fun x hx => by cases hx
  | .radical _ _ => Set.finite_empty.subset fun x hx => by cases hx
  | .text _ => Set.finite_empty.subset fun x hx => by cases hx

/-- A rigid value passes on no list. -/
theorem fin_skel_rigid {v : Value} (h : v.Rigid) {x : List Thunk} : ¬ finSkel v x := by
  induction h with
  | scalar hv => intro hx; cases hx <;> simp [view] at hv
  | range _ _ iha ihb =>
    intro hx
    cases hx with
    | lo h => exact iha h
    | hi h => exact ihb h

/-- The elements of a list value are in a list it passes on. -/
theorem fin_skel_asList {v : Value} {ts : List Thunk} (h : v.asList? = some ts) : finSkel v ts := by
  cases v <;> simp [Value.asList?] at h
  · subst h; exact .list
  · subst h; exact .keyed

/-! ## Finite sets of one option -/

theorem fin_option {α β : Type} (o : Option α) (f : α → β) :
    {y | ∃ a, o = some a ∧ y = f a}.Finite := by
  refine (List.finite_toSet (o.toList.map f)).subset ?_
  rintro y ⟨a, rfl, rfl⟩
  simp

/-! ## The places below a place that it takes elements of -/

/-- The places whose elements a place takes: the list of the binder at the position `0` it is,
and the list operand of a pick, `unique`, `index` or list operator. -/
def finOperands (π : Place) : Set Place :=
  {q | ∃ k l Ψ op, π.expr = .binder k ∧ π.frame.bound[k]? = some ((.pending l Ψ, 0), op) ∧
      q = ⟨Ψ, l⟩} ∪
    {q | ∃ l, (π.expr.picksFrom? = some l ∨ π.expr = .unique l ∨ π.expr = .index l ∨
      π.expr.bodyOp?.map (·.1) = some l) ∧ q = ⟨π.frame, l⟩}

theorem fin_operands_finite (π : Place) : (finOperands π).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine Set.Subsingleton.finite ?_
    rintro q ⟨k, l, Ψ, op, he, hb, rfl⟩ q' ⟨k', l', Ψ', op', he', hb', rfl⟩
    rw [he] at he'
    cases he'
    rw [hb] at hb'
    cases hb'
    rfl
  · have h1 := fin_option π.expr.picksFrom? fun l => (⟨π.frame, l⟩ : Place)
    have h2 := fin_option (π.expr.bodyOp?.map (·.1)) fun l => (⟨π.frame, l⟩ : Place)
    have h3 : {q : Place | ∃ l, π.expr = .unique l ∧ q = ⟨π.frame, l⟩}.Finite := by
      refine Set.Subsingleton.finite ?_
      rintro q ⟨l, he, rfl⟩ q' ⟨l', he', rfl⟩
      rw [he] at he'
      cases he'
      rfl
    have h4 : {q : Place | ∃ l, π.expr = .index l ∧ q = ⟨π.frame, l⟩}.Finite := by
      refine Set.Subsingleton.finite ?_
      rintro q ⟨l, he, rfl⟩ q' ⟨l', he', rfl⟩
      rw [he] at he'
      cases he'
      rfl
    refine (((h1.union h2).union h3).union h4).subset ?_
    rintro q ⟨l, hl, rfl⟩
    rcases hl with hl | hl | hl | hl
    · exact Or.inl (Or.inl (Or.inl ⟨l, hl, rfl⟩))
    · exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
    · exact Or.inr ⟨l, hl, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))

/-- The places whose elements a good place takes are good and below it. -/
theorem fin_operands_below {w : World} {A : Annotations} (hR : RankedWorld w A) {π : Place}
    (hg : GoodP w A π) {q : Place} (hq : q ∈ finOperands π) : GoodP w A q ∧ μ w A q < μ w A π := by
  obtain ⟨Φ, e⟩ := π
  rcases hq with ⟨k, l, Ψ, op, he, hb, rfl⟩ | ⟨l, hl, rfl⟩
  · simp only at he hb
    subst he
    exact hR.element hg hb
  · exact hR.operand hg (by rcases hl with hl | hl | hl | hl <;> simp_all)

/-! ## Thunks of a finite place -/

theorem fin_thunk_skel {w : World} {A : Annotations} (hR : RankedWorld w A) {π q : Place}
    (hIH : finIH w A π) (hq : GoodP w A q) (hlt : μ w A q < μ w A π) {t : Thunk}
    (ht : ElemFrom w q t) : {x | finThunkSkel w t x}.Finite := by
  cases t with
  | ready v =>
    refine (fin_skel_finite v).subset ?_
    rintro x ⟨v', hf, hx⟩
    cases hf
    exact hx
  | pending e Ψ =>
    obtain ⟨hg, hle⟩ := hR.elem hq ht
    refine (hIH _ hg (lt_of_le_of_lt hle hlt)).2.1.subset ?_
    rintro x ⟨v', hf, hx⟩
    cases hf with
    | pending h => exact ⟨v', h, hx⟩

theorem fin_thunk_insts {w : World} {A : Annotations} (hR : RankedWorld w A) {π q : Place}
    (hIH : finIH w A π) (hq : GoodP w A q) (hlt : μ w A q < μ w A π) {t : Thunk}
    (ht : ElemFrom w q t) : {j | ForceOut w t (.val (.inst j))}.Finite := by
  refine ((fin_thunk_skel hR hIH hq hlt ht).preimage
    (f := fun j : Instance => [Thunk.ready (.inst j)]) ?_).subset ?_
  · intro j _ j' _ h
    simpa using h
  · intro j hj
    exact ⟨_, hj, .inst⟩

/-! ## The induction step -/

section Step

variable {w : World} {A : Annotations}

/-- The places that a place reads besides its rule and a supplied value. -/
def finEasyReads (w : World) (π : Place) : Set Place :=
  {ρ | ∃ l b, π.expr.bodyOp? = some (l, b) ∧ ρ = ⟨π.frame, l⟩} ∪
  {ρ | ∃ l b, π.expr.bodyOp? = some (l, b) ∧
    ρ = ⟨π.frame.extend π.expr (.pending l π.frame) 0, b⟩} ∪
  (⋃ q ∈ finOperands π, {ρ | ∃ e Ψ, ElemFrom w q (.pending e Ψ) ∧ ρ = ⟨Ψ, e⟩}) ∪
  (⋃ q ∈ finOperands π, {ρ | ∃ t j ps, ElemFrom w q t ∧ ForceOut w t (.val (.inst j)) ∧
    keyPlaces w.ctx.prog j = some ps ∧ ρ ∈ ps})

theorem fin_reads_cover {π ρ : Place} (h : MayRead' w π ρ) :
    (∃ M rs o, AStep w M π rs o ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧ ρ ∈ rs) ∨
    (∃ Φ l fb D m rv f rs, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
      w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      w.ctx.req (Φ.keyOf l) = some rv ∧ Shape w.ctx Φ.instance.definition l m.ty rv ∧
      rv.Names f ∧ UnitReads w f rs ∧ ρ ∈ rs) ∨
    ρ ∈ finEasyReads w π := by
  cases h with
  | step h hr hρ => exact Or.inl ⟨_, _, _, h, hr, hρ⟩
  | listOf hb _ => exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨_, _, hb, rfl⟩))))
  | body hb _ _ => exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨_, _, hb, rfl⟩))))
  | element hk ht =>
    exact Or.inr (Or.inr (Or.inl (Or.inr
      (Set.mem_biUnion (Or.inl ⟨_, _, _, _, rfl, hk, rfl⟩) ⟨_, _, ht, rfl⟩))))
  | pick hx _ _ ht =>
    exact Or.inr (Or.inr (Or.inl (Or.inr
      (Set.mem_biUnion (Or.inr ⟨_, Or.inl hx, rfl⟩) ⟨_, _, ht, rfl⟩))))
  | keyElem hx _ _ ht =>
    exact Or.inr (Or.inr (Or.inl (Or.inr
      (Set.mem_biUnion (Or.inr ⟨_, Or.inr (by rcases hx with rfl | rfl <;> simp), rfl⟩)
        ⟨_, _, ht, rfl⟩))))
  | keyPlace hx _ _ ht hj hk hρ =>
    exact Or.inr (Or.inr (Or.inr
      (Set.mem_biUnion (Or.inr ⟨_, Or.inr (by rcases hx with rfl | rfl <;> simp), rfl⟩)
        ⟨_, _, _, ht, hj, hk, hρ⟩)))
  | supplied hb hD hm hr hsh hf hu hρ =>
    exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, rfl, hb, hD, hm, hr, hsh, hf, hu, hρ⟩)

theorem fin_easy_finite (hR : RankedWorld w A) {π : Place} (hg : GoodP w A π)
    (hIH : finIH w A π) : (finEasyReads w π).Finite := by
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_
  · exact (fin_option π.expr.bodyOp? fun p => (⟨π.frame, p.1⟩ : Place)).subset
      fun ρ ⟨l, b, h, he⟩ => ⟨(l, b), h, he⟩
  · exact (fin_option π.expr.bodyOp?
      fun p => (⟨π.frame.extend π.expr (.pending p.1 π.frame) 0, p.2⟩ : Place)).subset
      fun ρ ⟨l, b, h, he⟩ => ⟨(l, b), h, he⟩
  · refine Set.Finite.biUnion (fin_operands_finite π) fun q hq => ?_
    obtain ⟨hgq, hlt⟩ := fin_operands_below hR hg hq
    refine Set.Finite.subset (Set.Finite.biUnion (hIH q hgq hlt).2.2 fun t _ =>
      (show {ρ : Place | ∃ e Ψ, t = .pending e Ψ ∧ ρ = ⟨Ψ, e⟩}.Subsingleton by
        rintro ρ ⟨e, Ψ, rfl, rfl⟩ ρ' ⟨e', Ψ', he, rfl⟩
        cases he
        rfl).finite) ?_
    rintro ρ ⟨e, Ψ, ht, rfl⟩
    exact Set.mem_biUnion ht ⟨e, Ψ, rfl, rfl⟩
  · refine Set.Finite.biUnion (fin_operands_finite π) fun q hq => ?_
    obtain ⟨hgq, hlt⟩ := fin_operands_below hR hg hq
    refine Set.Finite.subset (Set.Finite.biUnion (hIH q hgq hlt).2.2 fun t ht =>
      Set.Finite.biUnion (fin_thunk_insts hR hIH hgq hlt ht) fun j _ =>
        List.finite_toSet ((keyPlaces w.ctx.prog j).getD [])) ?_
    rintro ρ ⟨t, j, ps, ht, hj, hk, hρ⟩
    exact Set.mem_biUnion ht (Set.mem_biUnion hj (by simp [hk, hρ]))

/-- The lists that the outcomes of a place pass on, besides those of its rule: an element of a
place whose elements it takes, and its body at the unknown element. -/
def finEasySkel (w : World) (π : Place) : Set (List Thunk) :=
  (⋃ q ∈ finOperands π, ⋃ t ∈ {t | ElemFrom w q t}, {x | finThunkSkel w t x}) ∪
  {x | ∃ l b, π.expr.bodyOp? = some (l, b) ∧
    finSkelOut w ⟨π.frame.extend π.expr (.pending l π.frame) 0, b⟩ x}

theorem fin_skel_cover {π : Place} {x : List Thunk} (h : finSkelOut w π x) :
    (∃ M rs v, AStep w M π rs (.val v) ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧
      finSkel v x) ∨ x ∈ finEasySkel w π := by
  obtain ⟨v, h, hx⟩ := h
  generalize ho : Outcome.val v = o at h
  cases h with
  | step h hr => subst ho; exact Or.inl ⟨_, _, _, h, hr, hx⟩
  | free _ _ hv => exact absurd hx (fin_skel_rigid (hv v ho.symm))
  | split _ _ _ hv => exact absurd hx (fin_skel_rigid (hv v ho.symm))
  | opened _ _ _ _ hv => exact absurd hx (fin_skel_rigid (hv v ho.symm))
  | unknown _ hv => exact absurd hx (fin_skel_rigid (hv v ho.symm))
  | pickFree _ _ _ hv => exact absurd hx (fin_skel_rigid (hv v ho.symm))
  | changing _ _ hv => exact absurd hx (fin_skel_rigid (hv v ho.symm))
  | element hk ht hf =>
    subst ho
    exact Or.inr (Or.inl (Set.mem_biUnion (Or.inl ⟨_, _, _, _, rfl, hk, rfl⟩)
      (Set.mem_biUnion ht ⟨v, hf, hx⟩)))
  | pick hx' _ _ ht hf =>
    subst ho
    exact Or.inr (Or.inl (Set.mem_biUnion (Or.inr ⟨_, Or.inl hx', rfl⟩)
      (Set.mem_biUnion ht ⟨v, hf, hx⟩)))
  | product _ _ hb =>
    subst ho
    exact Or.inr (Or.inr ⟨_, _, rfl, v, hb, hx⟩)

theorem fin_easySkel_finite (hR : RankedWorld w A) {π : Place} (hg : GoodP w A π)
    (hIH : finIH w A π) : (finEasySkel w π).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine Set.Finite.biUnion (fin_operands_finite π) fun q hq => ?_
    obtain ⟨hgq, hlt⟩ := fin_operands_below hR hg hq
    exact Set.Finite.biUnion (hIH q hgq hlt).2.2 fun t ht => fin_thunk_skel hR hIH hgq hlt ht
  · obtain ⟨Φ, e⟩ := π
    cases hb : e.bodyOp? with
    | none =>
      refine Set.finite_empty.subset ?_
      rintro x ⟨l, b, h, -⟩
      cases h
    | some p =>
      obtain ⟨l, b⟩ := p
      obtain ⟨hgb, hlt⟩ := hR.body hg hb
      refine (hIH _ hgb hlt).2.1.subset ?_
      rintro x ⟨l', b', h, hx⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hx

/-- The elements of a place besides those of its lists: of `map` at the unknown element, and those
passed on from a place it reads. -/
theorem fin_elems_cover {π : Place} {t : Thunk} (h : ElemFrom w π t) :
    (∃ x, finSkelOut w π x ∧ t ∈ x) ∨
    (∃ l b, π.expr = .map l b ∧ t = .pending b (π.frame.extend (.map l b) (.pending l π.frame) 0)) ∨
    (∃ ρ, MayRead' w π ρ ∧ ElemFrom w ρ t) := by
  rcases ElemReads.elems_cover h with ⟨_, _, h, hv, ht⟩ | h | h
  · exact Or.inl ⟨_, ⟨_, h, fin_skel_asList hv⟩, ht⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- (d) The induction step: a good place whose places below are finite is finite. -/
theorem fin_step (hR : RankedWorld w A) (ha : finStepSkel w A) (hb : finStepReads w A)
    (hs : finSupReads w A) {π : Place} (hg : GoodP w A π) (hIH : finIH w A π) : finP w π := by
  have hreads : {ρ | MayRead' w π ρ}.Finite := by
    refine (((hb π hg hIH).union (hs π hg hIH)).union (fin_easy_finite hR hg hIH)).subset ?_
    intro ρ hρ
    rcases fin_reads_cover hρ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hskel : {x | finSkelOut w π x}.Finite := by
    refine ((ha π hg hIH).union (fin_easySkel_finite hR hg hIH)).subset ?_
    intro x hx
    rcases fin_skel_cover hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨hreads, hskel, ?_⟩
  have hmap : {t : Thunk | ∃ l b, π.expr = .map l b ∧
      t = .pending b (π.frame.extend (.map l b) (.pending l π.frame) 0)}.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro t ⟨l, b, he, rfl⟩ t' ⟨l', b', he', rfl⟩
    rw [he] at he'
    cases he'
    rfl
  have hpass : (⋃ ρ ∈ {ρ | MayRead' w π ρ}, {t | ElemFrom w ρ t}).Finite := by
    refine Set.Finite.biUnion hreads fun ρ hρ => ?_
    obtain ⟨hgρ, hlt⟩ := hR.read hg hρ
    exact (hIH ρ hgρ hlt).2.2
  refine (((Set.Finite.biUnion hskel fun x _ => List.finite_toSet x).union hmap).union
    hpass).subset ?_
  · intro t ht
    rcases fin_elems_cover ht with ⟨x, hx, htx⟩ | h | ⟨ρ, hρ, ht'⟩
    · exact Or.inl (Or.inl (Set.mem_biUnion hx htx))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Set.mem_biUnion hρ ht')

/-- (d) `finBranch` of a ranked world from the parts (a) and (b). -/
theorem fin_branch_of_parts (hR : RankedWorld w A) (ha : finStepSkel w A) (hb : finStepReads w A)
    (hs : finSupReads w A) : finBranch w A := by
  have hall : ∀ π, GoodP w A π → finP w π := by
    intro π
    induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
    | _ π ih => exact fun hg => fin_step hR ha hb hs hg fun ρ hgρ hlt => ih ρ hlt hgρ
  intro π hg
  obtain ⟨hreads, hskel, helems⟩ := hall π hg
  refine ⟨hreads, helems, ?_, hskel.subset fun ts h => ⟨_, h, .list⟩⟩
  refine (hskel.preimage (f := fun j : Instance => [Thunk.ready (.inst j)]) ?_).subset ?_
  · intro j _ j' _ h
    simpa using h
  · intro j hj
    exact ⟨_, hj, .inst⟩

end Step

end Rank

end QueryDepthW

end Lemma.Ir
