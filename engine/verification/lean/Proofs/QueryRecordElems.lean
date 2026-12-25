module

public import Proofs.QueryRecord

/-! The elements, families
and covered ready elements of the record that `compute` builds, and **`aRecord_rep`**: the record is
exact (`ARec.Rep`) for its place, when the rep and the reads of the abstract step are exact, the
places that reading supplied units reads are given, and the records that `compute` recalls are
exact. -/

@[expose] public section

namespace Lemma.Ir

namespace Record

open Classical
open QueryDepthW Family RecordJoin

variable {w : Late.World}

/-- A `given` whose request gives rows has no `present` source (`rows_pinned` in the world of
`query`; no request supplies anything in the world of `required`). -/
def RowsPinned (w : Late.World) : Prop :=
  ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (n : Nat) (m : MemberDecl),
    Φ.instance.argument l = none → w.ctx.req (Φ.keyOf l) = some (.rows n) →
    memberOf? w Φ.instance l = some m → rowDef? m.ty ≠ none → ¬ Late.MayBePresent w ⟨Φ, .given l fb⟩

/-- What `aRecord_rep` takes: the world, a good place, the rep `st` of the abstract step exact for
the closure of a set `S` of outcomes of the place that holds every outcome of `AStep` but those of
`given_rules` and of `pick_rules` (at `first`/`last` of a list that may be present the
abstract step gives the outcomes with a `present` source, the rest are `PickOut`), the reads `sr` of
the abstract step (read by `AStepOwn`: every rule but `openReads`; every such read is in `sr` or is
the place of a pending element of a list picked from that `pick_rules` reads, or a place
`KeyElemRead` that `key_rules` reads: an element or a key place of the list of `unique` or `index`
when it may be present),
the places `ur` that the units a supplied value names read (`MayRead'.supplied`), and exact records
for the places that `compute` recalls. In a world with late reads `S` holds the late outcomes of the
members that are read late too, and `E` gives the records of the round before (`LateTable`). -/
structure Hyp (w : Late.World) (A : Annotations) (S : Outcome → Prop) (st : ARep)
    (sr ur : List Place) (R E : Place → ARec) (π : Place) : Prop where
  F : FamWorld w A
  good : Late.GoodP w A π
  rows : RowsPinned w
  st : Exact (Clo S) st
  S1 : ∀ o, S o → Late.MayOut w π o
  S2 : ∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ RecordJoin.PickOut w π o
  S3 : ∀ o, LateMemberOut w π o → S o
  table : LateTable w R E
  srAll : ∀ M rs o ρ, Late.AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
    ρ ∈ sr ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ
  sr : ∀ ρ ∈ sr, ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs
  ur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ
  uses : Uses w R π

section Elems

variable {A : Annotations} {S : Outcome → Prop} {st : ARep} {sr ur : List Place}
  {R E : Place → ARec} {π : Place}

/-! ## Small facts -/

theorem rowDef?_eq {T : Ty} {dd : Nat} (h : T = .list (.inst {dd}) ∨ T = .list (.row dd)) :
    rowDef? T = some dd := by
  have hx : ∃ dd, T = .list (.inst {dd}) ∨ T = .list (.row dd) := ⟨dd, h⟩
  simp only [rowDef?, hx, ↓reduceDIte, Option.some.injEq]
  have hc := Classical.choose_spec hx
  rcases h with rfl | rfl <;> rcases hc with hc | hc <;> simp_all

theorem rowDef?_spec {T : Ty} {dd : Nat} (h : rowDef? T = some dd) :
    T = .list (.inst {dd}) ∨ T = .list (.row dd) := by
  unfold rowDef? at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

theorem memberOf?_spec {i : Instance} {l : Nat} {m : MemberDecl} (h : memberOf? w i l = some m) :
    ∃ D, w.ctx.prog.definitions[i.definition]? = some D ∧ D.member l = some m := by
  unfold memberOf? at h
  rcases hD : w.ctx.prog.definitions[i.definition]? with _ | D
  · rw [hD] at h
    cases h
  · rw [hD] at h
    exact ⟨D, rfl, h⟩

theorem memberOf?_of {i : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m) :
    memberOf? w i l = some m := by
  simp [memberOf?, hD, hm]

/-- An `OpenGiven` place is a `given` that no argument binds: it passes nothing on. -/
theorem openGiven_noFlow {ρ : Place} (h : Late.OpenGiven w π) : ¬ Place.Flows π ρ := by
  obtain ⟨Φ, l, fb, D, m, rfl, hb, -⟩ := h
  rintro ⟨e, Ψ, he, -⟩
  simp only at he
  rw [hb] at he
  cases he

theorem openGiven_expr {π : Place} (h : Late.OpenGiven w π) : ∃ l fb, π.expr = .given l fb := by
  obtain ⟨Φ, l, fb, D, m, rfl, -⟩ := h
  exact ⟨l, fb, rfl⟩

/-- `ReadsExact` from the records `compute` recalls. -/
theorem readsExact (H : Hyp w A S st sr ur R E π) : ReadsExact w R E π where
  elem lp hl := ⟨H.uses.elemList lp hl, (H.uses.elemList lp hl).readyCovered,
    fun e Ψ he => H.table.pRep fun hc => H.uses.elemElems hc lp hl e Ψ he⟩
  pick l hx := H.uses.pickList l hx
  pickElems l hx hm := ⟨H.uses.pickList l hx, (H.uses.pickList l hx).readyCovered,
    fun e Ψ he => H.table.pRep fun hc => H.uses.pickElems hc l hx hm e Ψ he⟩
  bodyList l b hb := H.uses.bodyList l b hb
  body l b hp hm := H.uses.body l b hp hm
  changes l b hb := H.F.fix _ (H.F.ranked.operand (l := l) H.good (Or.inl (by simp [hb]))).1

/-- The rep of the record is exact. -/
theorem rep_exact' (H : Hyp w A S st sr ur R E π) : Exact (Late.MayOut w π) (aComputeRep w st R E π) :=
  aComputeRep_exact H.st H.S1 H.S2 H.S3 (readsExact H)

theorem reads_mem (H : Hyp w A S st sr ur R E π) {ρ : Place} (h : Late.MayRead' w π ρ)
    (hn : ¬ Late.OpenGiven w π) : ρ ∈ readsOf w sr ur R π := by
  rcases reads_complete H.F H.uses.toUsesL H.srAll H.ur h with h | h
  · exact h
  · exact absurd (openRead_openGiven h.2) hn

theorem reads_sound (H : Hyp w A S st sr ur R E π) {ρ : Place} (h : ρ ∈ readsOf w sr ur R π) :
    Late.MayRead' w π ρ := mayReadOwn_mayRead (reads_own H.F H.good H.uses H.sr H.ur ρ h)

/-! ## `find` -/

theorem all_take_iff {α : Type} (p : α → Bool) (xs : List α) (k : Nat) :
    (xs.take k).all p = true ↔ ∀ i x, i < k → xs[i]? = some x → p x = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i x hi hx
    apply h
    rw [List.mem_iff_getElem?]
    exact ⟨i, by simp only [List.getElem?_take, hi, ↓reduceIte, hx]⟩
  · intro h x hx
    rw [List.mem_iff_getElem?] at hx
    obtain ⟨i, hi⟩ := hx
    rw [List.getElem?_take] at hi
    split at hi
    · exact h i x (by assumption) hi
    · cases hi

/-- The conditions before `k` may be `false`, read off the reps that `find` looks at. -/
theorem conds_iff {Φ : Frame} {l c : Expr} {ts : List Thunk}
    (hcond : ∀ k t, ts[k]? = some t →
      (∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c t' k') (.val (.bool false))) →
      Late.ARec.Rep w (condPlace ⟨Φ, .find l c⟩ c t k) (R (condPlace ⟨Φ, .find l c⟩ c t k))) :
    ∀ k, (∀ i t, i < k → ts[i]? = some t →
        (R (condPlace ⟨Φ, .find l c⟩ c t i)).rep.mayBool false = true) ↔
      (∀ i t, i < k → ts[i]? = some t →
        Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c t i) (.val (.bool false)))
  | 0 => by simp
  | k + 1 => by
    have ih := conds_iff hcond k
    constructor
    · intro h i t hi ht
      have hk : ∀ i t, i < k → ts[i]? = some t →
          Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c t i) (.val (.bool false)) :=
        ih.mp fun i t hi ht => h i t (by omega) ht
      have hr := hcond i t ht fun i' t' hi' ht' => hk i' t' (by omega) ht'
      exact (Decide.rep_mayBool hr false).mp (h i t hi ht)
    · intro h i t hi ht
      have hr := hcond i t ht fun i' t' hi' ht' => h i' t' (by omega) ht'
      exact (Decide.rep_mayBool hr false).mpr (h i t hi ht)

/-- `foundAt` over the reps of the conditions decides the premises of `ElemFrom.found` at a pending
element. -/
theorem foundAt_iff {Φ : Frame} {l c : Expr} {ts : List Thunk} {k : Nat} {e : Expr} {Ψ : Frame}
    (hk : ts[k]? = some (.pending e Ψ))
    (hcond : ∀ k t, ts[k]? = some t →
      (∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c t' k') (.val (.bool false))) →
      Late.ARec.Rep w (condPlace ⟨Φ, .find l c⟩ c t k) (R (condPlace ⟨Φ, .find l c⟩ c t k)))
    (helem : (∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c t' k') (.val (.bool false))) →
      Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c (.pending e Ψ) k) (.val (.bool true)) →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) :
    foundAt (ts.mapIdx fun k t => (R (condPlace ⟨Φ, .find l c⟩ c t k)).rep)
        (ts.map (forcedB R)) k = true ↔
      (∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c t' k') (.val (.bool false))) ∧
      Late.MayOut w (condPlace ⟨Φ, .find l c⟩ c (.pending e Ψ) k) (.val (.bool true)) ∧
      ∃ o, Late.MayOut w ⟨Ψ, e⟩ o := by
  simp only [foundAt, Bool.and_eq_true, List.getElem?_mapIdx, List.getElem?_map, hk,
    Option.map_some, forcedB, Bool.not_eq_true']
  rw [all_take_iff]
  have hpre : (∀ i x, i < k →
      (ts.mapIdx fun k t => (R (condPlace ⟨Φ, .find l c⟩ c t k)).rep)[i]? = some x →
        x.mayBool false = true) ↔
      ∀ i t, i < k → ts[i]? = some t →
        (R (condPlace ⟨Φ, .find l c⟩ c t i)).rep.mayBool false = true := by
    simp only [List.getElem?_mapIdx]
    constructor
    · intro h i t hi ht
      exact h i _ hi (by rw [ht]; rfl)
    · intro h i x hi hx
      rcases ht : ts[i]? with _ | t
      · rw [ht] at hx
        cases hx
      · rw [ht] at hx
        cases hx
        exact h i t hi ht
  rw [hpre, conds_iff hcond k]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr := hcond k _ hk h1
    have hc := (Decide.rep_mayBool hr true).mp h2
    exact ⟨h1, hc, (isEmptyB_false (helem h1 hc)).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hr := hcond k _ hk h1
    exact ⟨h1, (Decide.rep_mayBool hr true).mpr h2, (isEmptyB_false (helem h1 h2)).mpr h3⟩

theorem mem_foundIn {Φ : Frame} {l c : Expr} {ts : List Thunk} {p : Place} :
    p ∈ foundIn R ⟨Φ, .find l c⟩ c ts ↔ ∃ k, ts[k]? = some (.pending p.expr p.frame) ∧
      foundAt (ts.mapIdx fun k t => (R (condPlace ⟨Φ, .find l c⟩ c t k)).rep)
        (ts.map (forcedB R)) k = true := by
  simp only [foundIn, List.mem_filterMap, List.mem_mapIdx, id_eq]
  constructor
  · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩
    split at hx
    · rename_i hf
      cases ht : ts[k] with
      | ready v => rw [ht] at hx; cases hx
      | pending e Ψ =>
        rw [ht] at hx
        cases hx
        exact ⟨k, by rw [List.getElem?_eq_getElem hk, ht], hf⟩
    · cases hx
  · rintro ⟨k, hk, hf⟩
    obtain ⟨hlt, hk'⟩ := List.getElem?_eq_some_iff.mp hk
    refine ⟨some p, ⟨k, hlt, ?_⟩, rfl⟩
    simp only [hf, ↓reduceIte, hk']
    rfl

/-! ## The places whose records `compute` adds -/

/-- A memo with one outcome of the world. -/
theorem one_valid {ρ : Place} {o : Outcome} (ho : Late.MayOut w ρ o) (rs : List Place) :
    Valid w (upd (fun _ => none) [] ρ o) rs :=
  fun r _ x h => upd_valid (w := w) (M := fun _ => none) (rs := []) (fun _ h => by cases h) ho r x h

/-- An element read by forcing a pending thunk to one outcome of the world. -/
theorem one_forces {e : Expr} {Ψ : Frame} (o : Outcome) :
    Forces (upd (fun _ => none) [] ⟨Ψ, e⟩ o) (.pending e Ψ) [⟨Ψ, e⟩] o :=
  .pending (upd_at _ _ _ _)

theorem fallback_ok (H : Hyp w A S st sr ur R E π) {ρ : Place} (h : ρ ∈ fallbackSrc w R π) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  unfold fallbackSrc at h
  split at h
  · rename_i l e heq
    split at h
    · rename_i hc
      obtain ⟨hb, hr, hne⟩ := hc
      simp only [List.mem_singleton] at h
      subst h
      have hR := H.uses.fallback l e heq hb hr
      obtain ⟨o, ho⟩ := (isEmptyB_false hR).mp hne
      obtain ⟨Φ, x⟩ := π
      simp only at heq
      subst heq
      refine ⟨hR, fun t ht => Late.ElemFrom.fallback hb hr ho ht, ?_⟩
      exact .step (.step (.givenFallback hb hr (upd_at _ _ _ _)) (by rintro ⟨k, hk, -⟩; cases hk)
        (by intro l b hb'; cases hb')) (one_valid ho _) (by simp)
    · cases h
  · cases h

theorem pass_ok (H : Hyp w A S st sr ur R E π) {ρ : Place}
    (h : ρ ∈ passSrc π (readsOf w sr ur R π)) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  simp only [passSrc, List.mem_filter, decide_eq_true_eq] at h
  have hr := reads_sound H h.1
  exact ⟨H.uses.pass ρ hr h.2, fun t ht => Late.ElemFrom.pass hr h.2 ht,
    reads_own H.F H.good H.uses H.sr H.ur ρ h.1⟩

theorem member_ok (H : Hyp w A S st sr ur R E π) {ρ : Place}
    (h : ρ ∈ memberSrc w R π (readsOf w sr ur R π)) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  unfold memberSrc at h
  split at h
  · rename_i e l ds ty heq
    simp only [List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at h
    obtain ⟨⟨j, hj, hp⟩, hrd⟩ := h
    have hop := H.uses.operand e l ds ty heq
    have hjo : Late.MayOut w ⟨π.frame, e⟩ (.val (.inst j)) := (hop.insts j).mpr hj
    simp only [memberPlace?, Option.map_eq_some_iff] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have hr := reads_sound H hrd
    have hR := H.uses.member e l ds ty j m heq hjo hm hr
    obtain ⟨D, hD, hm'⟩ := memberOf?_spec hm
    refine ⟨hR, fun t ht => ?_, reads_own H.F H.good H.uses H.sr H.ur _ hrd⟩
    obtain ⟨Φ, x⟩ := π
    simp only at heq
    subst heq
    exact Late.ElemFrom.member hjo hD hm' hr ht
  · cases h

theorem picked_ok (H : Hyp w A S st sr ur R E π) {ρ : Place} (h : ρ ∈ pickedSrc w R π) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  have hown : Late.MayReadOwn w π ρ := pickReads_own H.uses.toUsesL h
  unfold pickedSrc pickReads at h
  rcases hx : π.expr.picksFrom? with _ | l
  · rw [hx] at h
    cases h
  · rw [hx] at h
    have hr := H.uses.pickList l hx
    by_cases ht : ¬ w.cut ∧ (R ⟨π.frame, l⟩).rep.isTop = true
    · simp only [ht, not_false_eq_true, and_self, ↓reduceIte] at h
      have hm := (Lemma.Ir.AbsStep.rep_isTop hr).mp ht.2
      have hc := ht.1
      have hp := mem_pendingPlaces.mp h
      refine ⟨H.uses.pickElems hc l hx hm _ _ hp, fun t ht' => ?_, hown⟩
      obtain ⟨o, ho, hpr⟩ := hm
      obtain ⟨Φ, x⟩ := π
      exact Late.ElemFrom.picked hx ho hpr (elem_of_mem hr hp) ht' hc
    · simp only [ht, ↓reduceIte, List.not_mem_nil] at h

theorem endOf_spec {first : Bool} {ts : List Thunk} {t : Thunk} (h : endOf first ts = some t) :
    (first = true ∧ ∃ ts', ts = t :: ts') ∨ (first = false ∧ ts.getLast? = some t) := by
  cases first
  · exact Or.inr ⟨rfl, h⟩
  · simp only [endOf, ↓reduceIte] at h
    cases ts with
    | nil => cases h
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact Or.inl ⟨rfl, xs, rfl⟩

theorem end_ok (H : Hyp w A S st sr ur R E π) {ρ : Place} (h : ρ ∈ endSrc R π) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  have key : ∀ l first, (π.expr = .first l ∧ first = true ∨ π.expr = .last l ∧ first = false) →
      ρ ∈ ((listsOf (R ⟨π.frame, l⟩).rep).filterMap fun v =>
        ((v.asList?).bind (endOf first)).bind pendingPlace).filter
          (fun p => (R p).rep.isEmptyB = false) →
      Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
    intro l first hx h
    have hl : π.expr.picksFrom? = some l := by
      rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] <;> rfl
    have hr := H.uses.pickList l hl
    simp only [List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at h
    obtain ⟨⟨v, hv, hp⟩, hne⟩ := h
    obtain ⟨hmv, -, hn⟩ := (listsOf_rep hr).mp hv
    rcases hts : v.asList? with _ | ts
    · rw [hts] at hp
      cases hp
    · rw [hts] at hp
      simp only [Option.bind_some] at hp
      rcases hend : endOf first ts with _ | t
      · rw [hend] at hp
        cases hp
      · rw [hend] at hp
        cases t with
        | ready x => cases hp
        | pending e Ψ =>
          simp only [Option.bind_some, pendingPlace, Option.some.injEq] at hp
          subst hp
          have hR := H.uses.endElem l first v ts e Ψ hx hn hmv hts hend
          obtain ⟨o, ho⟩ := (isEmptyB_false hR).mp hne
          obtain ⟨Φ, x⟩ := π
          have hcut := not_cutAt_of_not_top H.F hn
          rcases endOf_spec hend with ⟨rfl, ts', rfl⟩ | ⟨rfl, hlast⟩
          · rcases hx with ⟨hx, -⟩ | ⟨-, hf⟩
            · simp only at hx
              subst hx
              exact ⟨hR, fun t ht => Late.ElemFrom.head hmv hts ho ht hcut,
                .step (.head hmv hts (one_forces o) hcut) (one_valid ho _) (by simp)⟩
            · cases hf
          · rcases hx with ⟨-, hf⟩ | ⟨hx, -⟩
            · cases hf
            · simp only at hx
              subst hx
              exact ⟨hR, fun t ht => Late.ElemFrom.tail hmv hts hlast ho ht hcut,
                .step (.tail hmv hts hlast (one_forces o) hcut) (one_valid ho _) (by simp)⟩
  unfold endSrc at h
  split at h
  · rename_i l heq
    exact key l true (Or.inl ⟨heq, rfl⟩) h
  · rename_i l heq
    exact key l false (Or.inr ⟨heq, rfl⟩) h
  · cases h

theorem found_ok (H : Hyp w A S st sr ur R E π) {ρ : Place} (h : ρ ∈ foundSrc R π) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  unfold foundSrc at h
  split at h
  · rename_i l c heq
    have hl : π.expr.picksFrom? = some l := by rw [heq]; rfl
    have hr := H.uses.pickList l hl
    obtain ⟨v, hv, hρ⟩ := List.mem_flatMap.mp h
    obtain ⟨hmv, hlike, hn⟩ := (listsOf_rep hr).mp hv
    obtain ⟨ts, hts⟩ := hlike
    rw [hts, Option.getD_some] at hρ
    obtain ⟨Φ, x⟩ := π
    simp only at heq
    subst heq
    obtain ⟨k, hk, hf⟩ := mem_foundIn.mp hρ
    have hcond := fun k t ht hpre => H.uses.findCond l c v ts k t rfl hn hmv hts ht hpre
    have helem := fun hpre hc => H.uses.findElem l c v ts k ρ.expr ρ.frame rfl hn hmv hts hk hpre hc
    obtain ⟨h1, h2, o, ho⟩ := (foundAt_iff hk hcond helem).mp hf
    have hch : ¬ w.Changes ⟨Φ, l⟩ := fun hc => hn (H.F.changes _ hc)
    exact ⟨helem h1 h2, fun t ht => Late.ElemFrom.found hmv hts hk h1 h2 hch ho ht,
      .step (.found hmv hts hk h1 h2 (one_forces o) hch) (one_valid ho _) (by simp)⟩
  · cases h

theorem src_ok (H : Hyp w A S st sr ur R E π) {ρ : Place}
    (h : ρ ∈ srcs w R π (readsOf w sr ur R π)) :
    Late.ARec.Rep w ρ (R ρ) ∧ (∀ t, Late.ElemFrom w ρ t → Late.ElemFrom w π t) ∧ Late.MayReadOwn w π ρ := by
  simp only [srcs, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact fallback_ok H h
  · exact pass_ok H h
  · exact member_ok H h
  · exact picked_ok H h
  · exact end_ok H h
  · exact found_ok H h

/-! ## The direct elements -/

theorem direct_sound (H : Hyp w A S st sr ur R E π) {t : Thunk}
    (h : t ∈ directEls w st R π (aComputeRep w st R E π)) : Late.ElemFrom w π t := by
  simp only [directEls, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold suppliedEls at h
    split at h
    · rename_i l fb heq
      split at h
      · rename_i m hm
        split at h
        · rename_i hc
          obtain ⟨hb, hs⟩ := hc
          split at h
          · rename_i dd hdd
            simp only [List.mem_singleton] at h
            subst h
            obtain ⟨D, hD, hm'⟩ := memberOf?_spec hm
            obtain ⟨Φ, x⟩ := π
            simp only at heq
            subst heq
            have ho := Late.MayOut.step (Late.AStep.supplied (M := fun _ => none) (fb := fb) hb hD hm' hs
              (Supplied.rows (rowDef?_spec hdd))) (Lemma.Ir.AbsStep.valid_nil _)
            rw [← H.good.1.possibleRow l dd]
            exact by
              by_cases hc : w.cut
              · exact Late.ElemFrom.lateRows hc hb hD hm' hs (rowDef?_spec hdd)
              · exact Late.ElemFrom.list ho rfl (List.mem_singleton_self _) fun h => absurd h hc
          · cases h
        · cases h
      · cases h
    · cases h
  · unfold givenRowsEls at h
    split at h
    · split at h
      · split at h
        · rename_i hcond
          obtain ⟨-, ⟨n, hreq⟩, -⟩ := hcond
          have hc : ¬ w.cut := fun hc => by rw [H.F.noReq hc] at hreq; cases hreq
          obtain ⟨v, hv, ts, hts, ht⟩ := mem_elemsOfVals.mp h
          obtain ⟨hs, hl, -⟩ := (listsOf_exact H.st).mp hv
          have hs' := (clo_val_iff (fun hr => rigid_not_listLike hr hl)).mp hs
          exact Late.ElemFrom.list (H.S1 _ hs') hts ht fun h => absurd h hc
        · cases h
      · cases h
    · cases h
  · unfold mapEls at h
    split at h
    · rename_i l b heq
      split at h
      · rename_i ht
        simp only [List.mem_singleton] at h
        subst h
        have hr := H.uses.bodyList l b (by rw [heq]; rfl)
        obtain ⟨o, ho, hp⟩ := (Lemma.Ir.AbsStep.rep_isTop hr).mp ht
        obtain ⟨Φ, x⟩ := π
        simp only at heq
        subst heq
        exact Late.ElemFrom.map ho hp
      · cases h
    · cases h
  · obtain ⟨v, hv, ts, hts, ht⟩ := mem_elemsOfVals.mp h
    obtain ⟨hm, -, hn⟩ := (listsOf_exact (rep_exact' H)).mp hv
    exact Late.ElemFrom.list hm hts ht (tight_of_not_top H.F hn)

/-! ## The late elements -/

/-- An exact rep is empty exactly when its set is. -/
theorem isEmptyB_exact {S : Outcome → Prop} {a : ARep} (h : Exact S a) :
    a.isEmptyB = false ↔ ∃ o, S o := by
  rcases a with p | r | ⟨f, p⟩
  · simp only [ARep.isEmptyB, true_iff]
    obtain ⟨o, ho, -⟩ := h.top.mp ⟨p, rfl⟩
    exact ⟨o, ho⟩
  · simp only [ARep.isEmptyB, true_iff]
    exact ⟨_, ((h.single r rfl).2 _).mpr rfl⟩
  · constructor
    · intro he
      exact exact_plain_some h (by simpa [ARep.isEmptyB] using he)
    · rintro ⟨o, ho⟩
      by_contra he
      rw [Bool.not_eq_false] at he
      simp only [ARep.isEmptyB, Bool.and_eq_true, Bool.not_eq_true'] at he
      obtain ⟨rfl, hp⟩ := he
      exact exact_plain_empty h hp o ho

theorem mem_lateEls {t : Thunk} :
    t ∈ lateEls w R E π ↔ w.cut ∧ ∃ p ∈ lateSrc w R π, (E p).rep.isEmptyB = false ∧ t ∈ (E p).elems := by
  unfold lateEls
  by_cases hc : w.cut
  · simp only [hc, ↓reduceIte, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, true_and]
    exact ⟨fun ⟨p, ⟨h1, h2⟩, h3⟩ => ⟨p, h1, h2, h3⟩, fun ⟨p, h1, h2, h3⟩ => ⟨p, ⟨h1, h2⟩, h3⟩⟩
  · simp [hc]

/-- The late elements of a place of which the round before has a record. -/
theorem late_elem (H : Hyp w A S st sr ur R E π) (hc : w.cut) {p : Place} {t : Thunk} :
    w.elem p t ↔ (E p).rep.isEmptyB = false ∧ t ∈ (E p).elems := by
  obtain ⟨h1, h2, -⟩ := H.table.late hc p
  rw [h2, isEmptyB_exact h1]

/-- A `Top` operand of a projection changes. -/
theorem operand_changes (H : Hyp w A S st sr ur R E π) {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (he : π.expr = .project e l ds ty) (hm : Late.MayBePresent w ⟨π.frame, e⟩) :
    w.Changes ⟨π.frame, e⟩ := by
  obtain ⟨Φ, x⟩ := π
  simp only at he
  subst he
  exact (H.F.fix _ (H.F.ranked.project H.good).1).mpr hm

theorem late_sound (H : Hyp w A S st sr ur R E π) {t : Thunk} (h : t ∈ lateEls w R E π) :
    Late.ElemFrom w π t := by
  obtain ⟨hc, p, hp, hE⟩ := mem_lateEls.mp h
  replace hE := (late_elem H hc).mpr hE
  simp only [lateSrc, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · rcases hl : elemList? π with _ | lp
    · rw [hl] at hp
      cases hp
    · rw [hl] at hp
      obtain ⟨k, l, Ψ, op, he, hk, rfl⟩ := elemList?_spec hl
      obtain ⟨Φ, x⟩ := π
      simp only at he hk
      subst he
      exact Late.ElemFrom.lateElement hc hk
        (elem_of_mem (H.uses.elemList _ hl) (mem_pendingPlaces.mp hp)) hE
  · rcases hx : π.expr.picksFrom? with _ | l
    · rw [hx] at hp
      cases hp
    · rw [hx] at hp
      have hr := H.uses.pickList l hx
      by_cases ht : (R ⟨π.frame, l⟩).rep.isTop = true
      · simp only [ht, ↓reduceIte] at hp
        obtain ⟨o, ho, hpr⟩ := (Lemma.Ir.AbsStep.rep_isTop hr).mp ht
        obtain ⟨Φ, x⟩ := π
        exact Late.ElemFrom.latePicked hc hx ho hpr (elem_of_mem hr (mem_pendingPlaces.mp hp)) hE
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp
  · split at hp
    · rename_i e l ds ty heq
      have hr := H.uses.operand e l ds ty heq
      by_cases ht : (R ⟨π.frame, e⟩).rep.isTop = true
      · simp only [ht, ↓reduceIte, List.mem_filterMap, List.mem_filter, decide_eq_true_eq] at hp
        obtain ⟨j, ⟨hj, hpath⟩, hp⟩ := hp
        simp only [memberPlace?, Option.map_eq_some_iff] at hp
        obtain ⟨m, hm, rfl⟩ := hp
        obtain ⟨D, hD, hm'⟩ := memberOf?_spec hm
        have hch := operand_changes H heq ((Lemma.Ir.AbsStep.rep_isTop hr).mp ht)
        have hjo := (hr.insts j).mpr hj
        obtain ⟨Φ, x⟩ := π
        simp only at heq
        subst heq
        exact Late.ElemFrom.lateMember ⟨hc, hch⟩ hjo hpath hD hm' hE
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp
    · cases hp

theorem lateMember_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl} {t : Thunk}
    (hπ : π = ⟨Φ, .project e l ds ty⟩) (hl : w.CutAt Φ e)
    (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hp : j.path = rowPath)
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (ht : w.elem ⟨j.frame l, m.expr⟩ t) : t ∈ lateEls w R E π := by
  refine mem_lateEls.mpr ⟨hl.1, _, ?_, (late_elem H hl.1).mp ht⟩
  subst hπ
  have hr := H.uses.operand e l ds ty rfl
  have htop := (Lemma.Ir.AbsStep.rep_isTop hr).mpr (H.F.changes _ hl.2)
  simp only [lateSrc, List.mem_append]
  refine Or.inr ?_
  simp only [htop, ↓reduceIte, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  exact ⟨j, ⟨(hr.insts j).mp hj, hp⟩, by simp [memberPlace?, memberOf?_of hD hm]⟩

theorem lateElement_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame}
    {op e : Expr} {Ψ' : Frame} {t : Thunk} (hπ : π = ⟨Φ, .binder k⟩) (hc : w.cut)
    (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op))
    (he : Late.ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ')) (ht : w.elem ⟨Ψ', e⟩ t) : t ∈ lateEls w R E π := by
  refine mem_lateEls.mpr ⟨hc, _, ?_, (late_elem H hc).mp ht⟩
  subst hπ
  have hl : elemList? ⟨Φ, .binder k⟩ = some ⟨Ψ, l⟩ := by simp [elemList?, hk]
  simp only [lateSrc, hl, List.mem_append]
  exact Or.inl (Or.inl (mem_pendingPlaces.mpr (pending_mem (H.uses.elemList _ hl) he)))

theorem latePicked_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {x l e : Expr} {Ψ : Frame}
    {o₁ : Outcome} {t : Thunk} (hπ : π = ⟨Φ, x⟩) (hc : w.cut) (hx : x.picksFrom? = some l)
    (h₁ : Late.MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
    (hl : Late.ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) (ht : w.elem ⟨Ψ, e⟩ t) : t ∈ lateEls w R E π := by
  refine mem_lateEls.mpr ⟨hc, _, ?_, (late_elem H hc).mp ht⟩
  subst hπ
  have hr := H.uses.pickList l hx
  have htop := (Lemma.Ir.AbsStep.rep_isTop hr).mpr ⟨o₁, h₁, hp⟩
  simp only [lateSrc, List.mem_append, hx, htop, ↓reduceIte]
  exact Or.inl (Or.inr (mem_pendingPlaces.mpr (pending_mem hr hl)))

/-! ## The explicit elements and the families are found -/

/-- What an explicit element or a family of the place comes from: a direct element, or a place whose
record `compute` adds. -/
theorem fallback_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome}
    (hπ : π = ⟨Φ, .given l (some e)⟩) (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.keyOf l) = none) (ho : Late.MayOut w ⟨Φ, e⟩ o) :
    ⟨Φ, e⟩ ∈ srcs w R π (readsOf w sr ur R π) := by
  subst hπ
  have hR := H.uses.fallback l e rfl hb hr
  have hne := (isEmptyB_false hR).mpr ⟨o, ho⟩
  simp [srcs, fallbackSrc, hb, hr, hne]

theorem pass_mem (H : Hyp w A S st sr ur R E π) {ρ : Place} (hr : Late.MayRead' w π ρ)
    (hf : Place.Flows π ρ) : ρ ∈ srcs w R π (readsOf w sr ur R π) := by
  have hn : ¬ Late.OpenGiven w π := fun h => openGiven_noFlow h hf
  simp [srcs, passSrc, reads_mem H hr hn, hf]

theorem member_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl}
    (hπ : π = ⟨Φ, .project e l ds ty⟩) (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hr : Late.MayRead' w π ⟨j.frame l, m.expr⟩) :
    ⟨j.frame l, m.expr⟩ ∈ srcs w R π (readsOf w sr ur R π) := by
  have hn : ¬ Late.OpenGiven w π := fun h => by
    obtain ⟨l', fb, he⟩ := openGiven_expr h
    rw [hπ] at he
    cases he
  have hrd := reads_mem H hr hn
  subst hπ
  have hop := H.uses.operand e l ds ty rfl
  have hji := (hop.insts j).mp hj
  simp only [srcs, List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
  simp only [memberSrc, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
  exact ⟨⟨j, hji, by simp [memberPlace?, memberOf?_of hD hm]⟩, hrd⟩

theorem picked_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {x l e : Expr} {Ψ : Frame}
    {o₁ : Outcome} (hπ : π = ⟨Φ, x⟩) (hx : x.picksFrom? = some l) (h₁ : Late.MayOut w ⟨Φ, l⟩ o₁)
    (hp : o₁.HasPresent) (hl : Late.ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) (hc : ¬ w.cut) :
    ⟨Ψ, e⟩ ∈ srcs w R π (readsOf w sr ur R π) := by
  subst hπ
  have hr := H.uses.pickList l hx
  have ht := (Lemma.Ir.AbsStep.rep_isTop hr).mpr ⟨o₁, h₁, hp⟩
  simp only [srcs, List.mem_append]
  refine Or.inl (Or.inl (Or.inr ?_))
  simp only [pickedSrc, pickReads, hx, ht, hc, not_false_eq_true, and_self, ↓reduceIte]
  exact mem_pendingPlaces.mpr (pending_mem hr hl)

theorem end_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value}
    {ts : List Thunk} {o : Outcome} (first : Bool)
    (hπ : π = ⟨Φ, if first then .first l else .last l⟩)
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hn : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hv : v.asList? = some ts)
    (he : endOf first ts = some (.pending e Ψ)) (ho : Late.MayOut w ⟨Ψ, e⟩ o) :
    ⟨Ψ, e⟩ ∈ srcs w R π (readsOf w sr ur R π) := by
  subst hπ
  have hx : (if first then Expr.first l else .last l).picksFrom? = some l := by
    cases first <;> rfl
  have hr := H.uses.pickList l hx
  have hvl : v ∈ listsOf (R ⟨Φ, l⟩).rep := (listsOf_rep hr).mpr ⟨hl, ⟨ts, hv⟩, hn⟩
  have hR := H.uses.endElem l first v ts e Ψ (by cases first <;> simp) hn hl hv he
  have hne := (isEmptyB_false hR).mpr ⟨o, ho⟩
  simp only [srcs, List.mem_append]
  refine Or.inl (Or.inr ?_)
  have key : ⟨Ψ, e⟩ ∈ ((listsOf (R ⟨Φ, l⟩).rep).filterMap fun v =>
      ((v.asList?).bind (endOf first)).bind pendingPlace).filter
        (fun p => (R p).rep.isEmptyB = false) := by
    simp only [List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
    exact ⟨⟨v, hvl, by simp [hv, he, pendingPlace]⟩, hne⟩
  cases first
  · exact key
  · exact key

theorem found_mem (H : Hyp w A S st sr ur R E π) {Φ : Frame} {l cond e : Expr} {Ψ : Frame}
    {v : Value} {ts : List Thunk} {k : Nat} {o : Outcome} (hπ : π = ⟨Φ, .find l cond⟩)
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hk : ts[k]? = some (.pending e Ψ))
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      Late.MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : Late.MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
    (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : Late.MayOut w ⟨Ψ, e⟩ o) :
    ⟨Ψ, e⟩ ∈ srcs w R π (readsOf w sr ur R π) := by
  subst hπ
  have hx : (Expr.find l cond).picksFrom? = some l := rfl
  have hr := H.uses.pickList l hx
  have hgl := (H.F.ranked.operand H.good (Or.inr (Or.inl hx))).1
  have hn : ¬ Late.MayBePresent w ⟨Φ, l⟩ := fun hm => hch ((H.F.fix _ hgl).mpr hm)
  have hvl : v ∈ listsOf (R ⟨Φ, l⟩).rep := (listsOf_rep hr).mpr ⟨hl, ⟨ts, hv⟩, hn⟩
  have hcond := fun k t ht hpre => H.uses.findCond l cond v ts k t rfl hn hl hv ht hpre
  have helem := fun hpre hc => H.uses.findElem l cond v ts k e Ψ rfl hn hl hv hk hpre hc
  have hfa := (foundAt_iff hk hcond helem).mpr ⟨hf, hc, o, ho⟩
  simp only [srcs, List.mem_append]
  refine Or.inr ?_
  simp only [foundSrc, List.mem_flatMap]
  exact ⟨v, hvl, by rw [hv, Option.getD_some]; exact mem_foundIn.mpr ⟨k, hk, hfa⟩⟩

/-- **The explicit elements of the place** are direct elements, or elements of a place whose record
`compute` adds. -/
theorem explicit_src (H : Hyp w A S st sr ur R E π) {t : Thunk} (h : ElemFromE w π t) :
    t ∈ directEls w st R π (aComputeRep w st R E π) ++ lateEls w R E π ∨
      ∃ ρ ∈ srcs w R π (readsOf w sr ur R π), Late.ElemFrom w ρ t := by
  rw [List.mem_append]
  have hrep := rep_exact' H
  have list_in : ∀ v ts, Late.MayOut w π (.val v) → v.asList? = some ts → t ∈ ts →
      ¬ Late.MayBePresent w π → t ∈ directEls w st R π (aComputeRep w st R E π) := by
    intro v ts hm hv ht hn
    simp only [directEls, List.mem_append]
    exact Or.inr (mem_elemsOfVals.mpr ⟨v, (listsOf_exact hrep).mpr ⟨hm, ⟨ts, hv⟩, hn⟩, ts, hv, ht⟩)
  cases h with
  | list hm hv ht hn => exact Or.inl (Or.inl (list_in _ _ hm hv ht hn))
  | @rows _ v ts _ hm hr hv ht =>
    cases hr with
    | @supplied Φ l fb D m dd hb hD hm' hs hT =>
      refine Or.inl (Or.inl ?_)
      simp only [directEls, List.mem_append]
      refine Or.inl (Or.inl (Or.inl ?_))
      simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      simp only [List.mem_singleton] at ht
      subst ht
      rw [H.good.1.possibleRow]
      simp [suppliedEls, memberOf?_of hD hm', hb, hs, rowDef?_eq hT]
    | @rowsInst Φ l fb D m dd n hb hD hm' hreq hT =>
      have hn := H.rows Φ l fb n m hb hreq (memberOf?_of hD hm') (by rw [rowDef?_eq hT]; simp)
      exact Or.inl (Or.inl (list_in _ _ hm hv ht hn))
  | @map Φ l b o₁ h₁ hp =>
    refine Or.inl (Or.inl ?_)
    have hr := H.uses.bodyList l b rfl
    have htop := (Lemma.Ir.AbsStep.rep_isTop hr).mpr ⟨o₁, h₁, hp⟩
    simp only [directEls, List.mem_append]
    refine Or.inl (Or.inr ?_)
    simp [mapEls, htop, bodyPlace]
  | lateMember hl hj hp hD hm ht =>
    exact Or.inl (Or.inr (lateMember_mem H rfl hl hj hp hD hm ht))
  | lateElement hl hk he ht => exact Or.inl (Or.inr (lateElement_mem H rfl hl hk he ht))
  | latePicked hc hx h₁ hp hl ht => exact Or.inl (Or.inr (latePicked_mem H rfl hc hx h₁ hp hl ht))
  | pass hr hf ht => exact Or.inr ⟨_, pass_mem H hr hf, elemFromE_sound H.F ht⟩
  | member hj hD hm hr ht => exact Or.inr ⟨_, member_mem H rfl hj hD hm hr, elemFromE_sound H.F ht⟩
  | picked hx h₁ hp hl ht hc =>
    exact Or.inr ⟨_, picked_mem H rfl hx h₁ hp (elemFromE_sound H.F hl) hc, elemFromE_sound H.F ht⟩
  | head hl hn hv ho ht =>
    exact Or.inr ⟨_, end_mem H true rfl hl hn hv (by simp [endOf]) ho, elemFromE_sound H.F ht⟩
  | tail hl hn hv hlt ho ht =>
    exact Or.inr ⟨_, end_mem H false rfl hl hn hv (by simpa [endOf] using hlt) ho,
      elemFromE_sound H.F ht⟩
  | found hl hv hk hf hc hch ho ht =>
    exact Or.inr ⟨_, found_mem H rfl hl hv hk hf hc hch ho, elemFromE_sound H.F ht⟩
  | fallback hb hr ho ht => exact Or.inr ⟨_, fallback_mem H rfl hb hr ho, elemFromE_sound H.F ht⟩

/-- **The families of the place** are the place itself, `Top` and no `RowsGiven`, or those of a place
whose record `compute` adds. -/
theorem famOf_src (H : Hyp w A S st sr ur R E π) (hc : ¬ w.cut) {σ : Place} (h : FamOf w π σ) :
    (σ = π ∧ Late.MayBePresent w π ∧ ¬ RowsGiven w π) ∨
      ∃ ρ ∈ srcs w R π (readsOf w sr ur R π), FamOf w ρ σ := by
  cases h with
  | self hm hn => exact Or.inl ⟨rfl, hm, hn⟩
  | pass hr hf h => exact Or.inr ⟨_, pass_mem H hr hf, h⟩
  | member hj hD hm hr h => exact Or.inr ⟨_, member_mem H rfl hj hD hm hr, h⟩
  | picked hx h₁ hp hl h => exact Or.inr ⟨_, picked_mem H rfl hx h₁ hp (elemFromE_sound H.F hl) hc, h⟩
  | head hl hn hv ho h => exact Or.inr ⟨_, end_mem H true rfl hl hn hv (by simp [endOf]) ho, h⟩
  | tail hl hn hv hlt ho h =>
    exact Or.inr ⟨_, end_mem H false rfl hl hn hv (by simpa [endOf] using hlt) ho, h⟩
  | found hl hv hk hf hc hch ho h => exact Or.inr ⟨_, found_mem H rfl hl hv hk hf hc hch ho, h⟩
  | fallback hb hr ho h => exact Or.inr ⟨_, fallback_mem H rfl hb hr ho, h⟩

/-! ## The fields -/

theorem top_rep (H : Hyp w A S st sr ur R E π) :
    (aComputeRep w st R E π).isTop = true ↔ Late.MayBePresent w π := by
  rw [Late.MayBePresent, ← (rep_exact' H).top]
  rcases aComputeRep w st R E π with p | r | ⟨f, p⟩ <;> simp [ARep.isTop]

theorem elems_mpr (H : Hyp w A S st sr ur R E π) {t : Thunk}
    (h : t ∈ (aCompute w st sr ur R E π).elems ∨
      (¬ w.cut ∧ ∃ σ ∈ (aCompute w st sr ur R E π).families, Late.ReadyOf w σ t)) : Late.ElemFrom w π t := by
  simp only [aCompute, List.mem_append, List.mem_flatMap] at h
  rcases h with ((h | h) | ⟨ρ, hρ, ht⟩) | ⟨hc, σ, (⟨ρ, hρ, hσ⟩ | hσ), hr⟩
  · exact direct_sound H h
  · exact late_sound H h
  · obtain ⟨hR, hE, -⟩ := src_ok H hρ
    exact hE t (elem_of_mem hR ht)
  · obtain ⟨hR, hE, -⟩ := src_ok H hρ
    exact hE t ((hR.elems t).mpr (Or.inr ⟨hc, σ, hσ, hr⟩))
  · split at hσ
    · simp only [List.mem_singleton] at hσ
      subst hσ
      obtain ⟨v, ts, x, hm, hv, -, ht⟩ := hr
      exact Late.ElemFrom.list hm hv ht fun h => absurd h hc
    · cases hσ

theorem elems_mp (H : Hyp w A S st sr ur R E π) {t : Thunk} (h : Late.ElemFrom w π t) :
    t ∈ (aCompute w st sr ur R E π).elems ∨
      (¬ w.cut ∧ ∃ σ ∈ (aCompute w st sr ur R E π).families, Late.ReadyOf w σ t) := by
  have add : ∀ ρ ∈ srcs w R π (readsOf w sr ur R π), Late.ElemFrom w ρ t →
      t ∈ (aCompute w st sr ur R E π).elems ∨
        (¬ w.cut ∧ ∃ σ ∈ (aCompute w st sr ur R E π).families, Late.ReadyOf w σ t) := by
    intro ρ hρ ht
    obtain ⟨hR, -, -⟩ := src_ok H hρ
    simp only [aCompute, List.mem_append, List.mem_flatMap]
    rcases (hR.elems t).mp ht with h' | ⟨hc, σ, hσ, hr⟩
    · exact Or.inl (Or.inr ⟨ρ, hρ, h'⟩)
    · exact Or.inr ⟨hc, σ, Or.inl ⟨ρ, hρ, hσ⟩, hr⟩
  rcases (fam_elems H.F H.good t).mp h with h | ⟨hcut, σ, hσ, hr⟩
  · rcases explicit_src H h with h | ⟨ρ, hρ, ht⟩
    · rw [List.mem_append] at h
      simp only [aCompute, List.mem_append]
      exact Or.inl (Or.inl h)
    · exact add ρ hρ ht
  · rcases famOf_src H hcut hσ with ⟨rfl, hm, hn⟩ | ⟨ρ, hρ, hσ'⟩
    · have hc : (aComputeRep w st R E σ).isTop = true := (top_rep H).mpr hm
      exact Or.inr ⟨hcut, σ, by simp [aCompute, hc, hn], hr⟩
    · exact add ρ hρ (famOf_sound H.F hcut hσ' t hr)

theorem families_top (H : Hyp w A S st sr ur R E π) (hcut : ¬ w.cut) :
    ∀ σ ∈ (aCompute w st sr ur R E π).families, Late.MayBePresent w σ := by
  intro σ h
  simp only [aCompute, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨ρ, hρ, hσ⟩ | hσ
  · exact (src_ok H hρ).1.families hcut σ hσ
  · split at hσ
    · rename_i hc
      simp only [List.mem_singleton] at hσ
      subst hσ
      exact (top_rep H).mp hc.1
    · cases hσ

/-- The families of the record are reached from the place by reads other than `openReads`: the
place itself, or a family of the record of a place that `compute` adds, which the place reads. -/
theorem families_read (H : Hyp w A S st sr ur R E π) (hcut : ¬ w.cut) :
    ∀ σ ∈ (aCompute w st sr ur R E π).families, Relation.ReflTransGen (Late.MayReadOwn w) π σ := by
  intro σ h
  simp only [aCompute, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨ρ, hρ, hσ⟩ | hσ
  · obtain ⟨hR, -, hr⟩ := src_ok H hρ
    exact Relation.ReflTransGen.head hr (hR.familiesRead hcut σ hσ)
  · split at hσ
    · simp only [List.mem_singleton] at hσ
      subst hσ
      exact Relation.ReflTransGen.refl
    · cases hσ

/-- Forcing an element of an exact record to a value that is not rigid: an element of the record
forces to it. -/
theorem cover_of (hcut : ¬ w.cut) {ρ : Place} {a : ARec} (hR : Late.ARec.Rep w ρ a) {t : Thunk} (ht : Late.ElemFrom w ρ t)
    {x : Value} (hf : Late.ForceOut w t (.val x)) (hx : ¬ x.Rigid) :
    ∃ t' ∈ a.elems, Late.ForceOut w t' (.val x) := by
  rcases (hR.elems t).mp ht with h | ⟨-, σ, -, v, ts, y, -, -, rfl, -⟩
  · exact ⟨t, h, hf⟩
  · cases hf
    rcases hR.readyCovered hcut _ ht with h | h
    · exact absurd h hx
    · exact h

theorem readyCovered' (H : Hyp w A S st sr ur R E π) (hcut : ¬ w.cut) :
    ∀ x, Late.ElemFrom w π (.ready x) →
      x.Rigid ∨ ∃ t ∈ (aCompute w st sr ur R E π).elems, Late.ForceOut w t (.val x) := by
  intro x hx
  rcases fam_ready_kind H.F H.good hx with h | ⟨r, rfl⟩
  · exact Or.inl h
  · right
    obtain ⟨t, ht, hf⟩ := fam_insts H.F hcut π H.good r hx
    simp only [aCompute]
    rw [exists_congr fun t => and_congr_left' (List.mem_append)]
    simp only [List.mem_flatMap]
    rcases explicit_src H ht with h | ⟨ρ, hρ, ht'⟩
    · exact ⟨t, Or.inl h, hf⟩
    · obtain ⟨t', ht'', hf'⟩ := cover_of hcut (src_ok H hρ).1 ht' hf (Lemma.Ir.Decide.inst_not_rigid r)
      exact ⟨t', Or.inr ⟨ρ, hρ, ht''⟩, hf'⟩

end Elems

/-- In the world of `query`, a `given` whose request gives rows has the rows as its only outcome
(`rows_pinned`). -/
theorem rowsPinned_widening {c : Ctx} {A : Annotations} (hS : Setup c A) :
    RowsPinned (c.widening A).whole := by
  intro Φ l fb n m hb hr hm hd ⟨o, ho, hp⟩
  obtain ⟨D, hD, hm'⟩ := memberOf?_spec hm
  rcases hdd : rowDef? m.ty with _ | dd
  · exact hd hdd
  · have := AbsStep.rows_pinned hS hb hr hD hm' (rowDef?_spec hdd) ((Late.mayOut_whole _).mp ho) fb rfl
    subst this
    exact Lemma.Ir.val_not_present _ hp

/-- In the world of `required`, no request supplies anything. -/
theorem rowsPinned_cut {A : Annotations} (F : FamWorld w A) (hc : w.cut) : RowsPinned w := by
  intro Φ l fb n m hb hr
  rw [F.noReq hc] at hr
  cases hr

/-- **`aRecord_rep`**: the record that `compute` builds is exact for its
place, every field of `ARec.Rep`, when the rep `st` of the abstract step is exact for the closure of
a set `S` of outcomes of the place that holds every outcome of `AStep` but those of `given_rules`,
`sr` are the reads of `AStepOwn`, `ur` those of `MayRead'.supplied`, the records `compute` recalls
are exact (`Uses`), the place is good in a world of the query (`FamWorld`), and a `given` whose
request gives rows has no `present` source (`RowsPinned`). -/
theorem aRecord_rep {A : Annotations} {S : Outcome → Prop} {st : ARep}
    {sr ur : List Place} {R E : Place → ARec} {π : Place} (H : Hyp w A S st sr ur R E π) :
    Late.ARec.Rep w π (aCompute w st sr ur R E π) :=
  rep_ofExact (rep_exact' H)
    (fun t => ⟨elems_mp H, elems_mpr H⟩)
    (families_top H)
    (reads_iff H.F H.good H.uses H.sr H.srAll H.ur)
    (by simp [aCompute])
    (reads_own H.F H.good H.uses H.sr H.ur)
    (readyCovered' H)
    (families_read H)

end Record

end Lemma.Ir
