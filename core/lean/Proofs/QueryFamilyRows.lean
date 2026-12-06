module
public import Proofs.QueryFamilyBase

/-! L2d, part 2 (design q5, revision 3, L.2): the rows of the table of `family_unobserved`, each a
lemma. `ρ` is a place that may have a `present` source (`Top`).

- Row 1, `fam_blocked`: a list operator over `ρ` (good) takes no outcome of its rule; `found` neither.
- Row 2, `fam_head`: `first` and `last` of `ρ` give what `pick` and `pickFree` give, read `ρ` and
  what `MayRead'.pick` reads, and are `Top`; `ElemFrom.head`, `tail` are `ElemFrom.picked`
  (`fam_head_elem`).
- Row 3, `fam_lookup`: `lookup` with table `ρ` gives what `pick` and `pickFree` give, and reads its
  table and its keys in every case: also when the table is `present`.
- Row 4, `fam_keys`: `unique` and `index` of `ρ` are `Top`, read `ρ` and what `MayRead'.keyElem` and
  `MayRead'.keyPlace` read, and `unique` gives no value but a rigid one.
- Row 5, `fam_flow_top`, `fam_member_top`, `fam_fallback_top`: a rule that puts the value of `ρ` in
  its own value gives it at a place that is itself `Top`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Tools -/

theorem single_valid {ρ : Place} {p : Outcome} (h : MayOut w ρ p) :
    ∀ r x, single ρ p r = some x → MayOut w r x := by
  intro r x hs
  obtain ⟨rfl, rfl⟩ := single_some hs
  exact h

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o) ∨ o.NoValue := by
  unfold strict at h
  split at h
  · exact Or.inl (Option.bind_eq_some_iff.mp h)
  · exact Or.inr (combined_noValue h)

theorem noValue_rigid {o : Outcome} (h : o.NoValue) : ∀ v, o = .val v → v.Rigid :=
  fun v hv => absurd hv (h v)

theorem valid_sub {M : Memo} {rs rs' : List Place} (hv : Valid w M rs) (h : ∀ r ∈ rs', r ∈ rs) :
    Valid w M rs' :=
  fun r hr => hv r (h r hr)

/-- A present outcome of a place that may have one. -/
theorem top_out {ρ : Place} (hm : MayBePresent w ρ) : ∃ p, MayOut w ρ p ∧ p.HasPresent := hm

/-! ## `Top` places that a `Top` list makes -/

/-- A list operator over a list that may have a `present` source may have one: the list changes, or
its rule takes the list's `present`. -/
theorem fam_bodyOp_top {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hm : MayBePresent w ⟨Φ, l⟩) : MayBePresent w ⟨Φ, e⟩ := by
  by_cases hc : w.Changes ⟨Φ, l⟩
  · exact present_of fun _ hv => MayOut.changing hb hc hv
  obtain ⟨p, hp, hpp⟩ := hm
  have hn := hasPresent_noValue hpp
  have he : ¬ Place.IsElement ⟨Φ, e⟩ := by
    rintro ⟨k, hk, -⟩
    subst hk
    simp [Expr.bodyOp?] at hb
  have hc' : ∀ l' b', (⟨Φ, e⟩ : Place).expr.bodyOp? = some (l', b') → ¬ w.Changes ⟨Φ, l'⟩ := by
    intro l' b' h'
    rw [hb] at h'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h')
    exact hc
  cases e <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb
  · exact present_by_step hp hpp (Step.mapNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.filterNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.sortNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.findNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.anyNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.allNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.sumNone (single_eq _ _) hn) he hc'
  · exact present_by_step hp hpp (Step.productNone (single_eq _ _) hn) he hc'

/-- A pick from a list that may have a `present` source may have one (`pickFree`). -/
theorem fam_pick_top {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    (hm : MayBePresent w ⟨Φ, l⟩) : MayBePresent w ⟨Φ, x⟩ := by
  obtain ⟨p, hp, hpp⟩ := hm
  exact present_of fun _ hv => MayOut.pickFree hx hp hpp hv

/-- `unique` and `index` of a list that may have a `present` source may have one. -/
theorem fam_keys_top {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    (hm : MayBePresent w ⟨Φ, l⟩) : MayBePresent w ⟨Φ, x⟩ := by
  obtain ⟨p, hp, hpp⟩ := hm
  have hn := hasPresent_noValue hpp
  rcases hx with rfl | rfl
  · exact present_by_step hp hpp (Step.uniqueNone (single_eq _ _) hn)
      (not_element fun _ h => by cases h) (no_body rfl)
  · exact present_by_step hp hpp (Step.indexNone (single_eq _ _) hn)
      (not_element fun _ h => by cases h) (no_body rfl)

/-! ## Row 1: blocked -/

/-- **Row 1.** A list operator (`map`, `filter`, `sort`, `find`, `any`, `all`, `sum`, `product`)
over a good list that may have a `present` source takes no outcome of its rule (`AStep.step`,
premise `hc`; `AStep.found`, premise `hch`), and `ElemFrom.found` over it is blocked too (premise
`hch`): the list changes. -/
theorem fam_blocked (F : FamWorld w A L) {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hg : GoodP w A ⟨Φ, l⟩) (hm : MayBePresent w ⟨Φ, l⟩) :
    w.Changes ⟨Φ, l⟩ ∧ ∀ M rs o, ¬ AStep w M ⟨Φ, e⟩ rs o := by
  have hch := top_changes F hg hm
  refine ⟨hch, fun M rs o hA => ?_⟩
  cases hA with
  | step _ _ hc _ => exact hc l b hb hch
  | supplied => simp [Expr.bodyOp?] at hb
  | openReads => simp [Expr.bodyOp?] at hb
  | member => simp [Expr.bodyOp?] at hb
  | head => simp [Expr.bodyOp?] at hb
  | tail => simp [Expr.bodyOp?] at hb
  | found _ _ _ _ _ _ hch' =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact hch' hch
  | keys hx =>
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.bodyOp?] at hb

/-! ## Row 2: `first`, `last` -/

/-- What `pick` and `pickFree` give at a pick from `ρ`: what an element of `ρ` may be forced to,
and any rigid value or violation. -/
def PickOut (w : World) (ρ : Place) (o : Outcome) : Prop :=
  (∃ t, ElemFrom w ρ t ∧ ForceOut w t o) ∨ ∀ v, o = .val v → v.Rigid

/-- What a pick from `ρ` reads besides `ρ` by `MayRead'.pick`: an element of `ρ`. -/
def PickRead (w : World) (ρ r : Place) : Prop :=
  r = ρ ∨ ∃ e Ψ, r = ⟨Ψ, e⟩ ∧ ElemFrom w ρ (.pending e Ψ)

/-- What `pick` and `pickFree` give is an outcome of the pick. -/
theorem pickOut_mayOut {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    (hm : MayBePresent w ⟨Φ, l⟩) {o : Outcome} (h : PickOut w ⟨Φ, l⟩ o) : MayOut w ⟨Φ, x⟩ o := by
  obtain ⟨p, hp, hpp⟩ := hm
  rcases h with ⟨t, ht, ho⟩ | hr
  · exact MayOut.pick hx hp hpp ht ho
  · exact MayOut.pickFree hx hp hpp hr

/-- `first` and `last` read their list in every case: also when it is `present` (`firstNone`,
`lastNone`). -/
theorem fam_head_list {Φ : Frame} {x l : Expr} (hx : x = .first l ∨ x = .last l)
    (hm : MayBePresent w ⟨Φ, l⟩) : MayRead' w ⟨Φ, x⟩ ⟨Φ, l⟩ := by
  obtain ⟨p, hp, hpp⟩ := hm
  have hn := hasPresent_noValue hpp
  rcases hx with rfl | rfl
  · exact MayRead'.step (AStep.step (Step.firstNone (single_eq _ _) hn)
      (not_element fun _ h => by cases h) (no_body rfl) (hasPresent_depth hpp _))
      (single_reads hp _) List.mem_cons_self
  · exact MayRead'.step (AStep.step (Step.lastNone (single_eq _ _) hn)
      (not_element fun _ h => by cases h) (no_body rfl) (hasPresent_depth hpp _))
      (single_reads hp _) List.mem_cons_self

/-- What a pick from `ρ` reads besides `ρ` it may read by `MayRead'.pick`. -/
theorem pickRead_mayRead {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    (hm : MayBePresent w ⟨Φ, l⟩) {r : Place} (h : PickRead w ⟨Φ, l⟩ r) (hne : r ≠ ⟨Φ, l⟩) :
    MayRead' w ⟨Φ, x⟩ r := by
  obtain ⟨p, hp, hpp⟩ := hm
  rcases h with h | ⟨e, Ψ, rfl, ht⟩
  · exact absurd h hne
  · exact MayRead'.pick hx hp hpp ht

/-- The forced element of a list outcome of `ρ`, from a memo whose reads are outcomes. -/
theorem forced_pick {M : Memo} {ρ : Place} {v : Value} {ts : List Thunk} {t : Thunk}
    {rt rs : List Place} {o : Outcome} (hl : MayOut w ρ (.val v)) (hv : v.asList? = some ts)
    (ht : t ∈ ts) (hF : Forces M t rt o) (hsub : ∀ r ∈ rt, r ∈ rs) (hval : Valid w M rs) :
    PickOut w ρ o ∧ ∀ r ∈ rt, PickRead w ρ r := by
  obtain ⟨hfo, hrt⟩ := forceOutC_of_forces hF hsub hval
  refine ⟨Or.inl ⟨t, ElemFrom.list hl hv ht, hfo⟩, ?_⟩
  intro r hr
  subst hrt
  cases t with
  | ready => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact Or.inr ⟨e, Ψ, rfl, ElemFrom.list hl hv ht⟩

/-- A run of `first` or `last` of `ρ`: it forces an element of a list outcome of `ρ`, or it reads
`ρ` alone and gives no value but a rigid one. -/
def HeadRun (w : World) (M : Memo) (ρ : Place) (rs : List Place) (o : Outcome) : Prop :=
  (∃ v ts t rt, MayOut w ρ (.val v) ∧ v.asList? = some ts ∧ t ∈ ts ∧ Forces M t rt o ∧
    rs = ρ :: rt) ∨ (rs = [ρ] ∧ ∀ v, o = .val v → v.Rigid)

theorem headRun_first {Φ : Frame} {l : Expr} {M : Memo} {rs : List Place} {o : Outcome}
    (hA : AStep w M ⟨Φ, .first l⟩ rs o) (hval : Valid w M rs) : HeadRun w M ⟨Φ, l⟩ rs o := by
  cases hA with
  | step hs =>
    cases hs with
    | first hl hv hF =>
      exact Or.inl ⟨_, _, _, _, hval _ List.mem_cons_self _ hl, hv, List.mem_cons_self, hF, rfl⟩
    | firstEmpty => exact Or.inr ⟨rfl, raise_rigid _ _ _⟩
    | firstNone _ hn => exact Or.inr ⟨rfl, noValue_rigid hn⟩
  | head hl hv hF => exact Or.inl ⟨_, _, _, _, hl, hv, List.mem_cons_self, hF, rfl⟩
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem headRun_last {Φ : Frame} {l : Expr} {M : Memo} {rs : List Place} {o : Outcome}
    (hA : AStep w M ⟨Φ, .last l⟩ rs o) (hval : Valid w M rs) : HeadRun w M ⟨Φ, l⟩ rs o := by
  cases hA with
  | step hs =>
    cases hs with
    | last hl hv ht hF =>
      exact Or.inl ⟨_, _, _, _, hval _ List.mem_cons_self _ hl, hv, List.mem_of_getLast? ht, hF,
        rfl⟩
    | lastEmpty => exact Or.inr ⟨rfl, raise_rigid _ _ _⟩
    | lastNone _ hn => exact Or.inr ⟨rfl, noValue_rigid hn⟩
  | tail hl hv ht hF => exact Or.inl ⟨_, _, _, _, hl, hv, List.mem_of_getLast? ht, hF, rfl⟩
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **Row 2.** `first` and `last` of a list `ρ` that may have a `present` source: every outcome of
a rule is what `pick` or `pickFree` gives (`pickOut_mayOut`), every place read is `ρ` (read in every
case, `fam_head_list`) or what `MayRead'.pick` reads (`pickRead_mayRead`), and the place may have a
`present` source. -/
theorem fam_head {Φ : Frame} {x l : Expr} (hx : x = .first l ∨ x = .last l)
    (hm : MayBePresent w ⟨Φ, l⟩) {M : Memo} {rs : List Place} {o : Outcome}
    (hA : AStep w M ⟨Φ, x⟩ rs o) (hval : Valid w M rs) :
    PickOut w ⟨Φ, l⟩ o ∧ (∀ r ∈ rs, PickRead w ⟨Φ, l⟩ r) ∧ MayBePresent w ⟨Φ, x⟩ := by
  have htop : MayBePresent w ⟨Φ, x⟩ :=
    fam_pick_top (by rcases hx with rfl | rfl <;> rfl) hm
  have hR : HeadRun w M ⟨Φ, l⟩ rs o := by
    rcases hx with rfl | rfl
    · exact headRun_first hA hval
    · exact headRun_last hA hval
  rcases hR with ⟨v, ts, t, rt, hl, hv, ht, hF, rfl⟩ | ⟨rfl, hr⟩
  · obtain ⟨h1, h2⟩ := forced_pick hl hv ht hF (fun r h => List.mem_cons_of_mem _ h) hval
    refine ⟨h1, ?_, htop⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl rfl
    · exact h2 r hr
  · refine ⟨Or.inr hr, ?_, htop⟩
    intro r hr'
    simp only [List.mem_singleton] at hr'
    exact Or.inl hr'

/-- **Row 2, elements.** `ElemFrom.head` and `ElemFrom.tail` over a list `ρ` that may have a
`present` source are `ElemFrom.picked`: its premises hold for the element they take. -/
theorem fam_head_elem {ρ : Place} (hm : MayBePresent w ρ) {v : Value} {ts : List Thunk}
    {e : Expr} {Ψ : Frame} (hl : MayOut w ρ (.val v)) (hv : v.asList? = some ts)
    (ht : Thunk.pending e Ψ ∈ ts) :
    ∃ o₁, MayOut w ρ o₁ ∧ o₁.HasPresent ∧ ElemFrom w ρ (.pending e Ψ) := by
  obtain ⟨p, hp, hpp⟩ := hm
  exact ⟨p, hp, hpp, ElemFrom.list hl hv ht⟩

/-! ## Row 3: `lookup` -/

theorem lookupOut_pick {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {ρ : Place}
    (h : lookupOut c Φ vs = some o) (hρ : ∀ v, vs.head? = some v → MayOut w ρ (.val v)) :
    PickOut w ρ o := by
  unfold lookupOut at h
  split at h
  · rename_i rows vs'
    obtain ⟨ks, -, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hex
      subst h
      obtain ⟨key, hk, -⟩ := hex.choose_spec
      refine Or.inl ⟨.ready (.inst hex.choose), ElemFrom.list (hρ _ rfl) rfl ?_, ForceOut.ready⟩
      exact List.mem_map.mpr ⟨_, hk, rfl⟩
    · subst h
      exact Or.inr (raise_rigid _ _ _)
  · simp at h

theorem mapM_value_head {o : Outcome} {os : List Outcome} {vs : List Value}
    (h : (o :: os).mapM Outcome.value? = some vs) : ∀ v, vs.head? = some v → o = .val v := by
  intro v hv
  cases o with
  | violation => simp [List.mapM_cons, Outcome.value?] at h
  | val u =>
    simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ws, -, rfl⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at hv
    rw [hv]

/-- **Row 3.** `lookup` with a table `ρ` that may have a `present` source: every outcome of its rule
is what `pick` or `pickFree` gives, it reads its table and its keys, and it reads them in every
case: also with the table's `present` outcome, which it gives. -/
theorem fam_lookup {Φ : Frame} {tb : Expr} {ks : List Expr} (hm : MayBePresent w ⟨Φ, tb⟩)
    {M : Memo} {rs : List Place} {o : Outcome} (hA : AStep w M ⟨Φ, .lookup tb ks⟩ rs o)
    (hval : Valid w M rs) :
    PickOut w ⟨Φ, tb⟩ o ∧ rs = (⟨Φ, tb⟩ : Place) :: ks.map (fun e => ⟨Φ, e⟩) ∧
      ∃ M' o', AStep w M' ⟨Φ, .lookup tb ks⟩ rs o' ∧ Valid w M' rs ∧ o'.HasPresent := by
  obtain ⟨p, hp, hpp⟩ := hm
  cases hA with
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | step hs he hc =>
    cases hs with
    | @lookup _ _ _ os _ hg ho =>
      refine ⟨?_, rfl, ?_⟩
      · rcases strict_cases ho with ⟨vs, hvs, hf⟩ | hn
        · cases hg with
          | cons h0 _ =>
            refine lookupOut_pick hf ?_
            intro v hv
            have := mapM_value_head hvs v hv
            subst this
            exact hval _ List.mem_cons_self _ h0
        · exact Or.inr (noValue_rigid hn)
      · obtain ⟨os', hg', hmem⟩ := gets_upd (ρ := ⟨Φ, tb⟩) (p := p) hg (fun r h => h)
        obtain ⟨o', ho', hpo⟩ := strict_present (hmem List.mem_cons_self) hpp (lookupOut w.ctx Φ)
        refine ⟨_, o', AStep.step (Step.lookup hg' ho') he hc (hasPresent_depth hpo _), ?_, hpo⟩
        exact fun r _ x h => upd_valid hval hp r x h

/-! ## Row 4: `unique`, `index` -/

/-- What `unique` and `index` of `ρ` read besides `ρ` by `MayRead'.keyElem` and `keyPlace`: an
element of `ρ`, and the members of the key of an instance that an element of `ρ` may be. -/
def KeyRead (w : World) (ρ r : Place) : Prop :=
  r = ρ ∨ (∃ e Ψ, r = ⟨Ψ, e⟩ ∧ ElemFrom w ρ (.pending e Ψ)) ∨
    ∃ t j ps, ElemFrom w ρ t ∧ ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧
      r ∈ ps

theorem keyRead_mayRead {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    (hm : MayBePresent w ⟨Φ, l⟩) {r : Place} (h : KeyRead w ⟨Φ, l⟩ r) (hne : r ≠ ⟨Φ, l⟩) :
    MayRead' w ⟨Φ, x⟩ r := by
  obtain ⟨p, hp, hpp⟩ := hm
  rcases h with h | ⟨e, Ψ, rfl, ht⟩ | ⟨t, j, ps, ht, hj, hk, hr⟩
  · exact absurd h hne
  · exact MayRead'.keyElem hx hp hpp ht
  · exact MayRead'.keyPlace hx hp hpp ht hj hk hr

/-- `unique` and `index` read their list in every case. -/
theorem fam_keys_list {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    (hm : MayBePresent w ⟨Φ, l⟩) : MayRead' w ⟨Φ, x⟩ ⟨Φ, l⟩ := by
  obtain ⟨p, hp, hpp⟩ := hm
  have hn := hasPresent_noValue hpp
  rcases hx with rfl | rfl
  · exact MayRead'.step (AStep.step (Step.uniqueNone (single_eq _ _) hn)
      (not_element fun _ h => by cases h) (no_body rfl) (hasPresent_depth hpp _))
      (single_reads hp _) List.mem_cons_self
  · exact MayRead'.step (AStep.step (Step.indexNone (single_eq _ _) hn)
      (not_element fun _ h => by cases h) (no_body rfl) (hasPresent_depth hpp _))
      (single_reads hp _) List.mem_cons_self

theorem keys_keyRead {M : Memo} {ρ : Place} {v : Value} {ts₀ : List Thunk}
    (hl : MayOut w ρ (.val v)) (hv : v.asList? = some ts₀) :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Keys w.ctx M ts rs os →
      (∀ t ∈ ts, t ∈ ts₀) → Valid w M rs → ∀ r ∈ rs, KeyRead w ρ r := by
  intro ts rs os hK
  induction hK with
  | nil => intro _ _ r hr; simp at hr
  | @cons t rest j ps rt rr oks os hF hp hk hr ih =>
    intro hts hval r hrm
    have ht : ElemFrom w ρ t := ElemFrom.list hl hv (hts t List.mem_cons_self)
    obtain ⟨hfo, hrt⟩ := forceOutC_of_forces hF (fun r h => by simp [h]) hval
    rcases List.mem_append.mp hrm with hrm | hrm
    · rcases List.mem_append.mp hrm with hrm | hrm
      · subst hrt
        cases t with
        | ready => simp [Thunk.reads] at hrm
        | pending e Ψ =>
          simp only [Thunk.reads, List.mem_singleton] at hrm
          subst hrm
          exact Or.inr (Or.inl ⟨e, Ψ, rfl, ht⟩)
      · exact Or.inr (Or.inr ⟨t, j, ps, ht, hfo, hp, hrm⟩)
    · exact ih (fun t h => hts t (List.mem_cons_of_mem _ h)) (valid_sub hval (by simp_all)) r hrm
  | @none t rest o rt rr os hF hn hr ih =>
    intro hts hval r hrm
    have ht : ElemFrom w ρ t := ElemFrom.list hl hv (hts t List.mem_cons_self)
    obtain ⟨-, hrt⟩ := forceOutC_of_forces hF (fun r h => by simp [h]) hval
    rcases List.mem_append.mp hrm with hrm | hrm
    · subst hrt
      cases t with
      | ready => simp [Thunk.reads] at hrm
      | pending e Ψ =>
        simp only [Thunk.reads, List.mem_singleton] at hrm
        subst hrm
        exact Or.inr (Or.inl ⟨e, Ψ, rfl, ht⟩)
    · exact ih (fun t h => hts t (List.mem_cons_of_mem _ h)) (valid_sub hval (by simp_all)) r hrm

theorem keysW_keyRead {ρ : Place} {v : Value} {ts₀ : List Thunk}
    (hl : MayOut w ρ (.val v)) (hv : v.asList? = some ts₀) :
    ∀ (ts : List Thunk) {rs : List Place} {os : List Outcome}, KeysW w ts rs os →
      (∀ t ∈ ts, t ∈ ts₀) → ∀ r ∈ rs, KeyRead w ρ r
  | [], _, _, .nil, _, r, hr => by simp at hr
  | t :: rest, _, _, .cons (j := j) (ps := ps) hf hp _ _ hr, hts, r, hrm => by
    have ht : ElemFrom w ρ t := ElemFrom.list hl hv (hts t List.mem_cons_self)
    rcases List.mem_append.mp hrm with hrm | hrm
    · rcases List.mem_append.mp hrm with hrm | hrm
      · cases t with
        | ready => simp [Thunk.reads] at hrm
        | pending e Ψ =>
          simp only [Thunk.reads, List.mem_singleton] at hrm
          subst hrm
          exact Or.inr (Or.inl ⟨e, Ψ, rfl, ht⟩)
      · exact Or.inr (Or.inr ⟨t, j, ps, ht, hf, hp, hrm⟩)
    · exact keysW_keyRead hl hv rest hr (fun t h => hts t (List.mem_cons_of_mem _ h)) r hrm
  | t :: rest, _, _, .none _ _ hr, hts, r, hrm => by
    have ht : ElemFrom w ρ t := ElemFrom.list hl hv (hts t List.mem_cons_self)
    rcases List.mem_append.mp hrm with hrm | hrm
    · cases t with
      | ready => simp [Thunk.reads] at hrm
      | pending e Ψ =>
        simp only [Thunk.reads, List.mem_singleton] at hrm
        subst hrm
        exact Or.inr (Or.inl ⟨e, Ψ, rfl, ht⟩)
    · exact keysW_keyRead hl hv rest hr (fun t h => hts t (List.mem_cons_of_mem _ h)) r hrm

theorem violationOf_noVal {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    o.NoValue := by
  unfold violationOf at h
  split at h
  · cases h
  · intro v hv
    simp only [Option.some.injEq] at h
    rw [← h] at hv
    cases hv

theorem keyedOut_unique_rigid {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : keyedOut c Φ false vs = some (.val v)) : v.Rigid := by
  unfold keyedOut at h
  obtain ⟨rows, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ (false = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at h
    unfold Ctx.raiseAll at h
    exact absurd rfl (violationOf_noVal h v)
  · simp only [h1, ↓reduceIte] at h
    by_cases hd : Distinct rows
    · simp only [hd, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      exact Value.Rigid.scalar (by simp [view])
    · simp only [hd, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      exact Value.Rigid.scalar (by simp [view])

theorem unique_rigid {c : Ctx} {Φ : Frame} {os : List Outcome} {o : Outcome}
    (h : strict os (keyedOut c Φ false) = some o) : ∀ v, o = .val v → v.Rigid := by
  rcases strict_cases h with ⟨vs, -, hf⟩ | hn
  · intro v hv
    subst hv
    exact keyedOut_unique_rigid hf
  · exact noValue_rigid hn

/-- A run of `unique` or `index` of `ρ`: its keys from a list outcome of `ρ`, by the memo or each
on its own, and a strict outcome; or it reads `ρ` alone and gives what it read, with no value. -/
def KeyRun (w : World) (M : Memo) (Φ : Frame) (ρ : Place) (b : Bool) (rs : List Place)
    (o : Outcome) : Prop :=
  (∃ v ts rk os, MayOut w ρ (.val v) ∧ v.asList? = some ts ∧
    (Keys w.ctx M ts rk os ∧ Valid w M rk ∨ KeysW w ts rk os) ∧
    strict os (keyedOut w.ctx Φ b) = some o ∧ rs = ρ :: rk) ∨ (rs = [ρ] ∧ o.NoValue)

theorem keyRun_of {Φ : Frame} {x l : Expr} {b : Bool}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {M : Memo}
    {rs : List Place} {o : Outcome} (hA : AStep w M ⟨Φ, x⟩ rs o) (hval : Valid w M rs) :
    KeyRun w M Φ ⟨Φ, l⟩ b rs o := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hA with
    | step hs =>
      cases hs with
      | unique hl hv hK ho =>
        exact Or.inl ⟨_, _, _, _, hval _ List.mem_cons_self _ hl, hv,
          Or.inl ⟨hK, valid_sub hval fun r h => List.mem_cons_of_mem _ h⟩, ho, rfl⟩
      | uniqueNone _ hn => exact Or.inr ⟨rfl, hn⟩
    | keys hx' hl hv hK ho =>
      rcases hx' with ⟨h1, rfl⟩ | ⟨h1, -⟩
      · cases h1
        exact Or.inl ⟨_, _, _, _, hl, hv, Or.inr hK, ho, rfl⟩
      · cases h1
  · cases hA with
    | step hs =>
      cases hs with
      | index hl hv hK ho =>
        exact Or.inl ⟨_, _, _, _, hval _ List.mem_cons_self _ hl, hv,
          Or.inl ⟨hK, valid_sub hval fun r h => List.mem_cons_of_mem _ h⟩, ho, rfl⟩
      | indexNone _ hn => exact Or.inr ⟨rfl, hn⟩
    | keys hx' hl hv hK ho =>
      rcases hx' with ⟨h1, -⟩ | ⟨h1, rfl⟩
      · cases h1
      · cases h1
        exact Or.inl ⟨_, _, _, _, hl, hv, Or.inr hK, ho, rfl⟩

/-- **Row 4.** `unique` and `index` of a list `ρ` that may have a `present` source may have one
themselves; every place a rule of theirs reads is `ρ` (read in every case, `fam_keys_list`) or what
`MayRead'.keyElem` and `MayRead'.keyPlace` read (`keyRead_mayRead`); and `unique` gives no value but
a boolean. -/
theorem fam_keys {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    (hm : MayBePresent w ⟨Φ, l⟩) {M : Memo} {rs : List Place} {o : Outcome}
    (hA : AStep w M ⟨Φ, x⟩ rs o) (hval : Valid w M rs) :
    MayBePresent w ⟨Φ, x⟩ ∧ (∀ r ∈ rs, KeyRead w ⟨Φ, l⟩ r) ∧
      (x = .unique l → ∀ v, o = .val v → v.Rigid) := by
  obtain ⟨b, hxb⟩ : ∃ b, (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true) := by
    rcases hx with h | h
    · exact ⟨false, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨true, Or.inr ⟨h, rfl⟩⟩
  refine ⟨fam_keys_top hx hm, ?_, ?_⟩
  · rcases keyRun_of hxb hA hval with ⟨v, ts, rk, os, hl, hv, hK, -, rfl⟩ | ⟨rfl, -⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
      · rcases hK with ⟨hK, hvk⟩ | hK
        · exact keys_keyRead hl hv hK (fun t h => h) hvk r hr
        · exact keysW_keyRead hl hv _ hK (fun t h => h) r hr
    · intro r hr
      simp only [List.mem_singleton] at hr
      exact Or.inl hr
  · intro hu
    subst hu
    have hb : b = false := by
      rcases hxb with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · cases h
    subst hb
    rcases keyRun_of hxb hA hval with ⟨v, ts, rk, os, -, -, -, ho, -⟩ | ⟨-, hn⟩
    · exact unique_rigid ho
    · exact noValue_rigid hn

/-! ## Row 5: rules that pass a value on -/

/-- `choose` with any place it reads `Top`: the run that reads the `present` outcome there gives
it. -/
theorem chooses_upd {M : Memo} {R : List Place} {ρ : Place} {p : Outcome} (hn : p.NoValue) :
    ∀ {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place} {o : Outcome},
      Chooses M Φ bs d rs o → (∀ r ∈ rs, r ∈ R) → ρ ∈ rs →
        ∃ rs', Chooses (upd M R ρ p) Φ bs d rs' p := by
  intro Φ bs d rs o h
  induction h with
  | default hd =>
    intro _ hρ
    simp only [List.mem_singleton] at hρ
    subst hρ
    exact ⟨_, Chooses.default (upd_at _ _ _ _)⟩
  | @isTrue cond body rest d o hc hb =>
    intro hsub hρ
    by_cases hcρ : (⟨Φ, cond⟩ : Place) = ρ
    · subst hcρ
      exact ⟨_, Chooses.other (upd_at _ _ _ _) hn⟩
    · have hbρ : (⟨Φ, body⟩ : Place) = ρ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with h | h
        · exact absurd h.symm hcρ
        · exact h.symm
      subst hbρ
      exact ⟨_, Chooses.isTrue ((upd_ne (hsub _ List.mem_cons_self) hcρ).trans hc)
        (upd_at _ _ _ _)⟩
  | @isFalse cond body rest d rs o hc hr ih =>
    intro hsub hρ
    by_cases hcρ : (⟨Φ, cond⟩ : Place) = ρ
    · subst hcρ
      exact ⟨_, Chooses.other (upd_at _ _ _ _) hn⟩
    · rcases List.mem_cons.mp hρ with h | h
      · exact absurd h.symm hcρ
      obtain ⟨rs', h'⟩ := ih (fun r h => hsub r (List.mem_cons_of_mem _ h)) h
      exact ⟨_, Chooses.isFalse ((upd_ne (hsub _ List.mem_cons_self) hcρ).trans hc) h'⟩
  | @other cond body rest d o hc hn' =>
    intro _ hρ
    simp only [List.mem_singleton] at hρ
    subst hρ
    exact ⟨_, Chooses.other (upd_at _ _ _ _) hn⟩

/-- A run of a rule that reads `ρ` among `ps` by `Gets` and gives a strict outcome: with `ρ`'s
`present` outcome it gives one with a `present` source. -/
theorem gets_strict_top {M : Memo} {R ps : List Place} {ρ : Place} {p : Outcome}
    (hpp : p.HasPresent) {os : List Outcome} (hg : Gets M ps os) (hsub : ∀ r ∈ ps, r ∈ R)
    (hρ : ρ ∈ ps) (f : List Value → Option Outcome) :
    ∃ os' o', Gets (upd M R ρ p) ps os' ∧ strict os' f = some o' ∧ o'.HasPresent := by
  obtain ⟨os', hg', hmem⟩ := gets_upd (p := p) hg hsub
  obtain ⟨o', ho', hpo⟩ := strict_present (hmem hρ) hpp f
  exact ⟨os', o', hg', ho', hpo⟩

theorem flows_pick {Φ : Frame} {x l : Expr} {ρ : Place} (hx : x.picksFrom? = some l) :
    ¬ Place.Flows ⟨Φ, x⟩ ρ := by
  cases x <;> simp only [Expr.picksFrom?, reduceCtorEq] at hx <;> simp [Place.Flows]

/-- **Row 5.** A rule that puts the value of a read `ρ` in its own value (`Place.Flows`) and reads
a `ρ` that may have a `present` source: its place may have one too. -/
theorem fam_flow_top {π ρ : Place} (hr : MayRead' w π ρ) (hf : Place.Flows π ρ)
    (hm : MayBePresent w ρ) : MayBePresent w π := by
  obtain ⟨p, hp, hpp⟩ := hm
  have hn := hasPresent_noValue hpp
  cases hr with
  | step hA hval hρ =>
    cases hA with
    | step hs he hc =>
      have hv' := fun r x h => upd_valid (p := p) hval hp r x h
      cases hs with
      | «name» hD hm' h =>
        simp only [List.mem_singleton] at hρ
        subst hρ
        exact present_by_step hp hpp (Step.name hD hm' (single_eq _ _)) he hc
      | binder ht hF =>
        cases hF with
        | ready => simp at hρ
        | pending =>
          simp only [List.mem_singleton] at hρ
          subst hρ
          exact present_by_step hp hpp (Step.binder ht (Forces.pending (single_eq _ _))) he hc
      | givenBound hb hF =>
        cases hF with
        | ready => simp at hρ
        | pending =>
          simp only [List.mem_singleton] at hρ
          subst hρ
          exact present_by_step hp hpp (Step.givenBound hb (Forces.pending (single_eq _ _))) he hc
      | givenSupplied hb =>
        simp only [Place.Flows] at hf
        obtain ⟨e, Ψ, hb', -⟩ := hf
        rw [hb] at hb'
        cases hb'
      | givenFallback hb =>
        simp only [Place.Flows] at hf
        obtain ⟨e, Ψ, hb', -⟩ := hf
        rw [hb] at hb'
        cases hb'
      | givenPresent hb =>
        simp only [Place.Flows] at hf
        obtain ⟨e, Ψ, hb', -⟩ := hf
        rw [hb] at hb'
        cases hb'
      | choose h =>
        obtain ⟨rs', h'⟩ := chooses_upd hn h (fun r h => h) hρ
        exact mbp_of_step (Step.choose h') he hc hv' hpp
      | append hg ho =>
        obtain ⟨os', o', hg', ho', hpo⟩ := gets_strict_top hpp hg (fun r h => h) hρ appendOut
        exact mbp_of_step (Step.append hg' ho') he hc hv' hpo
      | top hg ho =>
        obtain ⟨os', o', hg', ho', hpo⟩ := gets_strict_top hpp hg (fun r h => h) hρ _
        exact mbp_of_step (Step.top hg' ho') he hc hv' hpo
      | range hg ho =>
        obtain ⟨os', o', hg', ho', hpo⟩ := gets_strict_top hpp hg (fun r h => h) hρ _
        exact mbp_of_step (Step.range hg' ho') he hc hv' hpo
      | lower hg ho =>
        obtain ⟨os', o', hg', ho', hpo⟩ := gets_strict_top hpp hg (fun r h => h) hρ _
        exact mbp_of_step (Step.lower hg' ho') he hc hv' hpo
      | upper hg ho =>
        obtain ⟨os', o', hg', ho', hpo⟩ := gets_strict_top hpp hg (fun r h => h) hρ _
        exact mbp_of_step (Step.upper hg' ho') he hc hv' hpo
      | filter =>
        simp only [Place.Flows] at hf
        subst hf
        exact fam_bodyOp_top rfl ⟨p, hp, hpp⟩
      | filterNone =>
        simp only [Place.Flows] at hf
        subst hf
        exact fam_bodyOp_top rfl ⟨p, hp, hpp⟩
      | sort =>
        simp only [Place.Flows] at hf
        subst hf
        exact fam_bodyOp_top rfl ⟨p, hp, hpp⟩
      | sortNone =>
        simp only [Place.Flows] at hf
        subst hf
        exact fam_bodyOp_top rfl ⟨p, hp, hpp⟩
      | index =>
        simp only [Place.Flows] at hf
        subst hf
        exact fam_keys_top (Or.inr rfl) ⟨p, hp, hpp⟩
      | indexNone =>
        simp only [Place.Flows] at hf
        subst hf
        exact fam_keys_top (Or.inr rfl) ⟨p, hp, hpp⟩
      | @product Φ l body ts os o v hl hv hg ho =>
        by_cases hlρ : (⟨Φ, l⟩ : Place) = ρ
        · subst hlρ
          exact fam_bodyOp_top rfl ⟨p, hp, hpp⟩
        rcases List.mem_cons.mp hρ with h | hρ'
        · exact absurd h.symm hlρ
        obtain ⟨os', o', hg', ho', hpo⟩ :=
          gets_strict_top (R := ⟨Φ, l⟩ :: elementPlaces (.product l body) Φ ts body) hpp hg
            (fun r h => List.mem_cons_of_mem _ h) hρ' _
        exact mbp_of_step (Step.product ((upd_ne List.mem_cons_self hlρ).trans hl) hv hg' ho') he
          hc hv' hpo
      | productNone =>
        simp only [List.mem_singleton] at hρ
        subst hρ
        exact fam_bodyOp_top rfl ⟨p, hp, hpp⟩
      | _ => simp only [Place.Flows] at hf
    | supplied => simp at hρ
    | openReads hb =>
      simp only [Place.Flows] at hf
      obtain ⟨e, Ψ, hb', -⟩ := hf
      rw [hb] at hb'
      cases hb'
    | member => simp only [Place.Flows] at hf
    | head => simp only [Place.Flows] at hf
    | tail => simp only [Place.Flows] at hf
    | found => simp only [Place.Flows] at hf
    | keys hx =>
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp [Place.Flows] at hf
      · simp only [Place.Flows] at hf
        rcases List.mem_cons.mp hρ with h | _
        · subst h
          exact fam_keys_top (Or.inr rfl) ⟨p, hp, hpp⟩
        · subst hf
          exact fam_keys_top (Or.inr rfl) ⟨p, hp, hpp⟩
  | listOf hb hc => exact present_of fun _ hv => MayOut.changing hb hc hv
  | body hb h₁ hp₁ => exact fam_bodyOp_top hb ⟨_, h₁, hp₁⟩
  | element hk => exact present_of fun _ hv => MayOut.unknown (isElement_of_bound hk) hv
  | pick hx => exact absurd hf (flows_pick hx)
  | keyElem hx h₁ hp₁ => exact fam_keys_top hx ⟨_, h₁, hp₁⟩
  | keyPlace hx h₁ hp₁ => exact fam_keys_top hx ⟨_, h₁, hp₁⟩
  | supplied hb =>
    simp only [Place.Flows] at hf
    obtain ⟨e, Ψ, hb', -⟩ := hf
    rw [hb] at hb'
    cases hb'

/-- **Row 5, `project`.** A projection that reads the member of an instance its operand may be
(`AStep.member`, `ElemFrom.member`), where the member may have a `present` source, may have one. -/
theorem fam_member_top {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
    {D : Definition} {m : MemberDecl} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hρ : MayBePresent w ⟨j.frame l, m.expr⟩) : MayBePresent w ⟨Φ, .project e l ds ty⟩ := by
  obtain ⟨p, hp, hpp⟩ := hρ
  refine ⟨p, MayOut.step (AStep.member hj hD hm (single_eq _ _)) ?_, hpp⟩
  intro r _ x h
  exact single_valid hp r x h

/-- **Row 5, fallback.** A `given` that takes its fallback (`ElemFrom.fallback`,
`Step.givenFallback`), where the fallback may have a `present` source, may have one. -/
theorem fam_fallback_top {Φ : Frame} {l : Nat} {e : Expr} (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.keyOf l) = none) (hρ : MayBePresent w ⟨Φ, e⟩) :
    MayBePresent w ⟨Φ, .given l (some e)⟩ := by
  obtain ⟨p, hp, hpp⟩ := hρ
  exact present_by_step hp hpp (Step.givenFallback hb hr (single_eq _ _))
    (not_element fun _ h => by cases h) (no_body rfl)

end Family

end QueryDepthW

end Lemma.Ir
