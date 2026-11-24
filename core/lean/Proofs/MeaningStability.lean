import Specification.Guarantees

/-! Stability (`CORE.md` 12, 6): more data changes no outcome without open keys, and turns no veto
without asked keys into a value.

The proof is by induction on the derivation under the smaller request. Under the larger one a site has
the same rule, and what both read has analyses that are stable. -/

namespace Lemma.Meaning

namespace MeaningStability

variable {P : Program} {σ σ' : Request}

/-! ## Stable analyses -/

/-- An analysis is stable in another one, with more data. -/
def Keeps (a a' : Analysis) : Prop :=
  (a.opened = ∅ → a'.outcome = a.outcome ∧ a'.opened = ∅) ∧
    ((∃ r, a.outcome = .veto r) → a.asked = ∅ → ∃ r, a'.outcome = .veto r)

theorem keeps_refl (a : Analysis) : Keeps a a := ⟨fun h => ⟨rfl, h⟩, fun h _ => h⟩

theorem keeps_open {a a' : Analysis} (h : a.opened ≠ ∅)
    (h' : (∃ r, a.outcome = .veto r) → a.asked ≠ ∅) : Keeps a a' :=
  ⟨fun e => absurd e h, fun v e => absurd e (h' v)⟩

theorem mk_outcome (o : Outcome) (K A : Set Key) : (mk o K A).outcome = o := by
  cases o <;> rfl

theorem mk_opened (o : Outcome) (K A : Set Key) : (mk o K A).opened = K := by
  cases o <;> rfl

theorem mk_asked {o : Outcome} (K A : Set Key) (h : ∃ r, o = .veto r) : (mk o K A).asked = A := by
  obtain ⟨r, rfl⟩ := h
  rfl

theorem union_empty {l : List (Set Key)} : union l = ∅ ↔ ∀ s ∈ l, s = ∅ := by
  constructor
  · intro h s hs
    apply Set.eq_empty_of_forall_notMem
    intro k hk
    have : k ∈ union l := ⟨s, hs, hk⟩
    rw [h] at this
    exact this
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨s, hs, hk⟩
    rw [h s hs] at hk
    exact hk

theorem not_value {a : Analysis} {r : Reason} (h : a.outcome = .veto r) : ¬ a.IsValue := by
  rintro ⟨v, hv⟩
  rw [h] at hv
  cases hv

theorem not_value_veto {a : Analysis} (h : ¬ a.IsValue) : ∃ r, a.outcome = .veto r := by
  cases e : a.outcome with
  | value v => exact absurd ⟨v, e⟩ h
  | veto r => exact ⟨r, rfl⟩

theorem dependent_open {a b c : Analysis} (h : a.opened ≠ ∅) : Keeps (dependent a b) c := by
  apply keeps_open
  · rw [dependent, mk_opened]
    exact fun e => h (Set.union_empty_iff.1 e).1
  · intro hv
    rw [dependent, mk_outcome] at hv
    rw [dependent, mk_asked _ _ hv]
    exact fun e => h (Set.union_empty_iff.1 e).1

theorem dependent_keeps {a a' b b' : Analysis} (h' : a'.opened = ∅)
    (hb : Keeps b b') : Keeps (dependent a b) (dependent a' b') := by
  simp only [Keeps, dependent, mk_outcome, mk_opened, Set.union_empty_iff]
  refine ⟨fun e => ⟨(hb.1 e.2).1, h', (hb.1 e.2).2⟩, ?_⟩
  intro hv e
  rw [mk_asked _ _ hv] at e
  exact hb.2 hv (Set.union_empty_iff.1 e).2

theorem probe_keeps {a a' : Analysis} (h : Keeps a a') : Keeps (probe a) (probe a') := by
  constructor
  · intro e
    obtain ⟨ho, hk⟩ := h.1 e
    exact ⟨by rw [probe, probe, ho], hk⟩
  · rintro ⟨r, hr⟩
    cases hr

theorem checked_veto (ρ : Reason) {a : Analysis} (h : ∃ r, a.outcome = .veto r) :
    checked ρ a = a := by
  obtain ⟨r, hr⟩ := h
  unfold checked
  rw [hr]

theorem checked_keeps (ρ : Reason) {a a' : Analysis} (h : Keeps a a') :
    Keeps (checked ρ a) (checked ρ a') := by
  by_cases hf : a.outcome = .value (.boolean false)
  · have e : checked ρ a = ⟨.veto ρ, a.opened, a.opened⟩ := by
      unfold checked
      rw [hf]
    rw [e]
    have same : a.opened = ∅ → checked ρ a' = ⟨.veto ρ, a'.opened, a'.opened⟩ := by
      intro k
      unfold checked
      rw [(h.1 k).1, hf]
    constructor
    · intro k
      rw [same k]
      exact ⟨rfl, (h.1 k).2⟩
    · intro _ k
      rw [same k]
      exact ⟨ρ, rfl⟩
  · have plain : ∀ {b : Analysis}, b.outcome ≠ .value (.boolean false) → checked ρ b = b := by
      intro b hb
      unfold checked
      split
      · exact absurd ‹_› hb
      · rfl
    rw [plain hf]
    constructor
    · intro k
      obtain ⟨ho, hk⟩ := h.1 k
      rw [plain (by rw [ho]; exact hf)]
      exact ⟨ho, hk⟩
    · intro hv k
      have hv' := h.2 hv k
      rw [checked_veto ρ hv']
      exact hv'

/-! ## Reads of both derivations -/

/-- What is read at one site is stable. -/
def Agree (rs rs' : List Read) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs', r'.site = r.site → Keeps r.analysis r'.analysis

/-- What is read at one position is stable. -/
def Near (rs rs' : List Read) : Prop :=
  ∀ (n : Nat) (r r' : Read), rs[n]? = some r → rs'[n]? = some r' → Keeps r.analysis r'.analysis

theorem Agree.mono {rs rs' ss ss' : List Read} (h : Agree rs rs') (hs : ∀ r ∈ ss, r ∈ rs)
    (hs' : ∀ r ∈ ss', r ∈ rs') : Agree ss ss' :=
  fun r hr r' hr' e => h r (hs r hr) r' (hs' r' hr') e

theorem Agree.tail {r r' : Read} {rs rs' : List Read} (h : Agree (r :: rs) (r' :: rs')) :
    Agree rs rs' :=
  h.mono (fun _ => List.mem_cons_of_mem _) (fun _ => List.mem_cons_of_mem _)

theorem Agree.head {s : Site} {a a' : Analysis} {w w' : Prop} {rs rs' : List Read}
    (h : Agree (⟨s, a, w⟩ :: rs) (⟨s, a', w'⟩ :: rs')) : Keeps a a' :=
  h _ List.mem_cons_self _ List.mem_cons_self rfl

theorem Near.tail {r r' : Read} {rs rs' : List Read} (h : Near (r :: rs) (r' :: rs')) :
    Near rs rs' := fun n a b ha hb => h (n + 1) a b (by simpa using ha) (by simpa using hb)

theorem Near.head {r r' : Read} {rs rs' : List Read} (h : Near (r :: rs) (r' :: rs')) :
    Keeps r.analysis r'.analysis := h 0 r r' rfl rfl

variable {stops ends : Analysis → Prop}

theorem walk_site {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs) :
    ∀ (n : Nat) (r : Read), rs[n]? = some r → ss[n]? = some r.site := by
  induction h with
  | done => intro n r h; simp at h
  | stop _ =>
    intro n r h
    cases n with
    | zero => cases h; rfl
    | succ n => simp at h
  | go _ _ ih =>
    intro n r h
    cases n with
    | zero => cases h; rfl
    | succ n => simpa using ih n r (by simpa using h)

theorem walk_near {w w' : Prop} {ss : List Site} {rs rs' : List Read}
    (h : Walk stops ends w ss rs) (h' : Walk stops ends w' ss rs') (ha : Agree rs rs') :
    Near rs rs' := by
  intro n r r' hr hr'
  refine ha r (List.mem_of_getElem? hr) r' (List.mem_of_getElem? hr') ?_
  have e := walk_site h n r hr
  rw [walk_site h' n r' hr'] at e
  exact Option.some.inj e

/-- A walk whose reads are settled is the same. -/
theorem walk_settled (hs : ∀ {a a' : Analysis}, a.opened = ∅ → a'.opened = ∅ →
      a'.outcome = a.outcome → (stops a ↔ stops a'))
    {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs) :
    ∀ {w' : Prop} {rs' : List Read}, Walk stops ends w' ss rs' → Near rs rs' →
      (∀ r ∈ rs, r.analysis.opened = ∅) →
      (analyses rs').map (·.outcome) = (analyses rs).map (·.outcome) ∧
        ∀ r ∈ rs', r.analysis.opened = ∅ := by
  induction h with
  | done =>
    intro w' rs' h' _ _
    cases h'
    exact ⟨rfl, by simp⟩
  | @stop w s ss a ha =>
    intro w' rs' h' hn ho
    have oa : a.opened = ∅ := ho _ List.mem_cons_self
    cases h' with
    | stop _ =>
      obtain ⟨e, e'⟩ := hn.head.1 oa
      exact ⟨by simpa [analyses] using e, by simpa using e'⟩
    | go hna _ =>
      obtain ⟨e, e'⟩ := hn.head.1 oa
      exact absurd ((hs oa e' e).1 ha) hna
  | @go w s ss a rs ha _ ih =>
    intro w' rs' h' hn ho
    have oa : a.opened = ∅ := ho _ List.mem_cons_self
    cases h' with
    | stop ha' =>
      obtain ⟨e, e'⟩ := hn.head.1 oa
      exact absurd ((hs oa e' e).2 ha') ha
    | go _ hw =>
      obtain ⟨e, e'⟩ := hn.head.1 oa
      obtain ⟨i, i'⟩ := ih hw hn.tail (fun r hr => ho r (List.mem_cons_of_mem _ hr))
      constructor
      · simp only [analyses, List.map_cons, List.cons.injEq] at i ⊢
        exact ⟨e, i⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact e'
        · exact i' r hr

/-- A walk meets what another one reads, unless it stops before. -/
theorem walk_meets {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs) :
    ∀ {w' : Prop} {rs' : List Read}, Walk stops ends w' ss rs' → Near rs rs' → ∀ r ∈ rs,
      (∃ r' ∈ rs', Keeps r.analysis r'.analysis) ∨ ∃ r' ∈ rs', stops r'.analysis := by
  induction h with
  | done => intro w' rs' _ _ r hr; simp at hr
  | stop _ =>
    intro w' rs' h' hn r hr
    cases List.mem_singleton.1 hr
    cases h' with
    | stop _ => exact .inl ⟨_, List.mem_cons_self, hn.head⟩
    | go _ _ => exact .inl ⟨_, List.mem_cons_self, hn.head⟩
  | go _ _ ih =>
    intro w' rs' h' hn r hr
    cases h' with
    | stop hs => exact .inr ⟨_, List.mem_cons_self, hs⟩
    | go _ hw =>
      rcases List.mem_cons.1 hr with rfl | hr
      · exact .inl ⟨_, List.mem_cons_self, hn.head⟩
      · rcases ih hw hn.tail r hr with ⟨r', hr', k⟩ | ⟨r', hr', k⟩
        · exact .inl ⟨r', List.mem_cons_of_mem _ hr', k⟩
        · exact .inr ⟨r', List.mem_cons_of_mem _ hr', k⟩

/-! ## Strict operators -/

theorem hard_congr {a a' : Analysis} (h : a'.outcome = a.outcome) : a.Hard ↔ a'.Hard := by
  simp only [Analysis.Hard, h]

theorem value_congr {a a' : Analysis} (h : a'.outcome = a.outcome) : a.IsValue ↔ a'.IsValue := by
  simp only [Analysis.IsValue, h]

theorem forall_outcome {p : Analysis → Prop} {as as' : List Analysis}
    (hp : ∀ {a a' : Analysis}, a'.outcome = a.outcome → (p a ↔ p a'))
    (h : as'.map (·.outcome) = as.map (·.outcome)) : (∀ a ∈ as, p a) → ∀ a ∈ as', p a := by
  intro ha a' ha'
  have hm : a'.outcome ∈ as.map (·.outcome) := by
    rw [← h]
    exact List.mem_map_of_mem ha'
  obtain ⟨a, hm, e⟩ := List.mem_map.1 hm
  exact (hp e.symm).1 (ha a hm)

theorem first_unique {p : Analysis → Prop}
    (hp : ∀ {a a' : Analysis}, a'.outcome = a.outcome → (p a ↔ p a')) {a a' : Analysis}
    (ha : ¬ p a) (ha' : ¬ p a') {after after' : List Analysis} :
    ∀ {before before' : List Analysis},
      (before' ++ a' :: after').map (·.outcome) = (before ++ a :: after).map (·.outcome) →
      (∀ b ∈ before, p b) → (∀ b ∈ before', p b) → a'.outcome = a.outcome
  | [], [], e, _, _ => by simp at e; exact e.1
  | [], b' :: _, e, _, h' => by
    simp at e
    exact absurd ((hp e.1).2 (h' b' List.mem_cons_self)) ha
  | b :: _, [], e, h, _ => by
    simp at e
    exact absurd ((hp e.1).1 (h b List.mem_cons_self)) ha'
  | b :: before, b' :: before', e, h, h' => by
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at e
    exact first_unique hp ha ha' e.2 (fun c hc => h c (List.mem_cons_of_mem _ hc))
      (fun c hc => h' c (List.mem_cons_of_mem _ hc))

theorem values_of {as : List Analysis} {vs : List Value}
    (h : as.map (·.outcome) = vs.map .value) : ∀ a ∈ as, a.IsValue := by
  intro a ha
  have hm : a.outcome ∈ vs.map Outcome.value := by
    rw [← h]
    exact List.mem_map_of_mem ha
  obtain ⟨v, _, e⟩ := List.mem_map.1 hm
  exact ⟨v, e.symm⟩

theorem hard_not_value {a : Analysis} (h : a.Hard) : ¬ a.IsValue := by
  obtain ⟨r, e, _⟩ := h
  exact not_value e

theorem strictOut_unique {f : List Value → Option Outcome} {as as' : List Analysis}
    {o o' : Outcome} (e : as'.map (·.outcome) = as.map (·.outcome)) (h : StrictOut f as o)
    (h' : StrictOut f as' o') : o' = o := by
  have ne : ∀ {a a' : Analysis}, a'.outcome = a.outcome → (¬ a.Hard ↔ ¬ a'.Hard) :=
    fun e => not_congr (hard_congr e)
  cases h with
  | @stop before a after r hb ha hr =>
    have hard : a.Hard := ⟨r, ha, hr⟩
    have hm : a ∈ before ++ a :: after := by simp
    cases h' with
    | @stop before' a' after' r' hb' ha' hr' =>
      have := first_unique ne (not_not.2 hard) (not_not.2 ⟨r', ha', hr'⟩) e hb hb'
      rw [ha, ha'] at this
      exact this
    | missing hn _ => exact absurd hard (forall_outcome ne e.symm hn a hm)
    | value hv _ =>
      exact absurd (forall_outcome value_congr e.symm (values_of hv) a hm) (hard_not_value hard)
  | missing hn hx =>
    cases h' with
    | @stop before' a' after' r' hb' ha' hr' =>
      exact absurd ⟨r', ha', hr'⟩ (forall_outcome ne e hn a' (by simp))
    | missing _ _ =>
      congr 2
      ext k
      have key : ∀ l : List Analysis, (∃ a ∈ l, ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K) ↔
          ∃ o ∈ l.map (·.outcome), ∃ K, o = .veto (.missing K) ∧ k ∈ K := by
        intro l
        simp only [List.mem_map, exists_exists_and_eq_and]
      simp only [Set.mem_ofPred_eq]
      rw [key, key, e]
    | value hv _ =>
      obtain ⟨a, ha, hx⟩ := hx
      exact absurd (forall_outcome value_congr e.symm (values_of hv) a ha) hx
  | @value _ vs _ hv hf =>
    cases h' with
    | @stop before' a' after' r' hb' ha' hr' =>
      exact absurd (forall_outcome value_congr e (values_of hv) a' (by simp)) (not_value ha')
    | missing _ hx =>
      obtain ⟨a, ha, hx⟩ := hx
      exact absurd (forall_outcome value_congr e (values_of hv) a ha) hx
    | @value _ vs' _ hv' hf' =>
      have hvs : vs' = vs := by
        have : vs'.map Outcome.value = vs.map Outcome.value := by rw [← hv', ← hv, e]
        exact List.map_injective_iff.2 (fun a b h => Outcome.value.inj h) this
      rw [hvs, hf] at hf'
      exact (Option.some.inj hf').symm

theorem strictOut_veto {f : List Value → Option Outcome} {as : List Analysis} {o : Outcome}
    (h : StrictOut f as o) {a : Analysis} (ha : a ∈ as) (hv : ¬ a.IsValue) :
    ∃ r, o = .veto r := by
  cases h with
  | stop _ _ _ => exact ⟨_, rfl⟩
  | missing _ _ => exact ⟨_, rfl⟩
  | value h _ => exact absurd (values_of h a ha) hv

theorem mem_analyses {rs : List Read} {a : Analysis} (h : a ∈ analyses rs) :
    ∃ r ∈ rs, r.analysis = a := List.mem_map.1 h

theorem analyses_mem {rs : List Read} {r : Read} (h : r ∈ rs) : r.analysis ∈ analyses rs :=
  List.mem_map_of_mem h

theorem union_opened {as : List Analysis} :
    union (as.map (·.opened)) = ∅ ↔ ∀ a ∈ as, a.opened = ∅ := by
  simp [union_empty]

theorem strictly_near {ss : List Site} {f : List Value → Option Outcome} {a a' : Analysis}
    {rs rs' : List Read} (h : Strictly ss f a rs) (h' : Strictly ss f a' rs') (hn : Near rs rs') :
    Keeps a a' := by
  obtain ⟨hw, ho⟩ := h
  obtain ⟨hw', ho'⟩ := h'
  have definitive : ∀ {a a' : Analysis}, a.opened = ∅ → a'.opened = ∅ → a'.outcome = a.outcome →
      (a.Definitive ↔ a'.Definitive) := by
    intro a a' e e' eo
    simp only [Analysis.Definitive, Analysis.Settled, e, e', hard_congr eo]
  have settled : (∀ r ∈ rs, r.analysis.opened = ∅) → _ :=
    fun k => walk_settled definitive hw hw' hn k
  have all : (∀ b ∈ analyses rs, b.opened = ∅) → ∀ r ∈ rs, r.analysis.opened = ∅ :=
    fun k r hr => k _ (analyses_mem hr)
  have meets : ∀ r ∈ rs, ¬ r.analysis.IsValue → r.analysis.asked = ∅ ∨ r.analysis.opened = ∅ →
      ∃ b ∈ analyses rs', ¬ b.IsValue := by
    intro r hr hv hk
    rcases walk_meets hw hw' hn r hr with ⟨r', hr', k⟩ | ⟨r', hr', hd⟩
    · refine ⟨r'.analysis, analyses_mem hr', ?_⟩
      rcases hk with hk | hk
      · obtain ⟨q, e⟩ := k.2 (not_value_veto hv) hk
        exact not_value e
      · rw [← value_congr (k.1 hk).1]
        exact hv
    · exact ⟨r'.analysis, analyses_mem hr', hard_not_value hd.2⟩
  constructor
  · intro k
    simp only [strictOf, mk_opened, mk_outcome] at k ⊢
    obtain ⟨e, e'⟩ := settled (all (union_opened.1 k))
    refine ⟨strictOut_unique e ho ho', union_opened.2 ?_⟩
    intro b hb
    obtain ⟨r, hr, rfl⟩ := mem_analyses hb
    exact e' r hr
  · intro hv k
    simp only [strictOf, mk_outcome] at hv ⊢
    rw [strictOf, mk_asked _ _ hv] at k
    split at k
    · rename_i hd
      obtain ⟨b, hb, hs, hh⟩ := hd
      obtain ⟨r, hr, rfl⟩ := mem_analyses hb
      obtain ⟨c, hc, hcv⟩ := meets r hr (hard_not_value hh) (.inr hs)
      exact strictOut_veto ho' hc hcv
    · have none : ∀ r ∈ rs, r.analysis.askOrOpen = ∅ := fun r hr =>
        union_empty.1 k _ (List.mem_map_of_mem (analyses_mem hr))
      by_cases hx : ∃ r ∈ rs, ¬ r.analysis.IsValue
      · obtain ⟨r, hr, hrv⟩ := hx
        obtain ⟨q, e⟩ := not_value_veto hrv
        have hk := none r hr
        simp only [Analysis.askOrOpen, e] at hk
        obtain ⟨c, hc, hcv⟩ := meets r hr hrv (.inl hk)
        exact strictOut_veto ho' hc hcv
      · push Not at hx
        have k' : ∀ r ∈ rs, r.analysis.opened = ∅ := by
          intro r hr
          obtain ⟨v, e⟩ := hx r hr
          have hk := none r hr
          simp only [Analysis.askOrOpen, e] at hk
          exact hk
        rw [strictOut_unique (settled k').1 ho ho']
        exact hv

theorem strictly_keeps {ss : List Site} {f : List Value → Option Outcome} {a a' : Analysis}
    {rs rs' : List Read} (h : Strictly ss f a rs) (h' : Strictly ss f a' rs') (hn : Agree rs rs') :
    Keeps a a' := by
  have w := h
  have w' := h'
  obtain ⟨hw, -⟩ := w
  obtain ⟨hw', -⟩ := w'
  exact strictly_near h h' (walk_near hw hw' hn)

/-! ## Junctions -/

theorem absorbs_congr {β : Bool} {a a' : Analysis} (h : a'.outcome = a.outcome) :
    a.Absorbs β ↔ a'.Absorbs β := by
  simp only [Analysis.Absorbs, h]

theorem junctionOut_unique {β : Bool} {as as' : List Analysis} {o o' : Outcome}
    (e : as'.map (·.outcome) = as.map (·.outcome)) (h : JunctionOut β as o)
    (h' : JunctionOut β as' o') : o' = o := by
  have ne : ∀ {a a' : Analysis}, a'.outcome = a.outcome → (¬ a.Absorbs β ↔ ¬ a'.Absorbs β) :=
    fun e => not_congr (absorbs_congr e)
  have not_all : ∀ {l : List Analysis}, (∀ a ∈ l, a.outcome = .value (.boolean !β)) →
      ∀ a ∈ l, ¬ a.Absorbs β := by
    intro l hl a ha hab
    rw [Analysis.Absorbs, hl a ha] at hab
    cases β <;> simp at hab
  have all_congr : ∀ {a a' : Analysis}, a'.outcome = a.outcome →
      (a.outcome = .value (.boolean !β) ↔ a'.outcome = .value (.boolean !β)) := by
    intro a a' e
    rw [e]
  cases h with
  | @absorbed _ a _ _ hab =>
    cases h' with
    | absorbed _ _ => rfl
    | veto hn _ _ => exact absurd hab (forall_outcome ne e.symm (fun x hx => (hn x hx).2) a (by simp))
    | all hl => exact absurd hab (forall_outcome ne e.symm (not_all hl) a (by simp))
  | @veto before a after r hn hb ha =>
    cases h' with
    | @absorbed _ b _ _ hab =>
      exact absurd hab (forall_outcome ne e (fun x hx => (hn x hx).2) b (by simp))
    | @veto before' a' after' r' hn' hb' ha' =>
      have := first_unique value_congr (not_value ha) (not_value ha') e hb hb'
      rw [ha, ha'] at this
      exact this
    | all hl =>
      have := forall_outcome all_congr e.symm hl a (by simp)
      rw [ha] at this
      cases this
  | all hl =>
    cases h' with
    | @absorbed _ b _ _ hab =>
      exact absurd hab (forall_outcome ne e (not_all hl) b (by simp))
    | @veto before' a' after' r' hn' hb' ha' =>
      have := forall_outcome all_congr e hl a' (by simp)
      rw [ha'] at this
      cases this
    | all _ => rfl

theorem decided {β : Bool} {as : List Analysis} {o : Outcome} (h : ∃ a ∈ as, a.Decides β) :
    junctionOf β as o = settledValue (.boolean β) := by
  unfold junctionOf
  split
  · rfl
  · exact absurd h ‹_›

theorem undecided {β : Bool} {as : List Analysis} {o : Outcome} (h : ¬ ∃ a ∈ as, a.Decides β) :
    junctionOf β as o = mk o (union (as.map (·.opened))) (union (as.map (·.opened))) := by
  unfold junctionOf
  split
  · exact absurd ‹_› h
  · rfl

theorem joined_keeps {β : Bool} {ss : List Site} {a a' : Analysis} {rs rs' : List Read}
    (h : Joined β ss a rs) (h' : Joined β ss a' rs') (ha : Agree rs rs') : Keeps a a' := by
  obtain @⟨_, o, hw, ho⟩ := h
  obtain @⟨_, o', hw', ho'⟩ := h'
  have hn := walk_near hw hw' ha
  have decides : ∀ {a a' : Analysis}, a.opened = ∅ → a'.opened = ∅ → a'.outcome = a.outcome →
      (a.Decides β ↔ a'.Decides β) := by
    intro a a' e e' eo
    simp only [Analysis.Decides, Analysis.Settled, e, e', absorbs_congr eo]
  by_cases hd : ∃ a ∈ analyses rs, a.Decides β
  · have hd' : ∃ a ∈ analyses rs', a.Decides β := by
      obtain ⟨b, hb, hs⟩ := hd
      obtain ⟨r, hr, rfl⟩ := mem_analyses hb
      rcases walk_meets hw hw' hn r hr with ⟨r', hr', k⟩ | ⟨r', hr', hd⟩
      · obtain ⟨e, e'⟩ := k.1 hs.1
        exact ⟨_, analyses_mem hr', (decides hs.1 e' e).1 hs⟩
      · exact ⟨_, analyses_mem hr', hd⟩
    rw [decided hd, decided hd']
    exact keeps_refl _
  · have main : (∀ b ∈ analyses rs, b.opened = ∅) →
        (junctionOf β (analyses rs') o').outcome = o ∧
          (junctionOf β (analyses rs') o').opened = ∅ := by
      intro k
      obtain ⟨e, e'⟩ := walk_settled decides hw hw' hn (fun r hr => k _ (analyses_mem hr))
      have k' : ∀ b ∈ analyses rs', b.opened = ∅ := by
        intro b hb
        obtain ⟨r, hr, rfl⟩ := mem_analyses hb
        exact e' r hr
      have hd' : ¬ ∃ a ∈ analyses rs', a.Decides β := by
        rintro ⟨b, hb, hs⟩
        have hm : b.outcome ∈ (analyses rs).map (·.outcome) := by
          rw [← e]
          exact List.mem_map_of_mem hb
        obtain ⟨c, hc, ec⟩ := List.mem_map.1 hm
        exact hd ⟨c, hc, (decides (k c hc) (k' b hb) ec.symm).2 hs⟩
      rw [undecided hd', mk_outcome, mk_opened]
      exact ⟨junctionOut_unique e ho ho', union_opened.2 k'⟩
    rw [undecided hd]
    constructor
    · intro k
      rw [mk_opened] at k
      rw [mk_outcome]
      exact main (union_opened.1 k)
    · intro hv k
      rw [mk_outcome] at hv
      rw [mk_asked _ _ hv] at k
      rw [(main (union_opened.1 k)).1]
      exact hv

/-! ## Dependence, choices and owners -/

theorem headed_keeps {s : Site} {rest rest' : Value → Analysis → List Read → Prop}
    {a a' : Analysis} {rs rs' : List Read} (h : Headed s rest a rs) (h' : Headed s rest' a' rs')
    (ha : Agree rs rs') (hr : ∀ {v b b' qs qs'}, rest v b qs → rest' v b' qs' → Agree qs qs' →
      Keeps b b') : Keeps a a' := by
  cases h with
  | @value a b v qs e hb =>
    by_cases ho : a.opened = ∅
    · cases h' with
      | @value a' b' v' qs' e' hb' =>
        obtain ⟨k, k'⟩ := ha.head.1 ho
        rw [e, e'] at k
        cases k
        exact dependent_keeps k' (hr hb hb' ha.tail)
      | veto e' =>
        have k := (ha.head.1 ho).1
        rw [e, e'] at k
        cases k
    · exact dependent_open ho
  | veto e =>
    cases h' with
    | value e' hb' =>
      have k := ha.head
      apply keeps_open
      · intro ho
        have := (k.1 ho).1
        rw [e, e'] at this
        cases this
      · intro hv ho
        obtain ⟨q, hq⟩ := k.2 hv ho
        rw [e'] at hq
        cases hq
    | veto e' => exact ha.head

theorem branch_keeps {c b d a' : Analysis} (hc : ¬ c.Settled)
    (h : (∃ r, b.outcome = .veto r) → b.asked = ∅ → (∃ r, d.outcome = .veto r) → d.asked = ∅ →
      ∃ r, a'.outcome = .veto r) : Keeps (branchOf c b d) a' := by
  constructor
  · intro k
    rw [branchOf, mk_opened] at k
    exact absurd (Set.union_empty_iff.1 (Set.union_empty_iff.1 k).1).1 hc
  · intro hv k
    rw [branchOf, mk_outcome] at hv
    rw [branchOf, mk_asked _ _ hv] at k
    split at k
    · exact absurd (Set.union_empty_iff.1 (Set.union_empty_iff.1 k).1).1 hc
    · rename_i hy
      simp only [Analysis.CanYield, not_or, not_not] at hy
      exact h (not_value_veto hy.1.1) hy.1.2 (not_value_veto hy.2.1) hy.2.2

theorem chosen_keeps {last last' : Prop → Analysis → List Read → Prop}
    (hl : ∀ {w w' b b' qs qs'}, last w b qs → last' w' b' qs' → Agree qs qs' → Keeps b b')
    {w : Prop} {cs : List (Site × Site)} {a : Analysis} {rs : List Read}
    (h : Chosen last w cs a rs) : ∀ {w' : Prop} {a' : Analysis} {rs' : List Read},
      Chosen last' w' cs a' rs' → Agree rs rs' → Keeps a a' := by
  induction h with
  | last hb =>
    intro w' a' rs' h' ha
    cases h' with
    | last hb' => exact hl hb hb' ha
  | yes hs e =>
    intro w' a' rs' h' ha
    cases h' with
    | yes hs' e' => exact ha.tail.head
    | no hs' e' _ =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
    | fixed hs' e' =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
    | unsettled hs' _ _ => exact absurd (ha.head.1 hs).2 hs'
  | no hs e _ ih =>
    intro w' a' rs' h' ha
    cases h' with
    | yes hs' e' =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
    | no hs' e' hb' => exact ih hb' ha.tail
    | fixed hs' e' =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
    | unsettled hs' _ _ => exact absurd (ha.head.1 hs).2 hs'
  | fixed hs e =>
    intro w' a' rs' h' ha
    cases h' with
    | yes hs' e' =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
    | no hs' e' hb' =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
    | fixed hs' e' =>
      have k := (ha.head.1 hs).1
      rw [e, e'] at k
      cases k
      exact keeps_refl _
    | unsettled hs' _ _ => exact absurd (ha.head.1 hs).2 hs'
  | @unsettled w c b cs a e d rs hs _ _ ih =>
    intro w' a' rs' h' ha
    apply branch_keeps hs
    intro hb kb hd kd
    have body : ∀ {q : Analysis} {v : Prop}, ⟨b, q, v⟩ ∈ rs' → ∃ r, q.outcome = .veto r :=
      fun {q v} hm =>
        (ha ⟨b, e, _⟩ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨b, q, v⟩ hm
          rfl).2 hb kb
    have later : ∀ {qs : List Read} {q : Analysis} {v : Prop}, Chosen last' v cs q qs →
        (∀ r ∈ qs, r ∈ rs') → ∃ r, q.outcome = .veto r := by
      intro qs q v hq hm
      exact (ih hq (ha.mono
        (fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) hm)).2 hd kd
    cases h' with
    | yes hs' e' => exact body (List.mem_cons_of_mem _ List.mem_cons_self)
    | no hs' e' hq => exact later hq (fun r hr => List.mem_cons_of_mem _ hr)
    | fixed hs' e' => exact ⟨_, rfl⟩
    | unsettled hs' _ hq =>
      rw [branchOf, mk_outcome]
      unfold branchOut
      split
      · exact body (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact later hq (fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      · exact ⟨_, rfl⟩

theorem follows_keeps {s : Site} {w w' : Prop} {b b' : Analysis} {qs qs' : List Read}
    (h : Follows s w b qs) (h' : Follows s w' b' qs') (ha : Agree qs qs') : Keeps b b' := by
  cases h
  cases h'
  exact ha.head

theorem forced_keeps {ℓ : Thunk} {b b' : Analysis} {qs qs' : List Read}
    (h : Forced ℓ b qs) (h' : Forced ℓ b' qs') (ha : Agree qs qs') : Keeps b b' := by
  cases h with
  | ready =>
    cases h'
    exact keeps_refl _
  | term =>
    cases h'
    exact ha.head

theorem owned_keeps {Φ : Frame} {ω : Option Term}
    {rest rest' : Option Instance → Analysis → List Read → Prop} {a a' : Analysis}
    {rs rs' : List Read} (h : Owned Φ ω rest a rs) (h' : Owned Φ ω rest' a' rs')
    (ha : Agree rs rs') (hr : ∀ {w b b' qs qs'}, rest w b qs → rest' w b' qs' → Agree qs qs' →
      Keeps b b') : Keeps a a' := by
  cases h with
  | nobody e hb =>
    cases h' with
    | nobody _ hb' => exact hr hb hb' ha
    | somebody e' _ => rw [e] at e'; cases e'
  | somebody e hb =>
    cases h' with
    | nobody e' _ => rw [e] at e'; cases e'
    | somebody e' hb' =>
      rw [e] at e'
      cases e'
      refine headed_keeps hb hb' ha ?_
      rintro v b b' qs qs' ⟨w, rfl, k⟩ ⟨w', ew, k'⟩ hq
      cases ew
      exact hr k k' hq

theorem sized_keeps {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    {w : Option Instance} {b b' : Analysis} {qs qs' : List Read} (h : Sized P F us f w b qs)
    (h' : Sized P F us f w b' qs') (ha : Agree qs qs') : Keeps b b' := by
  cases h with
  | literals e =>
    cases h' with
    | literals e' =>
      rw [e] at e'
      cases e'
      exact keeps_refl _
  | scales hb =>
    cases h' with
    | scales hb' => exact strictly_keeps hb hb' ha

/-! ## Parameters and lists -/

theorem given_none {i : Instance} {x : Nat} {D : Definition} {p : Parameter} {a : Analysis}
    (h : Derives P σ (.given i x) a) (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (hs : σ (i.path ++ [.label p.label]) = none)
    (hl : p.list = false) : ¬ a.IsValue := by
  cases h with
  | mk hr _ =>
    cases hr with
    | given hD' hp' hg =>
      rw [hD] at hD'
      cases hD'
      rw [hp] at hp'
      cases hp'
      cases hg with
      | plain e _ _ _ => rw [hs] at e; cases e
      | measures e _ _ _ => rw [hs] at e; cases e
      | rows e _ _ => rw [hs] at e; cases e
      | noElements _ e => rw [hl] at e; cases e
      | nothing _ _ => exact not_value rfl

theorem gives_keeps {i : Instance} {x : Nat} {D : Definition} {p : Parameter}
    {refusal refusal' : Nat → Reason} {a a' : Analysis} {rs rs' : List Read}
    (same : ∀ k g, σ k = some g → σ' k = some g)
    (req : σ (i.path ++ [.label p.label]) = none → σ' (i.path ++ [.label p.label]) ≠ none →
      p.default = none ∧ p.list = false)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (h : Gives' σ i x p refusal a rs) (hd : ∀ r ∈ rs, Derives P σ r.site r.analysis)
    (h' : Gives' σ' i x p refusal' a' rs') (ha : Agree rs rs') :
    Keeps a a' ∧ (a.IsValue → refusal' = refusal) := by
  cases h with
  | argument e =>
    cases h' with
    | argument e' =>
      rw [e] at e'
      cases e'
      exact ⟨ha.head, fun _ => rfl⟩
    | request e' _ => rw [e] at e'; cases e'
    | default e' _ _ => rw [e] at e'; cases e'
    | nothing e' _ _ => rw [e] at e'; cases e'
  | request e s =>
    have s' := same _ _ s
    cases h' with
    | argument e' => rw [e] at e'; cases e'
    | request _ _ => exact ⟨ha.head, fun _ => rfl⟩
    | default _ n _ => rw [s'] at n; cases n
    | nothing _ n _ => rw [s'] at n; cases n
  | default e s t =>
    cases h' with
    | argument e' => rw [e] at e'; cases e'
    | request _ g =>
      have := (req s (by rw [g]; simp)).1
      rw [t] at this
      cases this
    | default _ _ t' =>
      rw [t] at t'
      cases t'
      exact ⟨ha.head, fun _ => rfl⟩
    | nothing _ _ t' => rw [t] at t'; cases t'
  | nothing e s t =>
    cases h' with
    | argument e' => rw [e] at e'; cases e'
    | request _ g =>
      have hl := (req s (by rw [g]; simp)).2
      exact ⟨ha.head, fun hv => absurd hv (given_none (hd _ List.mem_cons_self) hD hp s hl)⟩
    | default _ _ t' => rw [t] at t'; cases t'
    | nothing _ _ _ => exact ⟨ha.head, fun _ => rfl⟩

theorem refined_keeps {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {a a' : Analysis} {rs rs' : List Read} (h : Refined i refusal cs v a rs)
    (h' : Refined i refusal cs v a' rs') (ha : Agree rs rs') : Keeps a a' := by
  obtain ⟨checks, hl, hc, hs⟩ := h
  obtain ⟨checks', hl', hc', hs'⟩ := h'
  have w := hs
  have w' := hs'
  obtain ⟨hw, -⟩ := w
  obtain ⟨hw', -⟩ := w'
  refine strictly_near hs hs' ?_
  intro n k k' hk hk'
  have site := walk_site hw n k hk
  have site' := walk_site hw' n k' hk'
  rw [List.getElem?_map] at site site'
  cases hn : cs[n]? with
  | none => rw [hn] at site; cases site
  | some c =>
    rw [hn] at site site'
    have se : k'.site = k.site := by
      rw [Option.map_some, Option.some.injEq] at site site'
      rw [← site, ← site']
    have lt : n < rs.length := by
      rw [← hl]
      exact (List.getElem?_eq_some_iff.1 hk).1
    have lt' : n < rs'.length := by
      rw [← hl']
      exact (List.getElem?_eq_some_iff.1 hk').1
    obtain ⟨s1, -, an⟩ := hc n c rs[n] k hn (List.getElem?_eq_getElem lt) hk
    obtain ⟨s1', -, an'⟩ := hc' n c rs'[n] k' hn (List.getElem?_eq_getElem lt') hk'
    rw [an, an']
    apply checked_keeps
    exact ha _ (List.getElem_mem lt) _ (List.getElem_mem lt') (by rw [← s1, ← s1', se])

theorem provides_keeps {i : Instance} {p : Parameter} {a a' : Analysis} {rs rs' : List Read}
    (inst : σ'.instant = σ.instant) (same : ∀ k g, σ k = some g → σ' k = some g)
    (req : σ (i.path ++ [.label p.label]) = none → σ' (i.path ++ [.label p.label]) ≠ none →
      p.default = none ∧ p.list = false)
    (h : Provides P σ i p a rs) (h' : Provides P σ' i p a' rs') (ha : Agree rs rs') :
    Keeps a a' := by
  cases h with
  | plain s m u e =>
    have s' := same _ _ s
    cases h' with
    | plain g _ _ e' =>
      rw [s'] at g
      cases g
      rw [inst, e] at e'
      cases e'
      exact keeps_refl _
    | measures _ m' _ _ => rw [m] at m'; cases m'
    | rows g _ _ =>
      rw [s'] at g
      cases g
      cases e
    | noElements g _ => rw [s'] at g; cases g
    | nothing g _ => rw [s'] at g; cases g
  | measures s m n hb =>
    have s' := same _ _ s
    cases h' with
    | plain _ m' _ _ => rw [m] at m'; cases m'
    | measures g m' _ hb' =>
      rw [s'] at g
      cases g
      rw [m] at m'
      cases m'
      rw [inst] at hb'
      exact owned_keeps hb hb' ha (fun k k' hq => sized_keeps k k' hq)
    | rows g _ m' => rw [m] at m'; cases m'
    | noElements g _ => rw [s'] at g; cases g
    | nothing g _ => rw [s'] at g; cases g
  | rows s d m =>
    have s' := same _ _ s
    cases h' with
    | plain g _ _ e' =>
      rw [s'] at g
      cases g
      cases e'
    | measures _ m' _ _ => rw [m] at m'; cases m'
    | rows g d' _ =>
      rw [s'] at g
      cases g
      rw [d] at d'
      cases d'
      exact keeps_refl _
    | noElements g _ => rw [s'] at g; cases g
    | nothing g _ => rw [s'] at g; cases g
  | noElements s l =>
    have clash : ∀ {g}, σ' (i.path ++ [.label p.label]) = some g → False := by
      intro g e
      have := (req s (by rw [e]; simp)).2
      rw [l] at this
      cases this
    cases h' with
    | plain g _ _ _ => exact (clash g).elim
    | measures g _ _ _ => exact (clash g).elim
    | rows g _ _ => exact (clash g).elim
    | noElements _ _ => exact keeps_refl _
    | nothing _ l' => rw [l] at l'; cases l'
  | nothing s l =>
    exact keeps_open (Set.singleton_ne_empty _) (fun _ => Set.singleton_ne_empty _)

theorem each_keeps {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {a a' : Analysis}
    {rs rs' : List Read} (h : Each' P Φ b ls op a rs) (h' : Each' P Φ b ls op a' rs')
    (ha : Agree rs rs') : Keeps a a' := by
  cases h with
  | map =>
    cases h' with
    | map => exact keeps_refl _
    | collect c _ => simp at c
  | collect c hb =>
    cases h' with
    | map => simp at c
    | collect _ hb' => exact strictly_keeps hb hb' ha
    | find _ => simp at c
    | quantifier _ => simp at c
  | find hb =>
    cases h' with
    | collect c _ => simp at c
    | find hb' =>
      refine chosen_keeps ?_ hb hb' ha
      rintro _ _ _ _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩ _
      exact keeps_refl _
  | quantifier hb =>
    cases h' with
    | collect c _ => simp at c
    | quantifier hb' => exact joined_keeps hb hb' ha

/-! ## The sites that read a request value -/

/-- No read is of a request value. -/
def Plain (rs : List Read) : Prop := ∀ r ∈ rs, ∀ i x, r.site ≠ .given i x

theorem Plain.nil : Plain [] := by
  intro r hr
  simp at hr

theorem Plain.cons {r : Read} {rs : List Read} (h : ∀ i x, r.site ≠ .given i x) (hs : Plain rs) :
    Plain (r :: rs) := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h
  · exact hs q hq

theorem Plain.one {Φ : Frame} {t : Term} {a : Analysis} {w : Prop} :
    Plain [⟨.term Φ t, a, w⟩] := Plain.cons (fun _ _ => by simp) .nil

/-- The site of a field is no request value. -/
theorem field_site {i : Instance} {label : Nat} {s : Site} (h : P.fieldSite i label = some s)
    (j : Instance) (x : Nat) : s ≠ .given j x := by
  unfold Program.fieldSite at h
  rintro rfl
  cases hD : P.definitionOf i with
  | none => rw [hD] at h; cases h
  | some D =>
    rw [hD] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, e⟩ := h
      cases e

theorem walk_plain {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs)
    (hs : ∀ s ∈ ss, ∃ Φ t, s = .term Φ t) : Plain rs := by
  intro r hr i x e
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨Φ, t, e'⟩ := hs _ (List.mem_of_getElem? (walk_site h n r hn))
  rw [e] at e'
  cases e'

theorem strictly_plain {ss : List Site} {f : List Value → Option Outcome} {a : Analysis}
    {rs : List Read} (h : Strictly ss f a rs) (hs : ∀ s ∈ ss, ∃ Φ t, s = .term Φ t) :
    Plain rs := by
  obtain ⟨hw, -⟩ := h
  exact walk_plain hw hs

theorem joined_plain {β : Bool} {ss : List Site} {a : Analysis}
    {rs : List Read} (h : Joined β ss a rs) (hs : ∀ s ∈ ss, ∃ Φ t, s = .term Φ t) :
    Plain rs := by
  obtain ⟨hw, -⟩ := h
  exact walk_plain hw hs

theorem terms {α : Type} {l : List α} {f : α → Frame} {g : α → Term} :
    ∀ s ∈ l.map (fun e => Site.term (f e) (g e)), ∃ Φ t, s = .term Φ t := by
  intro s hs
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hs
  exact ⟨_, _, rfl⟩

theorem headed_plain {Φ : Frame} {t : Term} {rest : Value → Analysis → List Read → Prop}
    {a : Analysis} {rs : List Read} (h : Headed (.term Φ t) rest a rs)
    (hr : ∀ {v b qs}, rest v b qs → Plain qs) : Plain rs := by
  cases h with
  | value _ hb => exact Plain.cons (fun _ _ => by simp) (hr hb)
  | veto _ => exact Plain.one

theorem chosen_plain {last : Prop → Analysis → List Read → Prop}
    (hl : ∀ {w b qs}, last w b qs → Plain qs) {w : Prop} {cs : List (Site × Site)} {a : Analysis}
    {rs : List Read} (h : Chosen last w cs a rs) :
    (∀ s ∈ cs, (∃ Φ t, s.1 = .term Φ t) ∧ ∃ Φ t, s.2 = .term Φ t) → Plain rs := by
  induction h with
  | last hb => exact fun _ => hl hb
  | yes _ _ =>
    intro hs
    obtain ⟨⟨Φ, t, e⟩, Φ', t', e'⟩ := hs _ List.mem_cons_self
    cases e
    cases e'
    exact Plain.cons (fun _ _ => by simp) .one
  | no _ _ _ ih =>
    intro hs
    obtain ⟨⟨Φ, t, e⟩, -⟩ := hs _ List.mem_cons_self
    cases e
    exact Plain.cons (fun _ _ => by simp) (ih fun s h => hs s (List.mem_cons_of_mem _ h))
  | fixed _ _ =>
    intro hs
    obtain ⟨⟨Φ, t, e⟩, -⟩ := hs _ List.mem_cons_self
    cases e
    exact .one
  | unsettled _ _ _ ih =>
    intro hs
    obtain ⟨⟨Φ, t, e⟩, Φ', t', e'⟩ := hs _ List.mem_cons_self
    cases e
    cases e'
    exact Plain.cons (fun _ _ => by simp) (Plain.cons (fun _ _ => by simp)
      (ih fun s h => hs s (List.mem_cons_of_mem _ h)))

theorem forced_plain {ℓ : Thunk} {a : Analysis} {rs : List Read} (h : Forced ℓ a rs) :
    Plain rs := by
  cases h with
  | ready => exact .nil
  | term => exact .one

theorem owned_plain {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Analysis → List Read → Prop} {a : Analysis} {rs : List Read}
    (h : Owned Φ ω rest a rs) (hr : ∀ {w b qs}, rest w b qs → Plain qs) : Plain rs := by
  cases h with
  | nobody _ hb => exact hr hb
  | somebody _ hb =>
    refine headed_plain hb ?_
    rintro v b qs ⟨w, _, k⟩
    exact hr k

theorem sized_plain {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    {w : Option Instance} {b : Analysis} {qs : List Read} (h : Sized P F us f w b qs) :
    Plain qs := by
  cases h with
  | literals _ => exact .nil
  | scales hb => exact strictly_plain hb terms

theorem each_plain {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {a : Analysis}
    {rs : List Read} (h : Each' P Φ b ls op a rs) : Plain rs := by
  cases h with
  | map => exact .nil
  | collect _ hb => exact strictly_plain hb terms
  | find hb =>
    refine chosen_plain ?_ hb ?_
    · rintro _ _ _ ⟨_, rfl⟩
      exact .nil
    · intro s hs
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hs
      exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
  | quantifier hb => exact joined_plain hb terms

theorem refined_plain {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {a : Analysis} {rs : List Read} (h : Refined i refusal cs v a rs) : Plain rs := by
  obtain ⟨checks, hl, hc, hs⟩ := h
  have w := hs
  obtain ⟨hw, -⟩ := w
  intro r hr j y e
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr
  have lt : n < checks.length := by
    rw [hl]
    exact (List.getElem?_eq_some_iff.1 hn).1
  have site := walk_site hw n _ (List.getElem?_eq_getElem lt)
  rw [List.getElem?_map] at site
  cases hk : cs[n]? with
  | none => rw [hk] at site; cases site
  | some c =>
    rw [hk] at site
    obtain ⟨s1, -, -⟩ := hc n c r _ hk hn (List.getElem?_eq_getElem lt)
    rw [s1, e] at site
    cases site

/-- A site that reads a request value is the place of its parameter. -/
theorem reader {s : Site} {a : Analysis} {rs : List Read} (h : Rule P σ s a rs) {r : Read}
    (hr : r ∈ rs) {i : Instance} {x : Nat} (e : r.site = .given i x) : s = .parameter i x := by
  have plain : Plain rs → s = .parameter i x := fun hp => absurd e (hp r hr i x)
  cases h with
  | boolean | number | ratio | text | date | time | instant | self | apply | list | user
  | computation => exact plain .nil
  | binder _ hf => exact plain (forced_plain hf)
  | read _ => exact plain (Plain.cons (fun _ _ => by simp) .nil)
  | result _ _ _ | implicit _ | rootBinding _ _ | probe => exact plain .one
  | parameter _ _ hg _ =>
    cases hg with
    | argument _ => exact plain .one
    | request _ _ =>
      cases List.mem_singleton.1 hr
      cases e
      rfl
    | default _ _ _ => exact plain .one
    | nothing _ _ _ =>
      cases List.mem_singleton.1 hr
      cases e
      rfl
  | refined _ _ hg _ _ hf =>
    rcases List.mem_append.1 hr with hr | hr
    · cases hg with
      | argument _ => exact absurd e (Plain.one r hr i x)
      | request _ _ =>
        cases List.mem_singleton.1 hr
        cases e
        rfl
      | default _ _ _ => exact absurd e (Plain.one r hr i x)
      | nothing _ _ _ =>
        cases List.mem_singleton.1 hr
        cases e
        rfl
    · exact absurd e (refined_plain hf r hr i x)
  | given _ _ hp =>
    cases hp with
    | plain _ _ _ _ | rows _ _ _ | noElements _ _ | nothing _ _ => exact plain .nil
    | measures _ _ _ hb => exact plain (owned_plain hb sized_plain)
  | project hb =>
    refine plain (headed_plain hb ?_)
    rintro v b qs ⟨_, _, _, hs, rfl⟩
    exact .cons (field_site hs) .nil
  | primitive hb => exact plain (strictly_plain hb terms)
  | junction hb => exact plain (joined_plain hb terms)
  | choose hb =>
    refine plain (chosen_plain ?_ hb ?_)
    · rintro _ _ _ ⟨⟩
      exact .one
    · intro s hs
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hs)
      exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
  | each hb =>
    refine plain (headed_plain hb ?_)
    rintro v b qs ⟨_, _, k⟩
    exact each_plain k
  | «end» hb =>
    refine plain (headed_plain hb ?_)
    rintro v b qs ⟨_, _, k⟩
    split at k
    · exact forced_plain k
    · rw [k.2]
      exact .nil
  | quantity hb => exact plain (owned_plain hb sized_plain)
  | magnitude hb =>
    refine plain (headed_plain hb ?_)
    rintro v b qs ⟨_, _, _, _, k⟩
    exact sized_plain k
  | keep hb => exact plain (strictly_plain hb terms)
  | fresh hb => exact plain (owned_plain hb (fun k => strictly_plain k terms))
  | total hb =>
    refine plain (headed_plain hb ?_)
    rintro v b qs ⟨_, _, k⟩
    exact owned_plain k (fun k => strictly_plain k terms)

/-! ## Reached sites -/

theorem analyzed_step {t s : Site} (h : Analyzed P σ t s) {a : Analysis} {rs : List Read}
    (hr : Reads P σ s a rs) {r : Read} (hm : r ∈ rs) : Analyzed P σ t r.site := by
  induction h with
  | self => exact .read hr hm .self
  | read hq hn _ ih => exact .read hq hn (ih hr)

theorem reached_step {s : Site} (h : Reached P σ s) {a : Analysis} {rs : List Read}
    (hr : Reads P σ s a rs) {r : Read} (hm : r ∈ rs) : Reached P σ r.site := by
  obtain ⟨t, ht, ha⟩ := h
  exact ⟨t, ht, analyzed_step ha hr hm⟩

theorem holds_plain {v : Value} {s : Site} (h : Holds P v s) : ∀ i x, s ≠ .given i x := by
  induction h with
  | element _ => intro i x e; cases e
  | item _ _ ih => exact ih
  | parameter _ _ => intro i x e; cases e
  | result _ _ => intro i x e; cases e

theorem swept_plain {s : Site} (h : Swept P σ s) : ∀ i x, s ≠ .given i x := by
  cases h with
  | root _ _ => intro i x e; cases e
  | holds _ _ _ h => exact holds_plain h

theorem analyzed_given {t s : Site} (h : Analyzed P σ t s) {i : Instance} {x : Nat}
    (e : s = .given i x) : t = s ∨ Analyzed P σ t (.parameter i x) := by
  induction h with
  | self => exact .inl rfl
  | @read s a rs r t hr hm _ ih =>
    right
    rcases ih e with k | k
    · rw [reader hr.1 hm (k.trans e)]
      exact .self
    · exact .read hr hm k

theorem reached_given {i : Instance} {x : Nat} (h : Reached P σ (.given i x)) :
    Reached P σ (.parameter i x) := by
  obtain ⟨t, ht, ha⟩ := h
  rcases analyzed_given ha rfl with e | k
  · exact absurd e (swept_plain ht i x)
  · exact ⟨t, ht, k⟩

/-! ## Rules -/

theorem project_keeps {v : Value} {label : Nat} {b b' : Analysis} {qs qs' : List Read}
    (h : ∃ i s, v = .instance i ∧ P.fieldSite i label = some s ∧ qs = [⟨s, b, True⟩])
    (h' : ∃ i s, v = .instance i ∧ P.fieldSite i label = some s ∧ qs' = [⟨s, b', True⟩])
    (ha : Agree qs qs') : Keeps b b' := by
  obtain ⟨i, s, rfl, hs, rfl⟩ := h
  obtain ⟨i', s', e, hs', rfl⟩ := h'
  cases e
  rw [hs] at hs'
  cases hs'
  exact ha.head

theorem end_keeps {v : Value} {last : Bool} {b b' : Analysis} {qs qs' : List Read}
    (h : ∃ ls, v = .list ls ∧ match (if last then ls.getLast? else ls.head?) with
      | some ℓ => Forced ℓ b qs
      | none => b = fixed (.computation .listEmpty) ∧ qs = [])
    (h' : ∃ ls, v = .list ls ∧ match (if last then ls.getLast? else ls.head?) with
      | some ℓ => Forced ℓ b' qs'
      | none => b' = fixed (.computation .listEmpty) ∧ qs' = []) (ha : Agree qs qs') :
    Keeps b b' := by
  obtain ⟨ls, rfl, k⟩ := h
  obtain ⟨ls', e, k'⟩ := h'
  cases e
  generalize (if last then ls.getLast? else ls.head?) = ℓ at k k'
  cases ℓ with
  | none =>
    rw [k.1, k'.1]
    exact keeps_refl _
  | some ℓ => exact forced_keeps k k' ha

/-- A value with its predicates. -/
theorem refine_keeps {i : Instance} {refusal refusal' : Nat → Reason} {cs : List Predicate}
    {v v' : Value} {a a' b b' : Analysis} {rs rs' : List Read} (k : Keeps a a')
    (er : a.IsValue → refusal' = refusal) (hv : a.outcome = .value v)
    (hv' : a'.outcome = .value v') (h : Refined i refusal cs v b rs)
    (h' : Refined i refusal' cs v' b' rs') (ha : Agree rs rs') :
    Keeps (dependent a b) (dependent a' b') := by
  by_cases ho : a.opened = ∅
  · obtain ⟨e, e'⟩ := k.1 ho
    rw [hv, hv'] at e
    cases e
    rw [er ⟨_, hv⟩] at h'
    exact dependent_keeps e' (refined_keeps h h' ha)
  · exact dependent_open ho

/-- The rules of a reached site under both requests are stable when what both read is. -/
theorem rule_keeps {s : Site} {a a' : Analysis} {rs rs' : List Read} (hx : Extends P σ σ')
    (hR : Reached P σ s) (h : Rule P σ s a rs) (hd : ∀ r ∈ rs, Derives P σ r.site r.analysis)
    (h' : Rule P σ' s a' rs') (ha : Agree rs rs') : Keeps a a' := by
  cases h with
  | boolean => cases h'; exact keeps_refl _
  | number => cases h'; exact keeps_refl _
  | ratio => cases h'; exact keeps_refl _
  | text => cases h'; exact keeps_refl _
  | date => cases h'; rw [hx.instant]; exact keeps_refl _
  | time => cases h'; rw [hx.instant]; exact keeps_refl _
  | instant => cases h'; rw [hx.instant]; exact keeps_refl _
  | self e =>
    cases h' with
    | self e' =>
      rw [e] at e'
      cases e'
      exact keeps_refl _
  | apply => cases h'; exact keeps_refl _
  | list => cases h'; exact keeps_refl _
  | user => cases h'; exact keeps_refl _
  | computation => cases h'; exact keeps_refl _
  | binder e hf =>
    cases h' with
    | binder e' hf' =>
      rw [e] at e'
      cases e'
      exact forced_keeps hf hf' ha
  | read e =>
    cases h' with
    | read e' =>
      rw [e] at e'
      cases e'
      exact ha.head
  | result e d q =>
    cases h' with
    | result e' d' q' =>
      rw [e] at e'
      cases e'
      rw [d] at d'
      cases d'
      rw [q] at q'
      cases q'
      exact ha.head
  | implicit e =>
    cases h' with
    | implicit e' =>
      rw [e] at e'
      cases e'
      exact ha.head
    | rootBinding e' _ => rw [e] at e'; cases e'
  | rootBinding e t =>
    cases h' with
    | implicit e' => rw [e] at e'; cases e'
    | rootBinding _ t' =>
      rw [t] at t'
      cases t'
      exact ha.head
  | parameter hD hp hg hn =>
    have req := hx.required _ _ _ _ hR hD hp
    cases h' with
    | parameter hD' hp' hg' hn' =>
      rw [hD] at hD'
      cases hD'
      rw [hp] at hp'
      cases hp'
      exact (gives_keeps hx.same req hD hp hg hd hg' ha).1
    | refined hD' hp' hg' hv' hne' _ =>
      rw [hD] at hD'
      cases hD'
      rw [hp] at hp'
      cases hp'
      have k := (gives_keeps hx.same req hD hp hg hd hg'
        (ha.mono (fun _ h => h) (fun _ => List.mem_append_left _))).1
      rcases hn with hn | hn
      · apply keeps_open
        · intro ho
          rw [value_congr (k.1 ho).1] at hn
          exact hn ⟨_, hv'⟩
        · intro hv ho
          obtain ⟨q, hq⟩ := k.2 hv ho
          rw [hv'] at hq
          cases hq
      · exact absurd hn hne'
  | refined hD hp hg hv hne hf =>
    have req := hx.required _ _ _ _ hR hD hp
    have hd1 := fun r hr => hd r (List.mem_append_left _ hr)
    cases h' with
    | parameter hD' hp' hg' hn' =>
      rw [hD] at hD'
      cases hD'
      rw [hp] at hp'
      cases hp'
      have k := (gives_keeps hx.same req hD hp hg hd1 hg'
        (ha.mono (fun _ => List.mem_append_left _) (fun _ h => h))).1
      apply dependent_open
      intro ho
      rcases hn' with hn' | hn'
      · exact hn' ⟨_, ((k.1 ho).1.trans hv)⟩
      · exact hne hn'
    | refined hD' hp' hg' hv' hne' hf' =>
      rw [hD] at hD'
      cases hD'
      rw [hp] at hp'
      cases hp'
      obtain ⟨k, er⟩ := gives_keeps hx.same req hD hp hg hd1 hg'
        (ha.mono (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _))
      exact refine_keeps k er hv hv' hf hf'
        (ha.mono (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _))
  | given hD hp hg =>
    cases h' with
    | given hD' hp' hg' =>
      rw [hD] at hD'
      cases hD'
      rw [hp] at hp'
      cases hp'
      exact provides_keeps hx.instant hx.same
        (hx.required _ _ _ _ (reached_given hR) hD hp) hg hg' ha
  | project hb =>
    cases h' with
    | project hb' => exact headed_keeps hb hb' ha (fun k k' hq => project_keeps k k' hq)
  | primitive hb =>
    cases h' with
    | primitive hb' => exact strictly_keeps hb hb' ha
  | junction hb =>
    cases h' with
    | junction hb' => exact joined_keeps hb hb' ha
  | choose hb =>
    cases h' with
    | choose hb' => exact chosen_keeps (fun k k' hq => follows_keeps k k' hq) hb hb' ha
  | probe =>
    cases h' with
    | probe => exact probe_keeps ha.head
  | each hb =>
    cases h' with
    | each hb' =>
      refine headed_keeps hb hb' ha ?_
      rintro v b b' qs qs' ⟨ls, rfl, k⟩ ⟨ls', e, k'⟩ hq
      cases e
      exact each_keeps k k' hq
  | «end» hb =>
    cases h' with
    | «end» hb' => exact headed_keeps hb hb' ha (fun k k' hq => end_keeps k k' hq)
  | quantity hb =>
    cases h' with
    | quantity hb' => exact owned_keeps hb hb' ha (fun k k' hq => sized_keeps k k' hq)
  | magnitude hb =>
    cases h' with
    | magnitude hb' =>
      refine headed_keeps hb hb' ha ?_
      rintro v b b' qs qs' ⟨q, F', w, rfl, k⟩ ⟨q', F'', w', e, k'⟩ hq
      cases e
      exact sized_keeps k k' hq
  | keep hb =>
    cases h' with
    | keep hb' => exact strictly_keeps hb hb' ha
  | fresh hb =>
    cases h' with
    | fresh hb' => exact owned_keeps hb hb' ha (fun k k' hq => strictly_keeps k k' hq)
  | total hb =>
    cases h' with
    | total hb' =>
      refine headed_keeps hb hb' ha ?_
      rintro v b b' qs qs' ⟨ls, rfl, k⟩ ⟨ls', e, k'⟩ hq
      cases e
      exact owned_keeps k k' hq (fun k k' hq => strictly_keeps k k' hq)

end MeaningStability

open MeaningStability in
/-- More data changes no outcome without open keys, and turns no veto without asked keys into a
value. -/
theorem stability (P : Program) (σ : Request) : Stability P σ := by
  intro σ' hx s a a' hR h
  induction h generalizing a' with
  | mk hr hd ih =>
    intro h'
    cases h' with
    | mk hr' hd' =>
      refine rule_keeps hx hR hr hd hr' ?_
      intro r hm r' hm' e
      refine ih r hm r'.analysis (reached_step hR ⟨hr, hd⟩ hm) ?_
      rw [← e]
      exact hd' r' hm'

end Lemma.Meaning
