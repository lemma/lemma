import Specification.Guarantees
import Proofs.Derivations

/-! Change points (`CORE.md` 10.4): up to the next boundary, nothing changes.

`NothingChanges` is not true of every program: `not_nothing_changes` is a program with a swept site
that has no analysis at the first instant, and one at a later instant, with no boundary in between.
With an analysis for every swept site it is true: `nothing_changes_analyzed`. -/

namespace Lemma.Meaning

variable {P : Program} {σ : Request}

namespace Sweeping

/-! ## The instant and the rules -/

/-- The analysis of a site that is the instant. -/
theorem clock_analysis {s : Site} (hc : Clock P s) :
    ∀ a, Derives P σ s a → a = settledValue (.date σ.instant) := by
  induction hc with
  | instant =>
    intro a h
    obtain ⟨rule, reads⟩ := h
    cases rule
    rfl
  | implicit hb _ ih =>
    intro a h
    obtain ⟨rule, reads⟩ := h
    cases rule with
    | implicit hb' =>
      rw [hb] at hb'
      cases hb'
      exact ih _ (reads _ (List.mem_singleton.2 rfl))
    | rootBinding hb' => rw [hb] at hb'; cases hb'
  | rootBinding hb ht _ ih =>
    intro a h
    obtain ⟨rule, reads⟩ := h
    cases rule with
    | implicit hb' => rw [hb] at hb'; cases hb'
    | rootBinding _ ht' =>
      rw [ht] at ht'
      cases ht'
      exact ih _ (reads _ (List.mem_singleton.2 rfl))

/-- A site that is the instant has an analysis. -/
theorem clock_derives {s : Site} (hc : Clock P s) :
    Derives P σ s (settledValue (.date σ.instant)) := by
  induction hc with
  | instant => exact .mk .instant (by simp)
  | implicit hb _ ih => exact .mk (.implicit hb) (by simpa using ih)
  | rootBinding hb ht _ ih => exact .mk (.rootBinding hb ht) (by simpa using ih)

theorem gives {s₁ : Date} {i x p refusal a rs} (h : Gives' σ i x p refusal a rs) :
    Gives' (σ.atInstant s₁) i x p refusal a rs := by
  cases h with
  | argument h => exact .argument h
  | request h h' => exact .request h h'
  | default h h' h'' => exact .default h h' h''
  | nothing h h' h'' => exact .nothing h h' h''

theorem provides {s₁ : Date} (ho : s₁.offset = σ.instant.offset) {i p a rs}
    (h : Provides P σ i p a rs) : Provides P (σ.atInstant s₁) i p a rs := by
  cases h with
  | plain h h' h'' h₃ => exact .plain h h' h'' (by rw [← ho] at h₃; exact h₃)
  | measures h h' h'' h₃ => exact .measures h h' h'' (by rw [← ho] at h₃; exact h₃)
  | rows h h' h'' => exact .rows h h' h''
  | noElements h h' => exact .noElements h h'
  | nothing h h' => exact .nothing h h'

/-- The rule of a site whose term is not the instant is that at another instant. -/
theorem rule {s₁ : Date} (ho : s₁.offset = σ.instant.offset) {s a rs} (h : Rule P σ s a rs)
    (hn : ∀ Φ, s ≠ .term Φ .instant) : Rule P (σ.atInstant s₁) s a rs := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => rw [← ho]; exact .date
  | time => rw [← ho]; exact .time
  | instant => exact absurd rfl (hn _)
  | self h => exact .self h
  | apply => exact .apply
  | list => exact .list
  | user => exact .user
  | computation => exact .computation
  | binder h h' => exact .binder h h'
  | read h => exact .read h
  | result h h' h'' => exact .result h h' h''
  | implicit h => exact .implicit h
  | rootBinding h h' => exact .rootBinding h h'
  | parameter h h' h'' h₃ => exact .parameter h h' (gives h'') h₃
  | refined h h' h'' h₃ h₄ h₅ => exact .refined h h' (gives h'') h₃ h₄ h₅
  | given h h' h'' => exact .given h h' (provides ho h'')
  | project h => exact .project h
  | primitive h => exact .primitive h
  | junction h => exact .junction h
  | choose h => exact .choose h
  | probe => exact .probe
  | each h => exact .each h
  | «end» h => exact .end h
  | quantity h => exact .quantity h
  | magnitude h => exact .magnitude h
  | keep h => exact .keep h
  | fresh h => exact .fresh h
  | total h => exact .total h

/-! ## Boundary occurrences -/

theorem not_hard (v : Value) : ¬ (settledValue v).Hard := by
  rintro ⟨r, h, _⟩
  cases h

theorem not_definitive (v : Value) : ¬ (settledValue v).Definitive := fun h => not_hard v h.2

/-- A strict operator on a settled value and an operand, with another value for the first. -/
theorem strict_left {f : List Value → Option Outcome} {x x' : Value} {b : Analysis} {o : Outcome}
    (h : StrictOut f [settledValue x, b] o)
    (hf : ∀ v, b.outcome = .value v → f [x, v] = some o → f [x', v] = some o) :
    StrictOut f [settledValue x', b] o := by
  generalize has : [settledValue x, b] = l at h
  cases h with
  | @stop before a after r h₁ h₂ h₃ =>
    rcases before with _ | ⟨c, _ | ⟨d, before⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at has
      rw [← has.1] at h₂
      cases h₂
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at has
      obtain ⟨_, rfl, rfl⟩ := has
      exact .stop (before := [settledValue x']) (by simpa using not_hard x') h₂ h₃
    · simp at has
  | missing h₁ h₂ =>
    subst has
    have hb : ¬ b.IsValue := by
      obtain ⟨a, ha, hv⟩ := h₂
      rcases List.mem_pair.1 ha with rfl | rfl
      · exact absurd ⟨x, rfl⟩ hv
      · exact hv
    have key : ∀ y, {k | ∃ a ∈ [settledValue y, b], ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K} =
        {k | ∃ K, b.outcome = .veto (.missing K) ∧ k ∈ K} := by
      intro y
      ext k
      simp [settledValue]
    rw [key x, ← key x']
    refine .missing ?_ ⟨b, by simp, hb⟩
    intro a ha
    rcases List.mem_pair.1 ha with rfl | rfl
    · exact not_hard x'
    · exact h₁ _ (by simp)
  | @value _ vs _ h₁ h₂ =>
    subst has
    rcases vs with _ | ⟨u, _ | ⟨v, _ | ⟨w, vs⟩⟩⟩ <;>
      simp [settledValue] at h₁
    obtain ⟨rfl, hb⟩ := h₁
    exact .value (vs := [x', v]) (by simp [settledValue, hb]) (hf v hb h₂)

/-- The same with the operand first. -/
theorem strict_right {f : List Value → Option Outcome} {x x' : Value} {b : Analysis} {o : Outcome}
    (h : StrictOut f [b, settledValue x] o)
    (hf : ∀ v, b.outcome = .value v → f [v, x] = some o → f [v, x'] = some o) :
    StrictOut f [b, settledValue x'] o := by
  generalize has : [b, settledValue x] = l at h
  cases h with
  | @stop before a after r h₁ h₂ h₃ =>
    rcases before with _ | ⟨c, _ | ⟨d, before⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      exact .stop (before := []) (by simp) h₂ h₃
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at has
      rw [← has.2.1] at h₂
      cases h₂
    · simp at has
  | missing h₁ h₂ =>
    subst has
    have hb : ¬ b.IsValue := by
      obtain ⟨a, ha, hv⟩ := h₂
      rcases List.mem_pair.1 ha with rfl | rfl
      · exact hv
      · exact absurd ⟨x, rfl⟩ hv
    have key : ∀ y, {k | ∃ a ∈ [b, settledValue y], ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K} =
        {k | ∃ K, b.outcome = .veto (.missing K) ∧ k ∈ K} := by
      intro y
      ext k
      simp [settledValue]
    rw [key x, ← key x']
    refine .missing ?_ ⟨b, by simp, hb⟩
    intro a ha
    rcases List.mem_pair.1 ha with rfl | rfl
    · exact h₁ _ (by simp)
    · exact not_hard x'
  | @value _ vs _ h₁ h₂ =>
    subst has
    rcases vs with _ | ⟨u, _ | ⟨v, _ | ⟨w, vs⟩⟩⟩ <;>
      simp [settledValue] at h₁
    obtain ⟨hb, rfl⟩ := h₁
    exact .value (vs := [u, x']) (by simp [settledValue, hb]) (hf u hb h₂)

theorem strictOf_left (x x' : Value) (b : Analysis) (o : Outcome) :
    strictOf [settledValue x, b] o = strictOf [settledValue x', b] o := by
  have key : ∀ y, (∃ a ∈ [settledValue y, b], a.Definitive) = b.Definitive := by
    intro y
    simp [not_definitive]
  have same := (key x).trans (key x').symm
  unfold strictOf
  split
  · rename_i h
    split
    · rfl
    · rename_i h'
      exact absurd (same.mp h) h'
  · rename_i h
    split
    · rename_i h'
      exact absurd (same.mpr h') h
    · rfl

theorem strictOf_right (x x' : Value) (b : Analysis) (o : Outcome) :
    strictOf [b, settledValue x] o = strictOf [b, settledValue x'] o := by
  have key : ∀ y, (∃ a ∈ [b, settledValue y], a.Definitive) = b.Definitive := by
    intro y
    simp [not_definitive]
  have same := (key x).trans (key x').symm
  unfold strictOf
  split
  · rename_i h
    split
    · rfl
    · rename_i h'
      exact absurd (same.mp h) h'
  · rename_i h
    split
    · rename_i h'
      exact absurd (same.mpr h') h
    · rfl

/-- A comparison of the instant with a value does not change where there is no boundary. -/
theorem compared_left {δ : Precision} {op : Operator} {s s₁ : Date} {v : Value} {o : Outcome}
    (hop : Comparison op) (hs : s.point ≤ s₁.point)
    (hb : ∀ d n, v = .date d → Changes op true d.point n → s.point < n → s₁.point < n)
    (h : applied δ op [.date s, v] = some o) : applied δ op [.date s₁, v] = some o := by
  rw [← h]
  simp only [Comparison, List.mem_cons, List.not_mem_nil, or_false] at hop
  cases v with
  | date d =>
    have h₁ := hb d d.point rfl
    have h₂ := hb d (d.point + 1) rfl
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      simp [Changes] at h₁ h₂ <;>
      simp [applied, apply, applyApproximate, applyDates, base, ordered, order, holds,
        compare_lt_iff_lt, compare_gt_iff_gt] <;> omega
  | _ =>
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      simp [applied, apply, applyApproximate, applyDates, applyPlain, applyIndex, base]

theorem compared_right {δ : Precision} {op : Operator} {s s₁ : Date} {v : Value} {o : Outcome}
    (hop : Comparison op) (hs : s.point ≤ s₁.point)
    (hb : ∀ d n, v = .date d → Changes op false d.point n → s.point < n → s₁.point < n)
    (h : applied δ op [v, .date s] = some o) : applied δ op [v, .date s₁] = some o := by
  rw [← h]
  simp only [Comparison, List.mem_cons, List.not_mem_nil, or_false] at hop
  cases v with
  | date d =>
    have h₁ := hb d d.point rfl
    have h₂ := hb d (d.point + 1) rfl
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      simp [Changes] at h₁ h₂ <;>
      simp [applied, apply, applyApproximate, applyDates, base, ordered, order, holds,
        compare_lt_iff_lt, compare_gt_iff_gt] <;> omega
  | _ =>
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      simp [applied, apply, applyApproximate, applyDates, applyPlain, applyIndex, base]

/-- So does the membership of the instant in a range. -/
theorem membership {δ : Precision} {s s₁ : Date} {v : Value} {o : Outcome}
    (hs : s.point ≤ s₁.point)
    (hb : ∀ lo hi n, v = .range (.date lo) (.date hi) → n = lo.point ∨ n = hi.point →
      s.point < n → s₁.point < n)
    (h : applied δ .member [.date s, v] = some o) : applied δ .member [.date s₁, v] = some o := by
  rw [← h]
  cases v with
  | range lo hi =>
    cases lo with
    | date l =>
      cases hi with
      | date r =>
        have h₁ := hb l r l.point rfl (.inl rfl)
        have h₂ := hb l r r.point rfl (.inr rfl)
        simp [applied, apply, applyApproximate, applyDates, order, holds,
          compare_gt_iff_gt]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      | _ => simp [applied, apply, applyApproximate, applyDates, order]
    | _ => simp [applied, apply, applyApproximate, applyDates, order]
  | _ => simp [applied, apply, applyApproximate, applyDates, applyPlain, applyIndex, ordered]

/-- A strict operator on the instant and an operand, at another instant. -/
theorem operator_left {s₁ : Date} {Φ : Frame} {op : Operator} {e e' : Term} {a : Analysis}
    {rs : List Read} (hc : Clock P (.term Φ e)) (hr : Rule P σ (.term Φ (.primitive op [e, e'])) a rs)
    (hd : ∀ r ∈ rs, Derives P σ r.site r.analysis)
    (ht : ∀ r ∈ rs, r.site = .term Φ e' → Derives P (σ.atInstant s₁) r.site r.analysis)
    (hf : ∀ b v o, Derives P σ (.term Φ e') b → b.outcome = .value v →
      applied P.precision op [.date σ.instant, v] = some o →
      applied P.precision op [.date s₁, v] = some o) :
    Derives P (σ.atInstant s₁) (.term Φ (.primitive op [e, e'])) a := by
  cases hr with
  | primitive hr =>
    obtain ⟨hw, hso⟩ := hr
    have walked : ∃ b w, rs = [⟨.term Φ e, settledValue (.date σ.instant), w⟩,
        ⟨.term Φ e', b, w ∧ ¬ (settledValue (.date σ.instant)).Hard⟩] := by
      cases hw with
      | stop hs =>
        cases clock_analysis hc _ (hd _ List.mem_cons_self)
        exact absurd hs (not_definitive _)
      | go hs hw =>
        cases clock_analysis hc _ (hd _ List.mem_cons_self)
        cases hw with
        | stop hs' => exact ⟨_, _, rfl⟩
        | go hs' hw => cases hw; exact ⟨_, _, rfl⟩
    obtain ⟨b, w, rfl⟩ := walked
    have hb := hd _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hb₁ := ht _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    simp only [analyses, List.map_cons, List.map_nil] at hso ⊢
    rw [strictOf_left _ (.date s₁)]
    refine .mk (.primitive (Strictly.mk (rs := [⟨.term Φ e, settledValue (.date s₁), True⟩,
      ⟨.term Φ e', b, True ∧ ¬ (settledValue (.date s₁)).Hard⟩]) ?_ ?_)) ?_
    · refine .go (not_definitive _) ?_
      by_cases hs : b.Definitive
      · exact .stop hs
      · exact .go hs .done
    · exact strict_left hso (fun v hv => hf b v _ hb hv)
    · intro r hr
      rcases List.mem_pair.1 hr with rfl | rfl
      · exact clock_derives (σ := σ.atInstant s₁) hc
      · exact hb₁

theorem operator_right {s₁ : Date} {Φ : Frame} {op : Operator} {e e' : Term} {a : Analysis}
    {rs : List Read} (hc : Clock P (.term Φ e'))
    (hr : Rule P σ (.term Φ (.primitive op [e, e'])) a rs)
    (hd : ∀ r ∈ rs, Derives P σ r.site r.analysis)
    (ht : ∀ r ∈ rs, r.site = .term Φ e → Derives P (σ.atInstant s₁) r.site r.analysis)
    (hf : ∀ b v o, Derives P σ (.term Φ e) b → b.outcome = .value v →
      applied P.precision op [v, .date σ.instant] = some o →
      applied P.precision op [v, .date s₁] = some o) :
    Derives P (σ.atInstant s₁) (.term Φ (.primitive op [e, e'])) a := by
  cases hr with
  | primitive hr =>
    obtain ⟨hw, hso⟩ := hr
    cases hw with
    | stop hs =>
      refine .mk (.primitive (.mk (.stop hs) hso)) ?_
      intro r hr
      rcases List.mem_singleton.1 hr with rfl
      exact ht _ (by simp) rfl
    | @go _ _ _ b rs hs hw =>
      have walked : ∃ w, rs = [⟨.term Φ e', settledValue (.date σ.instant), w⟩] := by
        cases hw with
        | stop hs' =>
          cases clock_analysis hc _ (hd _ (List.mem_cons_of_mem _ List.mem_cons_self))
          exact ⟨_, rfl⟩
        | go hs' hw =>
          cases hw
          cases clock_analysis hc _ (hd _ (List.mem_cons_of_mem _ List.mem_cons_self))
          exact ⟨_, rfl⟩
      obtain ⟨w, rfl⟩ := walked
      have hb := hd _ List.mem_cons_self
      have hb₁ := ht _ List.mem_cons_self rfl
      simp only [analyses, List.map_cons, List.map_nil] at hso ⊢
      rw [strictOf_right _ (.date s₁)]
      refine .mk (.primitive (Strictly.mk (rs := [⟨.term Φ e, b, True⟩, ⟨.term Φ e', settledValue (.date s₁),
        True ∧ ¬ b.Hard⟩]) ?_ ?_)) ?_
      · exact .go hs (.go (not_definitive _) .done)
      · exact strict_right hso (fun v hv => hf b v _ hb hv)
      · intro r hr
        rcases List.mem_pair.1 hr with rfl | rfl
        · exact hb₁
        · exact clock_derives (σ := σ.atInstant s₁) hc

/-! ## Sites that are not the instant -/

/-- What a site that is analyzed reads is analyzed. -/
theorem analyzed_read {s t : Site} {a rs r} (h : Analyzed P σ s t) (hr : Reads P σ t a rs)
    (hm : r ∈ rs) : Analyzed P σ s r.site := by
  induction h with
  | self => exact .read hr hm .self
  | read h h' _ ih => exact .read h h' (ih hr)

theorem independent_not_clock {s : Site} (h : Independent P σ s) : ¬ Clock P s := h s .self

/-- The analysis of a site that is analyzed for a segmented one, and that is not the instant, is that
at another instant with no boundary before it. -/
theorem derives {s t : Site} {a : Analysis} {s₁ : Date} (ho : s₁.offset = σ.instant.offset)
    (hs : σ.instant.point ≤ s₁.point) (hseg : Segmented P σ s)
    (hb : ∀ t n, Analyzed P σ s t → Boundary P σ t n → σ.instant.point < n → s₁.point < n)
    (h : Derives P σ t a) : Analyzed P σ s t → ¬ Clock P t → Derives P (σ.atInstant s₁) t a := by
  induction h with
  | @mk t a rs hr hd ih =>
    intro ha hn
    have hreads : Reads P σ t a rs := ⟨hr, hd⟩
    have hnew : ∀ r ∈ rs, ¬ Clock P r.site → Derives P (σ.atInstant s₁) r.site r.analysis :=
      fun r hm hc => ih r hm (analyzed_read ha hreads hm) hc
    by_cases hclock : ∃ r ∈ rs, Clock P r.site
    · obtain ⟨r, hm, hc⟩ := hclock
      rcases hseg.2 t a rs r ha hreads hm hc with hc' | hsite
      · exact absurd hc' hn
      · cases hsite with
        | left hop hc hi =>
          refine operator_left hc hr hd
            (fun r hm he => hnew r hm (by rw [he]; exact independent_not_clock hi)) ?_
          intro b v o hd' hv
          exact compared_left hop hs (fun d n hvd hch =>
            hb _ n ha (.left hop hc hi hd' (by rw [hv, hvd]) hch))
        | right hop hc hi =>
          refine operator_right hc hr hd
            (fun r hm he => hnew r hm (by rw [he]; exact independent_not_clock hi)) ?_
          intro b v o hd' hv
          exact compared_right hop hs (fun d n hvd hch =>
            hb _ n ha (.right hop hc hi hd' (by rw [hv, hvd]) hch))
        | member hc hi =>
          refine operator_left hc hr hd
            (fun r hm he => hnew r hm (by rw [he]; exact independent_not_clock hi)) ?_
          intro b v o hd' hv
          exact membership hs (fun lo hi' n hvd hch =>
            hb _ n ha (.member hc hi hd' (by rw [hv, hvd]) hch))
    · refine .mk (rule ho hr ?_) (fun r hm => hnew r hm (fun hc => hclock ⟨r, hm, hc⟩))
      rintro Φ rfl
      exact hn .instant

end Sweeping

/-! ## Up to the next boundary -/

/-- What is analyzed for a swept site stays. -/
theorem nothing_changes_derives (hseg : ∀ s, Swept P σ s → Segmented P σ s) {s₁ : Date}
    (ho : s₁.offset = σ.instant.offset) (hs : σ.instant.point ≤ s₁.point)
    (hb : ∀ s t n, Swept P σ s → Analyzed P σ s t → Boundary P σ t n → σ.instant.point < n →
      s₁.point < n) {s : Site} {a : Analysis} (hw : Swept P σ s) (h : Derives P σ s a) :
    Derives P (σ.atInstant s₁) s a :=
  Sweeping.derives ho hs (hseg s hw) (fun t n => hb s t n hw) h .self (hseg s hw).1

/-- A swept site stays swept. -/
theorem nothing_changes_swept (hseg : ∀ s, Swept P σ s → Segmented P σ s) {s₁ : Date}
    (ho : s₁.offset = σ.instant.offset) (hs : σ.instant.point ≤ s₁.point)
    (hb : ∀ s t n, Swept P σ s → Analyzed P σ s t → Boundary P σ t n → σ.instant.point < n →
      s₁.point < n) {s : Site} (hw : Swept P σ s) : Swept P (σ.atInstant s₁) s := by
  induction hw with
  | root h h' => exact .root h h'
  | holds hw hd hv hh ih => exact .holds ih (nothing_changes_derives hseg ho hs hb hw hd) hv hh

/-- From the instant of a request up to the next boundary, nothing changes. -/
theorem nothing_changes : NothingChanges P σ := by
  intro hseg hex s₁ ho hs hb
  have back : ∀ s a, Swept P σ s → Derives P (σ.atInstant s₁) s a → Derives P σ s a := by
    intro s a hw h
    obtain ⟨b, hd⟩ := hex s hw
    rw [h.unique (nothing_changes_derives hseg ho hs hb hw hd)]
    exact hd
  refine ⟨fun s => ⟨fun hw => ?_, nothing_changes_swept hseg ho hs hb⟩, fun s a hw =>
    ⟨back s a hw, nothing_changes_derives hseg ho hs hb hw⟩⟩
  induction hw with
  | root h h' => exact .root h h'
  | holds _ hd hv hh ih => exact .holds ih (back _ _ ih hd) hv hh

end Lemma.Meaning
