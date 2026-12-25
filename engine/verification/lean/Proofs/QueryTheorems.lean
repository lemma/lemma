module
public import Proofs.QuerySimPairs
public import Proofs.QueryDone
public import Proofs.QueryOwner
public import Proofs.ProvenanceTheorem

/-! The theorems of the query: Covering, Done and Shrinking.

A `present` source of an entry of the answer of `c'` comes from a `given` pending from the entry in
the answer world of `c'` (`present_pending`). The simulation of the answer world of `c'` by the world
of the requests that widen `c` (`sim_pending_answer`) relates that `given` to one pending from the
entry in the world of `c`, an instance of the same definition with the same arguments and a key that
generalises that of `c'` (`FRel.keyOf`), so every key that the first matches and whose rows are on
paths of sites the second matches too (`Key.Gen.matches`); the rows on the key of a `given` of an
answer are (`entry_rowsSited`). Done takes the pair with `c' = c`. Shrinking follows the pending and
reached places of the world of the requests that widen `c'` into that of `c`
(`sim_pending_widening`, `sim_reaches_widening`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryTheorems

/-- A request extends itself. -/
theorem extends_refl (c : Ctx) : Extends c c :=
  ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ h h' => absurd h h'⟩

/-- A `present` source of an entry of the answer of `c'` names the key of a `given` with no fallback
that no argument binds, pending from the entry in the world of the requests that widen any `c` that
`c'` extends, and not supplied by `c`. -/
theorem present_demand {c c' : Ctx} {A : Annotations} {es' : List Entry}
    (hS : Setup c A) (hS' : Setup c' A) (hT' : TotalLaw c' es')
    (hE : Extends c c') {e' : Entry} (he' : e' ∈ es') {s : Source}
    (hs : s ∈ e'.outcome.sources) (hreq : s.requirement = .present) :
    ∃ e'' ∈ es', ∃ Φ l, e''.place = ⟨Φ, .given l none⟩ ∧ s.subject = c'.subject Φ ∧
      SourceDemand c A e'.place (Φ.keyOf l) := by
  have hel : ∀ e ∈ es', ¬ e.place.IsElement :=
    fun e he => entry_not_element hS' hT'.1 hT'.placedIn he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
  obtain ⟨e'', he'', Φ, l, hpl, hpend, harg, hk', hsub⟩ :=
    present_pending (w := c'.answerWorld) hT'.1 rfl (fun _ h => h) hel i e' hi s hs hreq
  have hpath := entry_path hS' hT'.1 hT'.placedIn he''
  rw [hpl] at hpend hpath
  obtain ⟨ρ₂, hρ, hpend₂⟩ := sim_pending_answer hS hS' hE hpend (PRel.refl _ e'.place)
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ
  have hrows : c.RowsSited (Φ.keyOf l) := by
    have h := entry_rowsSited hS' hT' he'' l
    rw [hpl] at h
    exact h.congr (Ctx.evidence_eq hE.1 hE.2.2.1)
  refine ⟨e'', he'', Φ, l, hpl, hsub, Ψ, l, hpend₂,
    (IRel.argument_none (FRel.instance hΦ) l) harg,
    Key.Gen.matches (fun h => h) (FRel.keyOf hΦ l) (Lemma.Ir.QueryFinitePattern.finP_matches_self (Frame.keyOf_no_zero hpath))
      hrows, ?_, hrows⟩
  cases hv : c.req (Φ.keyOf l) with
  | none => rfl
  | some v =>
    have := hE.2.2.2.1 _ v hv
    rw [hk'] at this
    cases this

/-- Under an extension, `open` gains no key. -/
theorem demand_shrinks {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c') (π : Place) (k : Key)
    (h : SourceDemand c' A π k) : SourceDemand c A π k := by
  obtain ⟨Φ, l, hpend, harg, hm, hk, hks'⟩ := h
  have hks : c.RowsSited k := hks'.congr (Ctx.evidence_eq hE.1 hE.2.2.1)
  obtain ⟨ρ₂, hρ, hpend₂⟩ := sim_pending_widening hS hS' hE hpend (PRel.refl _ π)
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ
  refine ⟨Ψ, l, hpend₂, (IRel.argument_none (FRel.instance hΦ) l) harg,
    Key.Gen.matches (fun h => h) (FRel.keyOf hΦ l) hm hks, ?_, hks⟩
  cases hv : c.req k with
  | none => rfl
  | some v =>
    have := hE.2.2.2.1 _ v hv
    rw [hk] at this
    cases this

/-- Under an extension, the reach gains no key whose rows are on paths of sites. -/
theorem reach_shrinks {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c') (π : Place) (k : Key) (hks : c.RowsSited k)
    (h : Reach c' A π k) : Reach c A π k := by
  obtain ⟨ρ, κ, hρ, hcons, hm⟩ := h
  obtain ⟨ρ₂, hρ₂, hreach₂⟩ := sim_reaches_widening hS hS' hE hρ (PRel.refl _ π)
  obtain ⟨Φ, l, fb, rfl, harg, hk⟩ := hcons
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ₂
  have harg₂ := (IRel.argument_none (FRel.instance hΦ) l) harg
  have hdef := IRel.definition (FRel.instance hΦ)
  rcases hk with rfl | ⟨c'', K, rv, D, m, hW'', hK, hrv, hD, hmem, hsh, hrk⟩
  · exact ⟨⟨Ψ, .given l fb⟩, Ψ.keyOf l, hreach₂, ⟨Ψ, l, fb, rfl, harg₂, Or.inl rfl⟩,
      Key.Gen.matches (fun h => h) (FRel.keyOf hΦ l) hm hks⟩
  · refine ⟨⟨Ψ, .given l fb⟩, κ, hreach₂, ⟨Ψ, l, fb, rfl, harg₂, Or.inr ?_⟩, hm⟩
    have hKs : c.RowsSited K :=
      (hW''.2 K (by rw [hrv]; simp)).rowsSited.congr
        (Ctx.evidence_eq (hW''.1.1.trans hE.1) (hW''.1.2.2.1.trans hE.2.2.1))
    rw [hE.1] at hD
    rw [hdef]
    exact ⟨c'', K, rv, D, m, (Widens.of_extends hS' hE).trans hW'',
      Key.Gen.matches (fun h => h) (FRel.keyOf hΦ l) hK hKs, hrv, hD, hmem, hsh, hrk⟩

end QueryTheorems

open QueryTheorems in
/-- The broader explanation inputs cover every missing source. -/
theorem source_coverage (c c' : Ctx) (A : Annotations) (es' : List Entry) :
    SourceCoverage c c' A es' := by
  intro hS hS' hT' hE e' he' s hs hreq
  obtain ⟨e'', he'', Φ, l, hpl, hsub, hneed⟩ := present_demand hS hS' hT' hE he' hs hreq
  have hown := given_owner_of_answer hS' hT'.1 hT'.placedIn he'' hpl
  obtain ⟨D, m, hD, hm, hmexpr⟩ := given_member hS' hT'.1 hT'.placedIn he'' hpl
  have hmem := member_mem_label hm
  have hmo := (hS'.definitionOk hD).2.1 m hmem.1
  have habout : m.about = l := by
    rw [hmo.2.2.2.2.2.2.2.2.1 (by rw [hmexpr]; trivial)]
    exact hmem.2
  have hab : c'.about Φ = some l := by
    unfold Ctx.about
    rw [hD, hown]
    simp [hm, habout]
  refine ⟨Φ.keyOf l, ?_, hneed⟩
  unfold Source.keyOf
  rw [hsub]
  simp [Ctx.subject, hab, Frame.keyOf]

/-- A missing key on a successful path belongs to the unrestricted query. -/
theorem covering (c : Ctx) (A : Annotations) : Covering c A := by
  rintro setup π k ⟨r, es, ext, valid, total, _, ⟨e, he, rfl, s, hs, present, key⟩, _⟩
  obtain ⟨j, hj, h⟩ := source_coverage c r A es setup valid total ext e he s hs present
  exact Option.some.inj (hj.symm.trans key) ▸ h

/-- An extension can only remove witnesses of relevance. -/
theorem SemanticOpen.shrinks {c r : Ctx} {A : Annotations} {π : Place} {k : Key}
    (ext : Extends c r) (need : SemanticOpen r A π k) : SemanticOpen c A π k := by
  obtain ⟨t, es, et, rest⟩ := need
  exact ⟨t, es, ext.trans et, rest⟩

/-- A relevance witness starts without the key and finishes with it. -/
theorem SemanticOpen.completion {c : Ctx} {A : Annotations} {π : Place} {k : Key}
    (need : SemanticOpen c A π k) :
    c.req k = none ∧ ∃ t, Extends c t ∧ SuccessfulInput c A π t ∧ t.req k ≠ none := by
  obtain ⟨r, _, cr, _, _, absent, _, t, rt, success, indispensable⟩ := need
  have ct := cr.trans rt
  refine ⟨?_, t, ct, ⟨success.1, ct.1, ct.2.1, ct.2.2.1, success.2.2.2.2⟩,
    indispensable t rt (QueryTheorems.extends_refl t) success⟩
  cases h : c.req k with
  | none => rfl
  | some v => cases absent.symm.trans (cr.2.2.2.1 k v h)

/-- If every possible appearance of this key is on a path that cannot
succeed, the key can only affect the explanation. Other paths may succeed. -/
theorem irrelevant_of_failed_paths {c : Ctx} {A : Annotations} {π : Place} {k : Key}
    (failure : ∀ r es, Extends c r → Setup r A → TotalLaw r es →
      ∀ e ∈ es, e.place = π → ∀ s ∈ e.outcome.sources, s.requirement = .present →
      s.keyOf = some k → ∀ t, Extends r t → ¬ SuccessfulInput r A π t) :
    ¬ SemanticOpen c A π k := by
  rintro ⟨r, es, cr, valid, law, _, ⟨e, he, place, s, hs, present, key⟩,
    t, rt, success, _⟩
  exact failure r es cr valid law e he place s hs present key t rt success

/-- On a viable path, an exposed mandatory operand is relevant regardless
of whether different values for that operand change the numeric result. -/
theorem SemanticRequired.needed {c t : Ctx} {A : Annotations} {es : List Entry}
    {e : Entry} {s : Source} {k : Key} (required : SemanticRequired c A e.place k)
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) (absent : c.req k = none)
    (source : s ∈ e.outcome.sources) (present : s.requirement = .present)
    (key : s.keyOf = some k) (ext : Extends c t) (success : SuccessfulInput c A e.place t) :
    SemanticOpen c A e.place k :=
  ⟨c, es, QueryTheorems.extends_refl c, setup, law, absent,
    ⟨e, entry, rfl, s, source, present, key⟩, t, ext, success, fun u _ _ h => required u h⟩

open QueryTheorems in
theorem sources_complete (c : Ctx) (A : Annotations) (es : List Entry) :
    SourcesComplete c A es := by
  intro hS hT e he
  constructor
  · rintro hno ⟨s, hs, hreq⟩
    obtain ⟨-, -, Φ, l, -, -, hneed⟩ := present_demand hS hS hT (extends_refl c) he hs hreq
    exact hno _ hneed
  · rintro hp k ⟨Φ, l, hpend, -, -, -⟩
    exact not_mayBePresent_total hS hT he hp hpend.head

theorem done (c : Ctx) (A : Annotations) (es : List Entry) : Done c A es := by
  intro setup total e he
  exact ⟨(sources_complete c A es setup total e he).mpr,
    fun empty k need => empty k (covering c A setup e.place k need)⟩

open QueryTheorems in
/-- **Shrinking**: under an extension `open` gains nothing, and `needed ∪ known` gains only keys of
the reach that had no value and that the extension supplies. -/
theorem shrinking (c c' : Ctx) (A : Annotations) : Shrinking c c' A := by
  intro hS hS' hE π
  have hev : c'.evidence = c.evidence := Ctx.evidence_eq hE.1 hE.2.2.1
  have hN : ∀ k, SourceDemand c' A π k → SourceDemand c A π k :=
    fun k hn => demand_shrinks hS hS' hE π k hn
  refine ⟨hN, ?_⟩
  rintro k (hn | ⟨hr, hval⟩)
  · exact Or.inl (hN k hn)
  · have hks : c.RowsSited k := by
      rcases hval with h | h
      · exact (hS'.intake.legal k h).rowsSited.congr hev
      · exact h.rowsSited.congr hev
    have hreach := reach_shrinks hS hS' hE π k hks hr
    by_cases hv : c.HasValue k
    · exact Or.inr (Or.inl ⟨hreach, hv⟩)
    · refine Or.inr (Or.inr ⟨hreach, hv, ?_⟩)
      rcases hval with h | h
      · exact h
      · rw [Ctx.evidence_eq hE.1 hE.2.2.1, hE.1] at h
        exact absurd (Or.inr h) hv

end Lemma.Ir
