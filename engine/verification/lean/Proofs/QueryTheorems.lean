module
public import Proofs.QuerySimPairs
public import Proofs.QueryDone
public import Proofs.QueryOwner
public import Proofs.QueryDepth
public import Proofs.ProvenanceTheorem

/-! The theorems of the query (RFC-violations §7): Covering, Done and Shrinking.

A `present` source of an entry of the answer of `c'` comes from a `given` pending from the entry in
the answer world of `c'` (`present_pending`, whose depth limit bounds the answer by D1,
`answer_depth`). The simulation of the answer world of `c'` by the world of the requests that widen
`c` (`sim_pending_answer`) relates that `given` to one pending from the entry in the world of `c`, an
instance of the same definition with the same arguments and a key that generalises that of `c'`
(`FRel.keyOf`), so every key that the first matches the second matches too (`Key.Gen.matches`).
Done takes the pair with `c' = c`. Shrinking follows the pending and reached places of the world of
the requests that widen `c'` into that of `c` (`sim_pending_widening`, `sim_reaches_widening`). -/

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
theorem present_needed {c c' : Ctx} {A : Annotations} {L : Limits} {es' : List Entry}
    (hS : Setup c A L) (hS' : Setup c' A L) (hT' : TotalLaw c' (c'.prog.bound A L.rows) es')
    (hE : Extends c c') {e' : Entry} (he' : e' ∈ es') {s : Source}
    (hs : s ∈ e'.outcome.sources) (hreq : s.requirement = .present) :
    ∃ e'' ∈ es', ∃ Φ l, e''.place = ⟨Φ, .given l none⟩ ∧ s.subject = c'.subject Φ ∧
      Needed c A L e'.place (Φ.keyOf l) := by
  have hel : ∀ e ∈ es', ¬ e.place.IsElement :=
    fun e he => entry_not_element hS' hT'.1 hT'.placedIn he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
  obtain ⟨e'', he'', Φ, l, hpl, hpend, harg, hk', hsub⟩ :=
    present_pending (w := c'.answerWorld A L) hT'.1 rfl (fun _ h => h) (answer_depth hS' hT') hel
      i e' hi s hs hreq
  have hpath := entry_path hS' hT'.1 hT'.placedIn he''
  rw [hpl] at hpend hpath
  obtain ⟨ρ₂, hρ, hpend₂⟩ := sim_pending_answer hS hS' hE hpend (PRel.refl _ e'.place)
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ
  refine ⟨e'', he'', Φ, l, hpl, hsub, Ψ, l, hpend₂,
    (IRel.argument_none (FRel.instance hΦ) l).mp harg,
    Key.Gen.matches (FRel.keyOf hΦ l) (Key.matches_self (Frame.keyOf_no_zero hpath)), ?_⟩
  cases hv : c.req (Φ.keyOf l) with
  | none => rfl
  | some v =>
    have := hE.2.2.2.1 _ v hv
    rw [hk'] at this
    cases this

/-- Under an extension, `needed` gains nothing. -/
theorem needed_shrinks {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c') (π : Place) (k : Key) (h : Needed c' A L π k) :
    Needed c A L π k := by
  obtain ⟨Φ, l, hpend, harg, hm, hk⟩ := h
  obtain ⟨ρ₂, hρ, hpend₂⟩ := sim_pending_widening hS hS' hE hpend (PRel.refl _ π)
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ
  refine ⟨Ψ, l, hpend₂, (IRel.argument_none (FRel.instance hΦ) l).mp harg,
    Key.Gen.matches (FRel.keyOf hΦ l) hm, ?_⟩
  cases hv : c.req k with
  | none => rfl
  | some v =>
    have := hE.2.2.2.1 _ v hv
    rw [hk] at this
    cases this

/-- Under an extension, the reach gains nothing. -/
theorem reach_shrinks {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c') (π : Place) (k : Key) (h : Reach c' A L π k) :
    Reach c A L π k := by
  obtain ⟨ρ, κ, hρ, hcons, hm⟩ := h
  obtain ⟨ρ₂, hρ₂, hreach₂⟩ := sim_reaches_widening hS hS' hE hρ (PRel.refl _ π)
  obtain ⟨Φ, l, fb, rfl, harg, hk⟩ := hcons
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ₂
  have harg₂ := (IRel.argument_none (FRel.instance hΦ) l).mp harg
  have hdef := IRel.definition (FRel.instance hΦ)
  rcases hk with rfl | ⟨c'', K, rv, D, m, hW'', hK, hrv, hD, hmem, hsh, hrk, hkr⟩
  · exact ⟨⟨Ψ, .given l fb⟩, Ψ.keyOf l, hreach₂, ⟨Ψ, l, fb, rfl, harg₂, Or.inl rfl⟩,
      Key.Gen.matches (FRel.keyOf hΦ l) hm⟩
  · refine ⟨⟨Ψ, .given l fb⟩, κ, hreach₂, ⟨Ψ, l, fb, rfl, harg₂, Or.inr ?_⟩, hm⟩
    rw [hE.1] at hD
    rw [hdef]
    exact ⟨c'', K, rv, D, m, (Widens.of_extends hS' hE).trans hW'',
      Key.Gen.matches (FRel.keyOf hΦ l) hK, hrv, hD, hmem, hsh, hrk, hkr⟩

end QueryTheorems

open QueryTheorems in
/-- **Covering**: under an extension, every `present` source of the answer for a place names a key of
the earlier `needed`. -/
theorem covering (c c' : Ctx) (A : Annotations) (L : Limits) (es' : List Entry) :
    Covering c c' A L es' := by
  intro hS hS' hT' hE e' he' s hs hreq
  obtain ⟨e'', he'', Φ, l, hpl, hsub, hneed⟩ := present_needed hS hS' hT' hE he' hs hreq
  have hown := given_owner_of_answer hS' hT'.1 hT'.placedIn he'' hpl
  obtain ⟨D, m, hD, hm, hmexpr⟩ := given_member hS' hT'.1 hT'.placedIn he'' hpl
  have hmem := BoundProof.member_mem hm
  have hmo := (hS'.definitionOk hD).2.1 m hmem.1
  have habout : m.about = l := by
    rw [hmo.2.2.2.2.2.2.2.2 (by rw [hmexpr]; trivial)]
    exact hmem.2
  have hab : c'.about Φ = some l := by
    unfold Ctx.about
    rw [hD, hown]
    simp [hm, habout]
  refine ⟨Φ.keyOf l, ?_, hneed⟩
  unfold Source.keyOf
  rw [hsub]
  simp [Ctx.subject, hab, Frame.keyOf]

open QueryTheorems in
/-- **Done**: `needed` is empty exactly when the answer has no `present` source. -/
theorem done (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Done c A L es := by
  intro hS hT e he
  constructor
  · rintro hno ⟨s, hs, hreq⟩
    obtain ⟨-, -, Φ, l, -, -, hneed⟩ := present_needed hS hS hT (extends_refl c) he hs hreq
    exact hno _ hneed
  · rintro hp k ⟨Φ, l, hpend, -, -, -⟩
    exact not_mayBePresent_total hS hT he hp hpend.head

open QueryTheorems in
/-- **Shrinking**: under an extension `needed` gains nothing, and `needed ∪ known` gains only keys of
the reach that had no value and that the extension supplies. -/
theorem shrinking (c c' : Ctx) (A : Annotations) (L : Limits) : Shrinking c c' A L := by
  intro hS hS' hE π
  refine ⟨needed_shrinks hS hS' hE π, ?_⟩
  rintro k (hn | ⟨hr, hval⟩)
  · exact Or.inl (needed_shrinks hS hS' hE π k hn)
  · have hreach := reach_shrinks hS hS' hE π k hr
    by_cases hv : c.HasValue k
    · exact Or.inr (Or.inl ⟨hreach, hv⟩)
    · refine Or.inr (Or.inr ⟨hreach, hv, ?_⟩)
      rcases hval with h | h
      · exact h
      · rw [Ctx.evidence_eq hE.1 hE.2.2.1, hE.1] at h
        exact absurd (Or.inr h) hv

end Lemma.Ir
