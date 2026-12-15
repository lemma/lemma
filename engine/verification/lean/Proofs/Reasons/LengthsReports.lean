module
public import Specification.Link.Plan

/-! The reports of the kind `lengths` at a spot (`Reports`, `Spot.Fails`, `Spot.Secondary`), unfolded:
at a member, the paths where `Long.FailsAt` holds and `total`; at the size of a unit, the paths where it
holds in the size of some row of the measure and the name. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

theorem ex_member_iff (P : Program) (d l : Nat) (D : Definition) (m : MemberDecl)
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m) (Q : MemberDecl → Prop) :
    (∃ D' m', P.definitions[d]? = some D' ∧ D'.member l = some m' ∧ Q m') ↔ Q m := by
  constructor
  · rintro ⟨D', m', hD', hm', hq⟩
    rw [hD] at hD'; cases hD'
    rw [hm] at hm'; cases hm'
    exact hq
  · intro hq
    exact ⟨D, m, hD, hm, hq⟩

/-- The reports of the kind `lengths` at the spot of a member. -/
theorem reports_member_iff (P : Program) (A : Annotations) (L : Limits) (d l : Nat)
    (D : Definition) (m : MemberDecl) (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (y : Report) :
    (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = .member d l) ↔
      y.kind = .lengths ∧ y.spot = .member d l ∧
        ((∃ ns, y.reason = .length ns ∧ Long.FailsAt P A L.rows d m.expr (A.member d l) ns ∧
            ¬ P.TooManyOccurrences A ∧
            (y.secondary = true ↔ Long.SecondaryAt P A L.rows d m.expr (A.member d l) ns)) ∨
          (y.reason = .total ∧ ¬ P.TotalOk A L.rows d m ∧ y.secondary = false)) := by
  obtain ⟨k, s, c, sec⟩ := y
  simp only
  constructor
  · rintro ⟨⟨hf, hin, -, hs⟩, rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    simp only [Spot.Fails] at hf
    obtain ⟨D', m', hD', hm', hf | hf⟩ := hf
    · obtain ⟨ns, rfl, hf⟩ := hf
      rw [hD] at hD'; cases hD'
      rw [hm] at hm'; cases hm'
      refine Or.inl ⟨ns, rfl, hf, hin trivial, ?_⟩
      simp only [Spot.Secondary] at hs
      rwa [ex_member_iff P d l D m hD hm (fun m => Long.SecondaryAt P A L.rows d m.expr (A.member d l) ns)] at hs
    · obtain ⟨rfl, hf⟩ := hf
      rw [hD] at hD'; cases hD'
      rw [hm] at hm'; cases hm'
      refine Or.inr ⟨rfl, hf, ?_⟩
      cases sec
      · rfl
      · exfalso
        have := hs.mp rfl
        simp [Spot.Secondary] at this
  · rintro ⟨rfl, rfl, h | h⟩
    · obtain ⟨ns, rfl, hf, hin, hs⟩ := h
      refine ⟨⟨?_, fun _ => hin, fun h => absurd h (by simp [Reason.WalksExpression]), ?_⟩, rfl, rfl⟩
      · exact ⟨D, m, hD, hm, Or.inl ⟨ns, rfl, hf⟩⟩
      · simp only [Spot.Secondary]
        rwa [ex_member_iff P d l D m hD hm (fun m => Long.SecondaryAt P A L.rows d m.expr (A.member d l) ns)]
    · obtain ⟨rfl, hf, rfl⟩ := h
      refine ⟨⟨?_, fun h => absurd h (by simp [Reason.InExpression]),
        fun h => absurd h (by simp [Reason.WalksExpression]), ?_⟩, rfl, rfl⟩
      · exact ⟨D, m, hD, hm, Or.inr ⟨rfl, hf⟩⟩
      · simp [Spot.Secondary]

/-- The reports of the kind `lengths` at the spot of the size of a unit. -/
theorem reports_size_iff (P : Program) (A : Annotations) (L : Limits) (d m u : Nat)
    (D : Definition) (hD : P.definitions[d]? = some D) (y : Report) :
    (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = .size d m u) ↔
      y.kind = .lengths ∧ y.spot = .size d m u ∧
        ∃ ns, y.reason = .length ns ∧ ¬ P.TooManyOccurrences A ∧
          (∃ t r, t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧ r.name = u ∧
            Long.FailsAt P A L.rows d r.size (A.size d m u) ns) ∧
          (y.secondary = true ↔ ∃ t r, t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧ r.name = u ∧
            Long.SecondaryAt P A L.rows d r.size (A.size d m u) ns) := by
  obtain ⟨k, s, c, sec⟩ := y
  simp only
  constructor
  · rintro ⟨⟨hf, hin, -, hs⟩, rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    simp only [Spot.Fails] at hf
    obtain ⟨D', t, r, hD', ht, htm, hr, hrn, ns, rfl, hf⟩ := hf
    rw [hD] at hD'; cases hD'
    refine ⟨ns, rfl, hin trivial, ⟨t, r, ht, htm, hr, hrn, hf⟩, ?_⟩
    simp only [Spot.Secondary] at hs
    constructor
    · intro h
      obtain ⟨D', t, r, hD', ht, htm, hr, hrn, hsec⟩ := hs.mp h
      rw [hD] at hD'; cases hD'
      exact ⟨t, r, ht, htm, hr, hrn, hsec⟩
    · rintro ⟨t, r, ht, htm, hr, hrn, hsec⟩
      exact hs.mpr ⟨D, t, r, hD, ht, htm, hr, hrn, hsec⟩
  · rintro ⟨rfl, rfl, ns, rfl, hin, ⟨t, r, ht, htm, hr, hrn, hf⟩, hs⟩
    refine ⟨⟨?_, fun _ => hin, fun h => absurd h (by simp [Reason.WalksExpression]), ?_⟩, rfl, rfl⟩
    · exact ⟨D, t, r, hD, ht, htm, hr, hrn, ns, rfl, hf⟩
    · simp only [Spot.Secondary]
      constructor
      · intro h
        obtain ⟨t, r, ht, htm, hr, hrn, hsec⟩ := hs.mp h
        exact ⟨D, t, r, hD, ht, htm, hr, hrn, hsec⟩
      · rintro ⟨D', t, r, hD', ht, htm, hr, hrn, hsec⟩
        rw [hD] at hD'; cases hD'
        exact hs.mpr ⟨t, r, ht, htm, hr, hrn, hsec⟩

end Lemma.Link
