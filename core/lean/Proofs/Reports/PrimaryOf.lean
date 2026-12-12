module

public import Proofs.Reports.PrimaryChain
public import Proofs.Reports.PrimaryUnsupported

/-! `ReportsPrimary` from the chains. Every secondary report is traced to a primary one but those of
a ranking whose witness is `Ranked.Unsupported`: that arm is not provable as stated (see the
report that goes with this file), and is left as the hypothesis `RankUnsupportedPrimary`. -/

@[expose] public section

namespace Lemma.Ir

namespace Primary

open Classical

variable {P : Program} {A : Annotations} {L : Limits}

/-- The ranking fails at the path at a node where `Ranked.Unsupported` holds. -/
def RankUnsupported (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann)
    (ns : List Nat) : Prop :=
  Walk.FailsAtWith P.RankStep (fun c n => Ranked P A c.1 c.2 n.1 n.2)
    (fun c n => Ranked.Unsupported P A c.1 n.1 n.2) (⟨d, []⟩, []) (e, a) ns

/-- A secondary ranking of a member or of the size of a unit that is secondary by
`Ranked.Unsupported`. -/
def RankUnsupportedReport (P : Program) (A : Annotations) (r : Report) : Prop :=
  match r.kind, r.spot, r.reason with
  | .ranking, .member d l, .rank ns =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      RankUnsupported P A d m.expr (A.member d l) ns
  | .ranking, .size d m u, .rank ns =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ RankUnsupported P A d r.size (A.size d m u) ns
  | _, _, _ => False

/-- What is left: a secondary ranking by `Ranked.Unsupported` has a primary report. -/
def RankUnsupportedPrimary : Prop :=
  ∀ P A L r, r ∈ Reports P A L → r.secondary = true → RankUnsupportedReport P A r →
    ∃ r' ∈ Reports P A L, r'.secondary = false

/-- The cases of a secondary ranking: by `Ranked.Unsupported`, or a scope cause. -/
theorem rank_secondary {d : Nat} {e : Expr} {a : Ann} {ns : List Nat}
    (h : Ranked.SecondaryAt P A ⟨d, []⟩ e a ns) :
    RankUnsupported P A d e a ns ∨ ∃ c, c.InExpression ∧ P.ScopeFails A d e a c := by
  rcases h with ⟨hnr, c, n, hw, hi, hq⟩ | ⟨-, -, hnb⟩
  · rcases hq with hq | hq
    · exact Or.inl ⟨hnr, c, n, hw, hi, hq⟩
    · have hnf : ¬ Ann.Fits a e :=
        not_fits_root (fun _ _ _ _ _ hs => ⟨hs.1, hs.2.1⟩) hw hq
      obtain ⟨ns', hns'⟩ := annotationShape_of (d := d) (P := P) hnf
      exact Or.inr ⟨.annotationShape ns', trivial, hns'⟩
  · exact Or.inr (nameBreaks_scope a hnb)

theorem secondary_cases {k : Rejection} {s : Spot} {c : Reason}
    (h : Spot.Secondary P A L k s c) :
    (∃ d l ns, k = .ranking ∧ s = .member d l ∧ c = .rank ns) ∨
    (∃ d m u ns, k = .ranking ∧ s = .size d m u ∧ c = .rank ns) ∨
    (∃ d l ns, k = .typing ∧ s = .member d l ∧ c = .noType ns) ∨
    (∃ d m u ns, k = .typing ∧ s = .size d m u ∧ c = .sizeNoType ns) ∨
    (∃ d l, k = .typing ∧ s = .member d l ∧ c = .declaredTypeMismatch) ∨
    (∃ d m u, k = .typing ∧ s = .size d m u ∧ c = .sizeTypeMismatch) ∨
    (∃ d l ns, k = .lengths ∧ s = .member d l ∧ c = .length ns) ∨
    (∃ d m u ns, k = .lengths ∧ s = .size d m u ∧ c = .length ns) := by
  cases k <;> cases s <;> cases c <;> simp [Spot.Secondary] at h ⊢

end Primary

/-- A program that is not planned has a primary report, given that it has a report, and that a
secondary ranking by `Ranked.Unsupported` has a primary report. Every other secondary report is
traced to a primary one (`Primary.noType_secondary`, `sizeNoType_secondary`,
`declaredTypeMismatch_secondary`, `sizeTypeMismatch_secondary`, `length_member_secondary`,
`length_size_secondary`, `rank_secondary`). -/
theorem reportsPrimary_of_unsupported (hC : ReportsComplete) (hU : Primary.RankUnsupportedPrimary) :
    ReportsPrimary := by
  intro P A L hnp
  have hne : Reports P A L ≠ ∅ := fun h => hnp ((hC P A L).mpr h)
  obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr hne
  by_cases hs : r.secondary = true
  swap
  · exact ⟨r, hr, by simpa using hs⟩
  have hr' := hr
  obtain ⟨hf, hfil, -, hflag⟩ := hr'
  have hsec := hflag.mp hs
  rcases r with ⟨s, k, c, b⟩
  simp only at hsec hfil hs
  rcases Primary.secondary_cases hsec with
    ⟨d, l, ns, rfl, rfl, rfl⟩ | ⟨d, m, u, ns, rfl, rfl, rfl⟩ | ⟨d, l, ns, rfl, rfl, rfl⟩ |
    ⟨d, m, u, ns, rfl, rfl, rfl⟩ | ⟨d, l, rfl, rfl, rfl⟩ | ⟨d, m, u, rfl, rfl, rfl⟩ |
    ⟨d, l, ns, rfl, rfl, rfl⟩ | ⟨d, m, u, ns, rfl, rfl, rfl⟩
  · have hT := hfil trivial
    obtain ⟨D, m, hD, hm, hsa⟩ := hsec
    rcases Primary.rank_secondary hsa with hu | ⟨c, -, hc⟩
    · exact hU P A L _ hr hs ⟨D, m, hD, hm, hu⟩
    · exact Primary.scope_member hD hm hc hT
  · have hT := hfil trivial
    obtain ⟨D, t, r, hD, ht, hm, hr2, hu2, hsa⟩ := hsec
    rcases Primary.rank_secondary hsa with hu | ⟨c, -, hc⟩
    · exact hU P A L _ hr hs ⟨D, t, r, hD, ht, hm, hr2, hu2, hu⟩
    · exact Primary.scope_size hD ht hm hr2 hu2 hc hT
  · exact Primary.noType_secondary hsec (hfil trivial)
  · exact Primary.sizeNoType_secondary hsec (hfil trivial)
  · exact Primary.declaredTypeMismatch_secondary hsec
  · exact Primary.sizeTypeMismatch_secondary hsec
  · exact Primary.length_member_secondary hsec (hfil trivial)
  · exact Primary.length_size_secondary hsec (hfil trivial)

end Lemma.Ir
