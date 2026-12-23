module
public import Proofs.QueryRankDefs
public import Proofs.QueryWorldTS
public import Proofs.RankSpec
public import Proofs.QuerySiteBase

/-! The order of `μ`, the occurrences tied to a
frame (`TiedW`) of parts, operands and bodies, and the operator of a binder in the frame outside, with
its scope. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-- The hypotheses about a world that `μ` orders: its request is one of a plan, no request of
the world gives a row that its request does not make (`World.Rows`), and a member that a request of
the world may yet supply has a key that stands for the key of a member with a `given` and no
fallback, at a site (`sup`). A row that a request may yet give may have rows of its own definition,
which are the same instance (`rowPath`), so a world with such rows is not ordered. -/
structure RHyp (w : World) (A : Annotations) : Prop extends TS.Hyp w A where
  norows : ¬ w.Rows
  sup : ∀ Φ l, w.Supplies Φ l → ∃ k, Key.Matches (Φ.keyOf l) k ∧
    w.ctx.evidence.KeyOfNoFallback w.ctx.prog k ∧ w.ctx.evidence.KeyOf w.ctx.prog k

instance : Coe (RHyp w A) (TS.Hyp w A) := ⟨RHyp.toHyp⟩

/-- The widening world satisfies the hypotheses, for every `Ch`. -/
theorem rhyp_widening {c : Ctx} {A : Annotations} (hS : Setup c A) (Ch : Place → Prop) :
    RHyp (Ctx.wideningCh c Ch) A :=
  ⟨TS.hyp_widening hS Ch, fun h => h, fun _ _ ⟨k, hm, _, hn, hk⟩ => ⟨k, hm, hn, hk⟩⟩

/-! ## The least tied occurrence -/

theorem tiedW_least {π : Place} (h : ∃ r l, TiedW w A π r l) :
    TiedW w A π (rankW w A π) (layerW w A π) := by
  obtain ⟨r, l, hr⟩ := h
  have h1 : rankW w A π ∈ {r | ∃ l, TiedW w A π r l} := Nat.sInf_mem ⟨r, l, hr⟩
  obtain ⟨l1, hl1⟩ := h1
  exact Nat.sInf_mem (s := {l | TiedW w A π (rankW w A π) l}) ⟨l1, hl1⟩

theorem rankW_le {π : Place} {r l : Nat} (h : TiedW w A π r l) : rankW w A π ≤ r :=
  Nat.sInf_le ⟨l, h⟩

theorem layerW_le {π : Place} {l : Nat} (h : TiedW w A π (rankW w A π) l) : layerW w A π ≤ l :=
  Nat.sInf_le h

/-- The row measure of a place at rank `k`. -/
noncomputable def rowsL (w : World) (A : Annotations) (k : Nat) (π : Place) : Nat :=
  w.rowsAt A k π.frame.instance.definition π.frame.instance.path

/-- A place is below another that reads something, when it has a tied occurrence below each tied
occurrence of the other: of a lower rank; or of its rank with fewer rows left; or with as many and a
lower layer; or with that layer and fewer binders. -/
theorem mu_lt {π ρ : Place} (hne : ∃ r l, TiedW w A π r l) (hnl : ¬ LeafW w π)
    (hb : ∀ r l, TiedW w A π r l → ∃ r' l', TiedW w A ρ r' l' ∧
      (r' < r ∨ (r' = r ∧ rowsL w A r ρ < rowsL w A r π) ∨ (r' = r ∧ rowsL w A r ρ = rowsL w A r π ∧ l' < l) ∨
        (r' = r ∧ rowsL w A r ρ = rowsL w A r π ∧ l' = l ∧ ρ.frame.bound.length < π.frame.bound.length))) :
    μ w A ρ < μ w A π := by
  have h0 := tiedW_least hne
  obtain ⟨r', l', ht', hlt⟩ := hb _ _ h0
  have hr' := rankW_le ht'
  unfold μ
  simp only [hnl, ite_false, Prod.Lex.toLex_lt_toLex]
  by_cases hf : LeafW w ρ
  · simp [hf]
  simp only [hf, ite_false, lt_self_iff_false, true_and, false_or]
  unfold rowsL at hlt
  rcases Nat.lt_or_ge (rankW w A ρ) (rankW w A π) with h | h
  · exact Or.inl h
  have hre : rankW w A ρ = rankW w A π := by omega
  have hrr : r' = rankW w A π := by omega
  have hl : TiedW w A ρ (rankW w A ρ) l' := by rw [hre, ← hrr]; exact ht'
  have hll := layerW_le hl
  refine Or.inr ⟨hre, ?_⟩
  rw [hre]
  rcases hlt with h1 | ⟨-, h2⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3, h4⟩
  · omega
  · exact Or.inl h2
  · exact Or.inr ⟨h2, Or.inl (by omega)⟩
  · rcases Nat.lt_or_ge (layerW w A ρ) (layerW w A π) with h5 | h5
    · exact Or.inr ⟨h2, Or.inl h5⟩
    · exact Or.inr ⟨h2, Or.inr ⟨by omega, h4⟩⟩

/-- A place that reads nothing is below a place that is not one. -/
theorem mu_lt_leaf {π ρ : Place} (hl : LeafW w ρ) (hnl : ¬ LeafW w π) : μ w A ρ < μ w A π := by
  unfold μ
  simp [hl, hnl, Prod.Lex.toLex_lt_toLex]

/-! ## Tied occurrences -/

/-- An occurrence tied to the frame whose scope types the frame, of an expression that is no size,
gives its rank and layer. -/
theorem tiedW_of {π : Place} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)}
    {a : Ann} (hs : ∀ m u, π.expr ≠ .sizeOf m u) (hd : d = π.frame.instance.definition)
    (h : OccR w.ctx.prog A d Γ ops π.frame.operators π.frame.owner π.expr a)
    (hF : FrameTyW w.ctx.prog A π.frame Γ) : TiedW w A π a.rank a.layer := by
  refine ⟨d, Γ, ops, a, hd, h, hF, ?_⟩
  rcases π with ⟨Φ, e⟩
  cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hs _ _)

/-- The rank and layer of a tied occurrence of an expression that is no size. -/
theorem tiedW_inv {π : Place} {r l : Nat} (hs : ∀ m u, π.expr ≠ .sizeOf m u)
    (h : TiedW w A π r l) : ∃ (d : Nat) (Γ : Scope) (ops : List (Nat × Nat)) (a : Ann),
      d = π.frame.instance.definition ∧
      OccR w.ctx.prog A d Γ ops π.frame.operators π.frame.owner π.expr a ∧
      FrameTyW w.ctx.prog A π.frame Γ ∧ a.rank = r ∧ a.layer = l := by
  obtain ⟨d, Γ, ops, a, hd, ho, hF, hm⟩ := h
  refine ⟨d, Γ, ops, a, hd, ho, hF, ?_⟩
  rcases π with ⟨Φ, e⟩
  cases e <;> first | exact hm | exact absurd rfl (hs _ _)

/-- A part of a tied place, read in its frame, that is no list operator and no `given`, is tied below
it. -/
theorem part_lt (H : TS.Hyp w A) {Φ : Frame} {e p : Expr} (hp : p ∈ e.parts)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hse : ∀ m u, e ≠ .sizeOf m u)
    (hne : ∃ r l, TiedW w A ⟨Φ, e⟩ r l) (hnl : ¬ LeafW w ⟨Φ, e⟩) :
    (∃ r l, TiedW w A ⟨Φ, p⟩ r l) ∧ μ w A ⟨Φ, p⟩ < μ w A ⟨Φ, e⟩ := by
  have hR := H.setup.planned.hranked
  have hpt : ∀ r l, TiedW w A ⟨Φ, e⟩ r l → ∃ pa : Ann, TiedW w A ⟨Φ, p⟩ pa.rank pa.layer ∧
      (pa.rank < r ∨ (pa.rank = r ∧ pa.layer < l)) := by
    intro r l h
    obtain ⟨d, Γ, ops, a, hd, hocc, hF, h1, h2⟩ := tiedW_inv hse h
    obtain ⟨pa, hmem, hb⟩ := (hocc.ranked hR).exists_part hp
    refine ⟨pa, tiedW_of (hocc.part_not_sizeOf H.setup.structural hp hn hg) hd (OccR.part hocc hmem hn hg) hF, ?_⟩
    subst h1 h2
    exact hb
  obtain ⟨r, l, h⟩ := hne
  obtain ⟨pa, hpa, -⟩ := hpt r l h
  refine ⟨⟨_, _, hpa⟩, mu_lt ⟨r, l, h⟩ hnl fun r l h => ?_⟩
  obtain ⟨pa, hpa, hb⟩ := hpt r l h
  refine ⟨_, _, hpa, ?_⟩
  rcases hb with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))

end Rank

end QueryDepthW

end Lemma.Ir
