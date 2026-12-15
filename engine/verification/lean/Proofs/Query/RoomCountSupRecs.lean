module
public import Proofs.Query.RoomCountSupCount
public import Proofs.QueryOutcomeProgressTyped
public import Proofs.QueryRecord

/-! Layer 9 of the room (route B), job 2 of lc-run-10: **the premise `SupRecs` of `sup_count` from
exact records**, but for the families of the size of a unit.

A place on the reads of a supplied amount (`SupWalk`) is a leaf (`LeafW`: an application or a list
of rows of a `given` that a walk reads, `walk_props`) or the size of a unit (`UnitReads.size`)
(`supWalk_cases`). A leaf reads nothing (`leaf_noRead`), so an exact record of it (`ARec.Rep`: its
reads by `MayReadOwn`, its families reached by `MayReadOwn`) reads nothing and has no family but the
place (`rep_leaf_recs`). The size of a unit reads only its row (`sizeOf_reads`: `Step.sizeOf` is the
only rule of a `sizeOf`), so the reads of its exact record are its row (`rep_size_reads`).

The families of the size of a unit are not held by `ARec.Rep`: `familiesRead` gives only that they
are reached by `MayReadOwn` and may have a `present` source, and the row of a size may name a member
(`Program.SizeOk` asks only that the size have no `given` among its occurrences), whose `given` may
change in the widening world. The Rust gives the size of a unit no family but itself (`compute`:
`flows` is false at a `sizeOf`, so `pass_elements` adds none; `el.families.insert(id(pi))` when the
rep is `Top`). That is the one premise left (`SizeFams`), a fact of the run's records. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand

variable {w : World} {A : Annotations} {L : Limits}

/-- **A place on the reads of a supplied amount is a leaf or the size of a unit.** -/
theorem supWalk_cases (E : Env w A L) {τ : Place} (h : SupWalk w τ) :
    LeafW w τ ∨ ∃ Φ m u, τ = ⟨Φ, .sizeOf m u⟩ := by
  obtain ⟨π, f, hf, hs⟩ := h
  obtain ⟨dd, D, e, hsite, -, -⟩ := hf.good
  have hW := toUnit_keys (w := w) hsite
  rcases hs with hw | ⟨rs, hu, hσ⟩
  · exact Or.inl (walk_props E hW hw).2.1
  · cases hu with
    | @size _ κ i rs hκ hi =>
      rcases List.mem_append.mp hσ with h | h
      · have hK : WalkKeys w (fun x => x <+: κ) := fun k hk hb =>
          hW k (by obtain ⟨q', hq', hm⟩ := matches_prefix hκ hk; exact ⟨q', hq', hm⟩) hb
        exact Or.inl (walk_props E hK (chain_walk E _ le_rfl hi h)).2.1
      · simp only [List.mem_singleton] at h
        exact Or.inr ⟨_, _, _, h⟩
    | @list _ κ q rest i rs l j D m hq hκ hi hD hm hr =>
      have hqf : q <+: f.1 := ⟨[.label l, .position j] ++ rest, by rw [hq]; simp⟩
      rcases List.mem_append.mp hσ with h | h
      · have hK : WalkKeys w (fun x => x <+: κ) := fun k hk hb =>
          hW k (by obtain ⟨q', hq', hm⟩ := matches_prefix hκ hk; exact ⟨q', hq'.trans hqf, hm⟩) hb
        exact Or.inl (walk_props E hK (chain_walk E _ le_rfl hi h)).2.1
      · simp only [List.mem_singleton] at h
        subst h
        -- the key of the factor is a site, so it has no position `0`
        have hj : j ≠ 0 := by
          rintro rfl
          exact OutcomeReach.site_noZero ((Ctx.sitesRight w.ctx _ _).mp hsite) (.position 0)
            (by rw [hq]; simp) rfl
        have hpj : Segment.Matches (.position j) (.position j) := by
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
          rfl
        have hk : ToUnit f.1 (κ ++ [.label l, .position j]) :=
          ⟨q ++ [.label l, .position j], ⟨rest, by rw [hq]⟩,
            matches_app hκ (List.Forall₂.cons (show Segment.Matches (.label l) (.label l) from rfl)
              (List.Forall₂.cons hpj List.Forall₂.nil))⟩
        exact Or.inl (walk_props E hW (WalkDem.list hi hk hD hm hr)).2.1

/-- **An exact record of a leaf reads nothing and has no family but the place.** -/
theorem rep_leaf_recs {τ : Place} {a : ARec} (hL : LeafW w τ) (ha : ARec.Rep w τ a) :
    ∀ σ ∈ a.reads ++ a.families, σ = τ := by
  intro σ hσ
  rcases List.mem_append.mp hσ with h | h
  · exact (leaf_noRead hL (Record.mayReadOwn_mayRead (ha.readsOwn σ h))).elim
  · rcases Relation.ReflTransGen.cases_head (ha.familiesRead σ h) with he | ⟨ρ, hr, -⟩
    · exact he.symm
    · exact (leaf_noRead hL (Record.mayReadOwn_mayRead hr)).elim

/-- **The size of a unit reads only its row.** -/
theorem sizeOf_reads {Φ : Frame} {m u : Nat} {ρ : Place}
    (h : MayReadOwn w ⟨Φ, .sizeOf m u⟩ ρ) : SizeRow w ⟨Φ, .sizeOf m u⟩ ρ := by
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | sizeOf _ hD he _ _ =>
        simp only [List.mem_singleton] at hρ
        exact ⟨Φ, m, u, _, _, rfl, hD, he, hρ⟩
    | keys hx _ _ _ _ => simp at hx
  | listOf hb _ => simp [Expr.bodyOp?] at hb
  | body hb _ _ => simp [Expr.bodyOp?] at hb
  | pick hx _ _ _ => simp [Expr.picksFrom?] at hx
  | keyElem hx _ _ _ => simp at hx
  | keyPlace hx _ _ _ _ _ _ => simp at hx

/-- **The reads of an exact record of the size of a unit are its row.** -/
theorem rep_size_reads {Φ : Frame} {m u : Nat} {a : ARec}
    (ha : ARec.Rep w ⟨Φ, .sizeOf m u⟩ a) : ∀ σ ∈ a.reads, SizeRow w ⟨Φ, .sizeOf m u⟩ σ :=
  fun σ h => sizeOf_reads (ha.readsOwn σ h)

/-- The families of the records of the sizes of units on the reads of a supplied amount are the
place or its row (the Rust: the place, when its rep is `Top`). A premise on the run's records that
`ARec.Rep` does not give. -/
def SizeFams (w : World) (rec : Place → ARec → Prop) : Prop :=
  ∀ τ a (Φ : Frame) (m u : Nat), SupWalk w τ → rec τ a → τ = ⟨Φ, .sizeOf m u⟩ →
    ∀ σ ∈ a.families, σ = τ ∨ SizeRow w τ σ

/-- **`SupRecs` from exact records and `SizeFams`.** -/
theorem supRecs_of_rep {rec : Place → ARec → Prop} (E : Env w A L)
    (hrep : ∀ τ a, rec τ a → ARec.Rep w τ a) (hsize : SizeFams w rec) : SupRecs w rec := by
  intro τ a hτ ha σ hσ
  rcases supWalk_cases E hτ with hL | ⟨Φ, m, u, rfl⟩
  · exact Or.inl (rep_leaf_recs hL (hrep _ a ha) σ hσ)
  · rcases List.mem_append.mp hσ with h | h
    · exact Or.inr (rep_size_reads (hrep _ a ha) σ h)
    · exact hsize _ a Φ m u hτ ha rfl σ h

/-- **`sup_count` with `SupRecs` from exact records and `SizeFams`.** -/
theorem sup_count_rep {k : RunKind} {ch : Key → Key} {π₀ : Place} {rec : Place → ARec → Prop}
    (E : Env w A L) (hrep : w.ctx.RequestRepresentable) (hI2 : ReqPos w.ctx.req) {N : Nat}
    (hN : w.rowLimit ≤ N) (hex : ∀ τ a, rec τ a → ARec.Rep w τ a) (hsize : SizeFams w rec) :
    FinLe (KSup k w ch π₀ rec) (3 * Rreq w.ctx.prog A N) :=
  sup_count E hrep hI2 hN (supRecs_of_rep E hex hsize)

end Lemma.Link.RoomCount
