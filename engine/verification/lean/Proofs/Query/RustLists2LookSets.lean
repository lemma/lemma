module

public import Proofs.Query.RustLists2LookTop
public import Proofs.Query.RustAStepSpec

/-! Part C8 of goal 5 (proof plan 2.5), run 2: the results of `lookup` of `astep/lists.rs` as
`AStepSets` (RustAStepSpec.lean, part C7c), the general case with `S = StepOut` but at a `Top`
table:

- `lookup_empty_sets`: a place read with no outcome (`any_empty`): the empty result.
- `lookup_keyTop_sets`: the branch `any_top` (`lookup_keyTop_exact`, `lookup_reads_all`).
- `lookup_tableTop_sets`: a `Top` table, the case `TopLookup` (not the general case).
- `lookup_search_sets`: the search in the mode `Pass` (`lookup_wit_exact`, `lookup_wit_reads`). -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Classical

variable {w : World} {Φ : Frame} {tb : Expr} {ks : List Expr}

theorem lookup_notGiven : ∀ l fb, (⟨Φ, .lookup tb ks⟩ : Place).expr ≠ .given l fb :=
  fun _ _ h => by cases h

theorem f2_idx {P : List Place} {es : List Expr} {idx : List Nat}
    (hF : List.Forall₂ (fun (e : Expr) (g : Nat) => P[g]? = some (⟨Φ, e⟩ : Place)) es idx) :
    (∀ g ∈ idx, ∃ e ∈ es, P[g]? = some (⟨Φ, e⟩ : Place)) ∧
      ∀ e ∈ es, ∃ g : Nat, P[g]? = some (⟨Φ, e⟩ : Place) := by
  induction hF with
  | nil => exact ⟨fun g h => (by cases h), fun e h => (by cases h)⟩
  | cons h _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun g hg => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨e', he', hm⟩ := ih1 g hg
        exact ⟨e', List.mem_cons_of_mem _ he', hm⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, h⟩
      · exact ih2 e he

/-- The distinct key places of the Rust are the key places. -/
theorem lookupKeys_mem (Φ : Frame) (ks : List Expr) (e : Expr) :
    e ∈ (lookupKeys ks).1 ↔ e ∈ ks := by
  obtain ⟨-, hF, hcov⟩ := lookupKeys_spec Φ ks
  obtain ⟨h1, h2⟩ := f2_idx hF
  constructor
  · intro he
    obtain ⟨g, hg, hge⟩ := List.getElem_of_mem he
    obtain ⟨e', he', hm⟩ := h1 g (hcov g (by simpa using hg))
    simp only [List.getElem?_map, List.getElem?_eq_getElem hg, hge, Option.map_some,
      Option.some.injEq, Place.mk.injEq, true_and] at hm
    rw [hm]
    exact he'
  · intro he
    obtain ⟨g, hm⟩ := h2 e he
    have hmem := List.mem_of_getElem? hm
    obtain ⟨e', he', hee⟩ := List.mem_map.mp hmem
    simp only [Place.mk.injEq, true_and] at hee
    exact hee ▸ he'

/-- The places of the distinct keys with the table are the places that `lookup` reads. -/
theorem lookup_reads_mem (ρ : Place) :
    ρ = ⟨Φ, tb⟩ ∨ ρ ∈ (lookupKeys ks).1.map (fun e => (⟨Φ, e⟩ : Place)) ↔
      ρ ∈ lookupPs Φ tb ks := by
  simp only [lookupPs, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, (lookupKeys_mem Φ ks e).mp he, rfl⟩
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, (lookupKeys_mem Φ ks e).mpr he, rfl⟩

/-- **A place read with no outcome** (`any_empty`): the empty result. -/
theorem lookup_empty_sets (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ MayOut w ρ x) :
    AStepSets w ⟨Φ, .lookup tb ks⟩ ARep.empty [] :=
  astepSets_stepOut lookup_notGiven
    (exact_congr (clo_congr fun o => ⟨False.elim, fun ⟨M, rs, h, hV⟩ => lookup_none he M rs o h hV⟩)
      exact_empty)
    (fun ρ => ⟨fun h => (by cases h), fun h => (lookup_reads_none he ρ h).elim⟩)

/-- **The branch `any_top`**: the rep exact for every violation and rigid value and the instances of
the step, and the reads the table and the keys. -/
theorem lookup_keyTop_sets (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, MayBePresent w ρ) {L : Outcome → Prop}
    (hL : ∀ o, L o → ∃ i, o = .val (.inst i))
    (hinst : ∀ i, StepOut w ⟨Φ, .lookup tb ks⟩ (.val (.inst i)) ↔ L (.val (.inst i)))
    {C : ARep} (hC : Exact (Clo (Union RV L)) C) {rds : List Place}
    (hrds : ∀ ρ, ρ ∈ rds ↔ ρ ∈ lookupPs Φ tb ks) :
    AStepSets w ⟨Φ, .lookup tb ks⟩ C rds :=
  astepSets_stepOut lookup_notGiven (lookup_keyTop_exact hall hm hL hinst hC)
    (fun ρ => (hrds ρ).trans (lookup_reads_all hall hm ρ).symm)

/-- **A `Top` table** (the case `TopLookup`): with every place read that may have an outcome, the
rep exact for every violation and rigid value (`topR`, no table walked) is exact for the closure of
the outcomes with a `present` source, and the reads are the table and the keys. -/
theorem lookup_tableTop_sets (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, MayOut w ρ x)
    (hmt : MayBePresent w ⟨Φ, tb⟩) {C : ARep} (hC : Exact (Clo RV) C) {rds : List Place}
    (hrds : ∀ ρ, ρ ∈ rds ↔ ρ ∈ lookupPs Φ tb ks) :
    AStepSets w ⟨Φ, .lookup tb ks⟩ C rds := by
  have hm : ∃ ρ ∈ lookupPs Φ tb ks, MayBePresent w ρ := ⟨_, List.mem_cons_self, hmt⟩
  obtain ⟨M, o0, h0, hV0, hp0⟩ := lookup_present_run hall hm
  refine Or.inr (Or.inr (Or.inl ⟨tb, ⟨⟨ks, rfl⟩, hmt⟩, exact_congr (fun o => (clo_present_rv
    (fun o h => h.2) ⟨o0, ⟨M, _, h0, hV0⟩, hp0⟩ o).symm) hC, fun ρ => ?_⟩))
  exact ((hrds ρ).trans (lookup_reads_all hall hm ρ).symm).trans (reads_own_iff lookup_notGiven ρ)

/-- **The search in the mode `Pass`**: no place read may have a `present` source. -/
theorem lookup_search_sets {R : Place → ARec} (hA : ∀ ρ ∈ lookupPs Φ tb ks, ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ MayBePresent w ρ) {C : ARep}
    (hC : Exact (Clo (WitOut w R .pass ⟨Φ, .lookup tb ks⟩)) C) {rds : List Place}
    (hrds : ∀ ρ, ρ ∈ rds ↔ WitRead w R .pass ⟨Φ, .lookup tb ks⟩ ρ) :
    AStepSets w ⟨Φ, .lookup tb ks⟩ C rds := by
  have h1 : Exact (Clo (Union (fun _ => False) (WitOut w R .pass ⟨Φ, .lookup tb ks⟩))) C :=
    exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) hC
  have h2 := lookup_wit_exact hA hnt h1
  exact astepSets_stepOut lookup_notGiven
    (exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) h2)
    (fun ρ => (hrds ρ).trans (lookup_wit_reads hA hnt ρ))

end Lemma.Link.QueryLists
