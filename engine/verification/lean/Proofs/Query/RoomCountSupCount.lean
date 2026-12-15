module
public import Proofs.Query.RoomCountSupKeys

/-! Layer 9 of the room (route B): **the field `sup` of `PlaceCounts`, `KSup ≤ 3 * Rreq`**
(lc-run-6, job 4).

Per factor `f` the request names (at most `factors`, `reqFactors_le`), the places on the reads of
its unit are one per key (`SupPlace`, `RoomCountSupKeys`). The keys of the instances the walk
reaches have no position but `0` after a position `0` (`aInst_zeroTail`), at most `rho` of the site
of `f.1` rows (`site_rho`: a reached key has at most `World.rowLimit` rows and no more than the
site `f.1`), so at most `rhoU`, and at most `Kd rhoU` parts (`finC_inv`). So the keys of the places
a walk reads are at most `(Kd r + 1) * (r + 1)` and the sizes `r + 1` (`r = rhoU`). The records of
these places read only the row of a size (`SupRecs`, a fact of the run's records), so the images add
at most as many. Together `2 * (r + 1) * (Kd r + 2) ≤ 3 * (r + 2) * (Kd r + 1)` per factor. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Counting -/

/-- **A relation with at most one image per element maps a finset to at most as many.** -/
theorem card_functional {α β : Type} (s : Finset α) (R : α → β → Prop)
    (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∃ t : Finset β, (∀ b, (∃ a ∈ s, R a b) → b ∈ t) ∧ t.card ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun b ⟨a, ha, _⟩ => absurd ha (Finset.notMem_empty a), by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t, ht, htc⟩ := ih
    by_cases hb : ∃ b, R a b
    · obtain ⟨b, hab⟩ := hb
      refine ⟨insert b t, fun b' ⟨a', ha', hb'⟩ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp ha' with rfl | ha'
        · rw [hR _ _ _ hb' hab]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (ht b' ⟨a', ha', hb'⟩)
      · rw [Finset.card_insert_of_notMem ha]
        exact (Finset.card_insert_le _ _).trans (by omega)
    · refine ⟨t, fun b' ⟨a', ha', hb'⟩ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp ha' with rfl | ha'
        · exact absurd ⟨b', hb'⟩ hb
        · exact ht b' ⟨a', ha', hb'⟩
      · rw [Finset.card_insert_of_notMem ha]
        omega

/-- **The keys with no position but `0` after a position `0` that match a prefix of `f` of `1` to
`B` parts with at most `r` positions are at most `B * (r + 1)`.** -/
theorem keys_card_le (f : Key) (B r : Nat) :
    ∃ s : Finset Key, (∀ k q, q <+: f → 1 ≤ q.length → q.length ≤ B → posCount q ≤ r →
      Key.Matches k q → ZeroTail k → k ∈ s) ∧ s.card ≤ B * (r + 1) := by
  let Q : Finset Key :=
    (f.inits.filter fun q => decide (1 ≤ q.length ∧ q.length ≤ B ∧ posCount q ≤ r)).toFinset
  have hQ : ∀ q, q ∈ Q ↔ q <+: f ∧ 1 ≤ q.length ∧ q.length ≤ B ∧ posCount q ≤ r := by
    intro q
    simp only [Q, List.mem_toFinset, List.mem_filter, List.mem_inits, decide_eq_true_eq]
  have hS : ∀ q ∈ Q, ∃ t : Finset Key,
      (∀ k, Key.Matches k q → ZeroTail k → k ∈ t) ∧ t.card ≤ r + 1 := by
    intro q hq
    obtain ⟨t, ht, htc⟩ := matches_card q
    exact ⟨t, ht, htc.trans (by have := ((hQ q).mp hq).2.2.2; omega)⟩
  choose! S hS1 hS2 using hS
  refine ⟨Q.biUnion S, fun k q hq h1 h2 h3 hm hz => ?_, ?_⟩
  · have hqQ : q ∈ Q := (hQ q).mpr ⟨hq, h1, h2, h3⟩
    exact Finset.mem_biUnion.mpr ⟨q, hqQ, hS1 q hqQ k hm hz⟩
  · have hQc : Q.card ≤ B := by
      have hinj : Set.InjOn List.length (Q : Set Key) := by
        intro a ha b hb hab
        have ha' := ((hQ a).mp ha).1
        have hb' := ((hQ b).mp hb).1
        rcases List.prefix_of_prefix_length_le ha' hb' hab.le with hab'
        exact hab'.eq_of_length hab
      rw [← Finset.card_image_of_injOn hinj]
      calc (Q.image List.length).card ≤ (Finset.Icc 1 B).card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
            have := (hQ q).mp hq
            exact Finset.mem_Icc.mpr ⟨this.2.1, this.2.2.1⟩
        _ = B := by simp
    calc (Q.biUnion S).card ≤ ∑ q ∈ Q, (S q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, (r + 1) := Finset.sum_le_sum hS2
      _ = Q.card * (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B * (r + 1) := Nat.mul_le_mul_right _ hQc

/-- **The keys with no position but `0` after a position `0` that match `f` with at most `r`
positions are at most `r + 1`.** -/
theorem size_keys_card (f : Key) (r : Nat) :
    ∃ s : Finset Key, (∀ κ, Key.Matches κ f → ZeroTail κ → posCount κ ≤ r → κ ∈ s) ∧
      s.card ≤ r + 1 := by
  by_cases hf : posCount f ≤ r
  · obtain ⟨s, hs, hsc⟩ := matches_card f
    exact ⟨s, fun κ hm hz _ => hs κ hm hz, hsc.trans (by omega)⟩
  · refine ⟨∅, fun κ hm _ hp => ?_, by simp⟩
    rw [posCount_matches hm] at hp
    exact absurd hp hf

/-! ## The request's units -/

/-- A value of a shape names a unit at a site with a size. -/
theorem shape_names_site {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape c d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    ∃ dd D e, c.evidence.site f.1 = some dd ∧ c.prog.definitions[dd]? = some D ∧
      D.size f.2.1 f.2.2.1 = some e := by
  induction h with
  | amount _ _ hu _ =>
    cases hf with
    | amount hf =>
      obtain ⟨dd, e, hs, hb, -⟩ := hu f hf
      obtain ⟨D, hD, he⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨dd, D, e, hs, hD, he⟩
  | range _ _ iha ihb =>
    cases hf with
    | rangeLo h => exact iha h
    | rangeHi h => exact ihb h
  | list _ _ ih =>
    cases hf with
    | item hx h => exact ih _ hx h
  | boolean => cases hf
  | number => cases hf
  | text => cases hf
  | ratio => cases hf
  | rowsInst => cases hf
  | rowsRow => cases hf

/-- A value of a shape that names a unit is of an amount type. -/
theorem shape_names_amount {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape c d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) : (Hnf.amountDim T).isSome := by
  induction h with
  | amount => rfl
  | @range r a b _ _ iha ihb =>
    have hr : (Hnf.amountDim (.elem r.elem)).isSome := by
      cases hf with
      | rangeLo h => exact iha h
      | rangeHi h => exact ihb h
    cases r with
    | number => simp [RangeOf.elem, Hnf.amountDim, Hnf.amountElemDim] at hr
    | measure m =>
      cases m with
      | dimension dim => rfl
      | _ => simp [RangeOf.elem, Hnf.amountDim, Hnf.amountElemDim] at hr
  | @list e items _ _ ih =>
    cases hf with
    | item hx h => exact ih _ hx h
  | boolean => cases hf
  | number => cases hf
  | text => cases hf
  | ratio => cases hf
  | rowsInst => cases hf
  | rowsRow => cases hf

/-- A factor of the request at a site with a size. -/
def GoodFactor (w : World) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ dd D e, w.ctx.evidence.site f.1 = some dd ∧ w.ctx.prog.definitions[dd]? = some D ∧
    D.size f.2.1 f.2.2.1 = some e

theorem UnitKeyReq.good {π : Place} {f : Key × Nat × Nat × Int} (h : UnitKeyReq w π f) :
    GoodFactor w f := by
  obtain ⟨Φ, l, fb, D, m, rv, -, -, -, -, -, hsh, hf, -⟩ := h
  exact shape_names_site hsh hf

/-- **A unit the request names to a `given` makes the program one with an amount `given`.** -/
theorem UnitKeyReq.amountGiven {π : Place} {f : Key × Nat × Nat × Int} (h : UnitKeyReq w π f) :
    AmountGiven w.ctx.prog := by
  obtain ⟨Φ, l, fb, D, m, rv, -, -, hD, hm, hmx, hsh, hf, -⟩ := h
  obtain ⟨dd, D', e, -, hD', he⟩ := shape_names_site hsh hf
  refine ⟨?_, D, List.mem_of_getElem? hD, m, List.mem_of_find?_eq_some hm, ?_, ?_⟩
  · have h1 := size_tables he
    have h2 : (D'.tables.map (·.rows.length)).sum ≤ U w.ctx.prog :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hD'))
    omega
  · rw [hmx]
    trivial
  · exact shape_names_amount hsh hf

/-! ## The places per factor -/

/-- The row of the size of a unit: what the record of the size reads. -/
def SizeRow (w : World) (τ σ : Place) : Prop :=
  ∃ (Φ : Frame) (m u : Nat) (D : Definition) (e : Expr), τ = ⟨Φ, .sizeOf m u⟩ ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.size m u = some e ∧ σ = ⟨Φ, e⟩

theorem sizeRow_unique {τ σ σ' : Place} (h : SizeRow w τ σ) (h' : SizeRow w τ σ') : σ = σ' := by
  obtain ⟨Φ, m, u, D, e, rfl, hD, he, rfl⟩ := h
  obtain ⟨Φ', m', u', D', e', h1, hD', he', rfl⟩ := h'
  simp only [Place.mk.injEq, Expr.sizeOf.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  rw [hD] at hD'
  cases hD'
  rw [he] at he'
  cases he'
  rfl

/-- The row and length bounds at every reached prefix, including the final size. -/
theorem factor_prefix (E : Env w A L) (hI2 : ReqPos w.ctx.req) {N : Nat} (hN : w.rowLimit ≤ N)
    {f : Key × Nat × Nat × Int} (hg : GoodFactor w f) {κ i rs q}
    (hi : AInstanceAt w κ i rs) (hs : Sited w κ) (hq : q <+: f.1) (hm : Key.Matches κ q) :
    posCount κ ≤ rhoU w.ctx.prog A N ∧ κ.length ≤ Kd w.ctx.prog (rhoU w.ctx.prog A N) ∧
      ZeroTail κ := by
  set P := w.ctx.prog
  set r := rhoU P A N
  obtain ⟨dd, D, e, hsite, hD, he⟩ := hg
  have hann := E.ann
  have hpk : Key.rows κ = posCount κ := rows_eq_posCount _ le_rfl (aInst_rowPos hi)
  have hgi := (chain_good E hi hs).1
  have hrl : Key.rows κ ≤ w.rowLimit := by
    rw [← aInst_path hi]
    cases hgi with
    | mk hr _ => exact hr
  have hSite : Site P (Evidence.ofPlan P A) f.1 dd := by
    have := (Ctx.sitesRight w.ctx _ _).mp hsite
    unfold Ctx.evidence at this
    rwa [hann] at this
  have hpf : Key.rows f.1 = posCount f.1 := rows_eq_posCount _ le_rfl (site_rowPos hSite)
  have hpq : posCount q ≤ posCount f.1 := by
    obtain ⟨t, ht⟩ := hq
    rw [← ht, posCount_append]
    omega
  have hrho := site_rho (N := N) E.shaped E.scope hSite
  have hU := rho_le_rhoU (A := A) (N := N) hD (size_tables he)
  have hp : posCount κ ≤ r := by
    have := posCount_matches hm
    have : min N (Key.rows f.1) ≤ r := le_trans hrho hU
    omega
  refine ⟨hp, ?_, aInst_zeroTail E (fun _ _ h => h) hI2 hi hs⟩
  have h1 := QueryDepthW.Rank.finC_inv E.shaped E.scope hann hi
  have h2 := kd_mono P (show Key.rows κ ≤ r by omega)
  unfold Kd at h2 ⊢
  nlinarith

/-- **The places on the reads of a factor at a site with a size, and the rows their records read,
are at most `2 * (r + 1) * (Kd r + 2)`** for `r = rhoU`. -/
theorem factor_places (E : Env w A L) (hI2 : ReqPos w.ctx.req) {N : Nat} (hN : w.rowLimit ≤ N)
    (f : Key × Nat × Nat × Int) :
    ∃ t : Finset Place, (GoodFactor w f → ∀ σ, (SupPlace w f σ ∨ ∃ τ, SupPlace w f τ ∧
        SizeRow w τ σ) → σ ∈ t) ∧
      t.card ≤ 2 * ((Kd w.ctx.prog (rhoU w.ctx.prog A N) + 1) * (rhoU w.ctx.prog A N + 1) +
        (rhoU w.ctx.prog A N + 1)) := by
  set P := w.ctx.prog
  set r := rhoU P A N
  by_cases hg : GoodFactor w f
  swap
  · exact ⟨∅, fun h => absurd h hg, by simp⟩
  have hrow : ∀ {κ i rs q}, AInstanceAt w κ i rs → Sited w κ → q <+: f.1 → Key.Matches κ q →
      posCount κ ≤ r ∧ κ.length ≤ Kd P r ∧ ZeroTail κ :=
    fun hi hs hq hm => factor_prefix E hI2 hN hg hi hs hq hm
  -- the keys
  obtain ⟨Kw, hKw, hKwc⟩ := keys_card_le f.1 (Kd P r + 1) r
  obtain ⟨Ks, hKs, hKsc⟩ := size_keys_card f.1 r
  obtain ⟨T1, hT1, hT1c⟩ := card_functional Kw (KeyPlace w) (fun _ _ _ h h' => keyPlace_unique E h h')
  obtain ⟨T2, hT2, hT2c⟩ := card_functional Ks (SizeAt w f) (fun _ _ _ h h' => sizeAt_unique E h h')
  obtain ⟨T3, hT3, hT3c⟩ := card_functional (T1 ∪ T2) (SizeRow w)
    (fun _ _ _ h h' => sizeRow_unique h h')
  have hsp : ∀ σ, SupPlace w f σ → σ ∈ T1 ∪ T2 := by
    intro σ hσ
    rcases hσ with ⟨k, q, hq, hm, hk⟩ | ⟨κ, hm, hz⟩
    · refine Finset.mem_union_left _ (hT1 σ ⟨k, hKw k q hq ?_ ?_ ?_ hm ?_, hk⟩)
      · rcases hk with ⟨κ, i, rs, n, l, e, rfl, -⟩ | ⟨κ, i, rs, l, D, m, rfl, -⟩ <;>
          (rw [← hm.length_eq]; simp)
      · rcases hk with ⟨κ, i, rs, n, l, e, rfl, hi, hs, -⟩ | ⟨κ, i, rs, l, D, m, rfl, hi, hs, -⟩
        · obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
          have := (hrow hi hs ((List.prefix_append a' b').trans hq) ha).2.1
          rw [← hm.length_eq]
          simp
          omega
        · obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
          have := (hrow hi hs ((List.prefix_append a' b').trans hq) ha).2.1
          rw [← hm.length_eq]
          simp
          omega
      · rw [← posCount_matches hm]
        rcases hk with ⟨κ, i, rs, n, l, e, rfl, hi, hs, -⟩ | ⟨κ, i, rs, l, D, m, rfl, hi, hs, -⟩
        · obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
          have := (hrow hi hs ((List.prefix_append a' b').trans hq) ha).1
          rw [posCount_append]
          simp [posCount]
          omega
        · obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
          have := (hrow hi hs ((List.prefix_append a' b').trans hq) ha).1
          rw [posCount_append]
          simp [posCount]
          omega
      · rcases hk with ⟨κ, i, rs, n, l, e, rfl, hi, hs, -⟩ | ⟨κ, i, rs, l, D, m, rfl, hi, hs, -⟩
        · obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
          exact zeroTail_snoc (hrow hi hs ((List.prefix_append a' b').trans hq) ha).2.2
            (fun j h => by cases h)
        · obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
          exact zeroTail_snoc (hrow hi hs ((List.prefix_append a' b').trans hq) ha).2.2
            (fun j h => by cases h)
    · obtain ⟨i, rs, hi, hs, hσe⟩ := hz
      have hb := hrow hi hs (List.prefix_refl _) hm
      exact Finset.mem_union_right _ (hT2 σ ⟨κ, hKs κ hm hb.2.2 hb.1, i, rs, hi, hs, hσe⟩)
  refine ⟨T1 ∪ T2 ∪ T3, fun _ σ hσ => ?_, ?_⟩
  · rcases hσ with h | ⟨τ, hτ, hr⟩
    · exact Finset.mem_union_left _ (hsp σ h)
    · exact Finset.mem_union_right _ (hT3 σ ⟨τ, hsp τ hτ, hr⟩)
  · have h12 : (T1 ∪ T2).card ≤ (Kd P r + 1) * (r + 1) + (r + 1) :=
      (Finset.card_union_le _ _).trans (by omega)
    calc (T1 ∪ T2 ∪ T3).card ≤ (T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
      _ ≤ _ := by omega

/-! ## The count -/

/-- **What the records of the places on the reads of the supplied amounts hold, in the run**: every
read or family of the record of such a place is the place itself or the row of a size (the Rust:
the list of rows of a `given` and an application read nothing, the size of a unit reads its row;
their families are the place itself). A premise on the run's records `rec`: `ARec.Rep` gives the
reads (`MayReadOwn`), not the families. -/
def SupRecs (w : World) (rec : Place → ARec → Prop) : Prop :=
  ∀ τ a, SupWalk w τ → rec τ a → ∀ σ ∈ a.reads ++ a.families, σ = τ ∨ SizeRow w τ σ

/-- A place on the reads of a supplied amount is a place at a key of its factor. -/
theorem supWalk_place (E : Env w A L) {σ : Place} (h : SupWalk w σ) :
    ∃ f, ReqFactor w.ctx f ∧ GoodFactor w f ∧ SupPlace w f σ := by
  obtain ⟨π, f, hf, hs⟩ := h
  obtain ⟨dd, D, e, hsite, -, -⟩ := hf.good
  refine ⟨f, hf.reqFactor, hf.good, ?_⟩
  rcases hs with hw | ⟨rs, hu, hσ⟩
  · exact walk_supPlace hsite (fun _ h => h) E hw
  · exact unitReads_supPlace E hsite hu hσ

theorem supWalk_amountGiven {σ : Place} (h : SupWalk w σ) : AmountGiven w.ctx.prog := by
  obtain ⟨π, f, hf, -⟩ := h
  exact hf.amountGiven

/-- **`sup` of `PlaceCounts`: the other places on the reads of the supplied amounts are at most
`3 * Rreq`**, for a request of at most `2^40` cells (`Ctx.RequestRepresentable`) whose keys have no
position `0` (`Ctx.Intake`, `ReqPos`), rows at most `N`, and the run's records `SupRecs`. -/
theorem sup_count {k : RunKind} {ch : Key → Key} {π₀ : Place} {rec : Place → ARec → Prop}
    (E : Env w A L) (hrep : w.ctx.RequestRepresentable) (hI2 : ReqPos w.ctx.req) {N : Nat}
    (hN : w.rowLimit ≤ N) (hrec : SupRecs w rec) :
    FinLe (KSup k w ch π₀ rec) (3 * Rreq w.ctx.prog A N) := by
  set P := w.ctx.prog
  set r := rhoU P A N
  have hcov : ∀ σ ∈ KSup k w ch π₀ rec, ∃ f, ReqFactor w.ctx f ∧ GoodFactor w f ∧
      (SupPlace w f σ ∨ ∃ τ, SupPlace w f τ ∧ SizeRow w τ σ) := by
    intro σ hσ
    obtain ⟨-, -, hs⟩ := hσ
    rcases hs with h | ⟨τ, a, -, hτ, ha, hσ⟩
    · obtain ⟨f, h1, h2, h3⟩ := supWalk_place E h
      exact ⟨f, h1, h2, Or.inl h3⟩
    · obtain ⟨f, h1, h2, h3⟩ := supWalk_place E hτ
      rcases hrec τ a hτ ha σ hσ with rfl | hr
      · exact ⟨f, h1, h2, Or.inl h3⟩
      · exact ⟨f, h1, h2, Or.inr ⟨τ, h3, hr⟩⟩
  by_cases hA : AmountGiven P
  swap
  · refine ⟨∅, fun σ hσ => ?_, by simp⟩
    obtain ⟨-, -, hs⟩ := hσ
    rcases hs with h | ⟨τ, a, -, hτ, -, -⟩
    · exact absurd (supWalk_amountGiven h) hA
    · exact absurd (supWalk_amountGiven hτ) hA
  obtain ⟨F, hF, hFc⟩ := reqFactors_le hrep
  have hfp := fun f => factor_places E hI2 hN f
  choose T hT hTc using hfp
  refine ⟨F.biUnion T, fun σ hσ => ?_, ?_⟩
  · obtain ⟨f, h1, h2, h3⟩ := hcov σ hσ
    exact Finset.mem_biUnion.mpr ⟨f, hF f h1, hT f h2 σ h3⟩
  · have hD1 : 1 ≤ Kd P r := by
      obtain ⟨-, D, hD, -⟩ := hA
      have : 1 ≤ P.definitions.length := List.length_pos_of_mem hD
      unfold Kd
      nlinarith
    have hRreq : Rreq P A N = factors * ((r + 2) * (Kd P r + 1)) := by
      unfold Rreq
      simp only [hA, ↓reduceIte, r]
    rw [hRreq]
    calc (F.biUnion T).card ≤ ∑ f ∈ F, (T f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ F, 2 * ((Kd P r + 1) * (r + 1) + (r + 1)) := Finset.sum_le_sum fun f _ => hTc f
      _ = F.card * (2 * ((Kd P r + 1) * (r + 1) + (r + 1))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ factors * (2 * ((Kd P r + 1) * (r + 1) + (r + 1))) := Nat.mul_le_mul_right _ hFc
      _ ≤ 3 * (factors * ((r + 2) * (Kd P r + 1))) := by
          have : 2 * ((Kd P r + 1) * (r + 1) + (r + 1)) ≤ 3 * ((r + 2) * (Kd P r + 1)) := by
            nlinarith
          nlinarith

end Lemma.Link.RoomCount
