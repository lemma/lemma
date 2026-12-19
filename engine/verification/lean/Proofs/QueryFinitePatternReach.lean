module
public import Proofs.QueryFinitePatternBase

/-! The patterns of `reach` and `known`: the keys through at most `N` rows that the keys a place
consults match are the keys that finitely many keys of the world match. The key of its `given` is
one; the row keys of values that the request supplies are finitely many; and the row keys of values
that a request that widens it may supply at a key it does not supply are, with their positions
forgotten, beginnings of sites through at most `N` rows, and each of them stands for every key with
the same parts (`finP_rowKey_move`). A value may name a unit at a path through any number of rows
(a list of rows is a list of rows of its own definition), so the keys through any number of rows are
not those that finitely many keys match. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryFinitePattern

/-- The keys that a key the place `ρ` consults matches. -/
def finPCons (c : Ctx) (ρ : Place) (k : Key) : Prop :=
  ∃ κ, c.Consults ρ κ ∧ Key.Matches κ k

/-- A union over finitely many places of sets of keys that finitely many keys match is one. -/
theorem finP_union {α : Type} {R : Set α} (hR : R.Finite) {Q : α → Key → Prop}
    (h : ∀ ρ, ∃ P : Finset Key, ∀ k, Q ρ k ↔ ∃ p ∈ P, Key.Matches p k) :
    ∃ P : Finset Key, ∀ k, (∃ ρ ∈ R, Q ρ k) ↔ ∃ p ∈ P, Key.Matches p k := by
  choose F hF using h
  refine ⟨hR.toFinset.biUnion F, fun k => ?_⟩
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨ρ, hρ, hq⟩
    obtain ⟨p, hp, hm⟩ := (hF ρ k).mp hq
    exact ⟨p, ⟨ρ, hρ, hp⟩, hm⟩
  · rintro ⟨p, ⟨ρ, hρ, hp⟩, hm⟩
    exact ⟨ρ, hρ, (hF ρ k).mpr ⟨p, hp, hm⟩⟩

theorem finP_zero_zero (k : Key) : finPZero (finPZero k) = finPZero k := by
  unfold finPZero
  rw [List.map_map]
  exact List.map_congr_left fun s _ => by cases s <;> rfl

/-- An accepted request widens itself. -/
theorem finP_widens_refl {c : Ctx} {A : Annotations} (hS : Setup c A) :
    Widens c c :=
  ⟨⟨rfl, rfl, rfl, fun _ _ h => h, fun _ h h' => absurd h h'⟩, hS.intake.legal⟩

/-- A request that widens `c` with the value at a key that `c` does not supply replaced by another
widens `c`. -/
theorem finP_widens_set {c c' : Ctx} (hW : Widens c c') {K : Key} (hK : c.req K = none)
    (hK' : c'.req K ≠ none) (rv' : ReqVal) :
    Widens c { c' with req := fun x => if x = K then some rv' else c'.req x } := by
  obtain ⟨⟨hp, hδ, ha, hreq, hnew⟩, hkey⟩ := hW
  refine ⟨⟨hp, hδ, ha, ?_, ?_⟩, ?_⟩
  · intro x v hx
    have hxK : x ≠ K := by rintro rfl; rw [hK] at hx; cases hx
    simp only [hxK, ↓reduceIte]
    exact hreq x v hx
  · intro x hx hx''
    by_cases hxK : x = K
    · subst hxK; exact hnew x hx hK'
    · exact hnew x hx (by simpa [hxK] using hx'')
  · intro x hx''
    show c'.evidence.KeyOf c'.prog x
    by_cases hxK : x = K
    · subst hxK; exact hkey x hK'
    · exact hkey x (by simpa [hxK] using hx'')

/-- A row key of a value of the shape of a member is a beginning of a site with no position `0`. -/
theorem finP_rowKey_prefix {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} {κ : Key}
    (hS : Shape c d l T rv) (h : ReqVal.RowKey rv κ) :
    ∃ x dd q l', Site c.prog c.evidence x dd ∧ κ <+: x ∧ κ = q ++ [.label l'] ∧
      Segment.position 0 ∉ κ := by
  obtain ⟨x, dd, q, l', j, rest, hs, hx, hκ⟩ := finP_rowKey_site h hS
  have hsite := (Ctx.sitesRight c x dd).mp hs
  have hpre : κ <+: x := ⟨[.position j] ++ rest, by rw [hx, hκ]; simp⟩
  exact ⟨x, dd, q, l', hsite, hpre, hκ, fun h0 => (QuerySimBasic.site_label hsite).1
    (hpre.subset h0)⟩

/-- A key has as many rows as a key that matches it. -/
theorem finP_matches_rows {p k : Key} (h : Key.Matches p k) : Key.rows k = Key.rows p := by
  rw [← finP_rows_zero k, (finP_matches h).1, finP_rows_zero]

/-- The keys through at most `N` rows that the keys a place consults match are those that finitely
many keys match. -/
theorem finP_place_pattern {c : Ctx} {A : Annotations} (hS : Setup c A) (N : Nat)
    (ρ : Place) : ∃ P : Finset Key, ∀ k, (finPCons c ρ k ∧ Key.rows k ≤ N) ↔
      ∃ p ∈ P, Key.Matches p k := by
  have hsc : Scoped c.prog A := hS.planned.hscope
  have hann : c.ann = A := hS.ann
  -- the key of the `given`
  let F : Set Key := {κ | ∃ Φ l fb, ρ = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    κ = Φ.keyOf l ∧ Key.rows κ ≤ N}
  -- the row keys of a value that the request supplies
  let B : Set Key := {κ | ∃ Φ l fb K rv D m, ρ = ⟨Φ, .given l fb⟩ ∧
    Φ.instance.argument l = none ∧ Key.Matches (Φ.keyOf l) K ∧ c.req K = some rv ∧
    c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    Shape c Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ ∧ Key.rows κ ≤ N}
  -- the row keys of a value that a request that widens it may supply where it supplies none
  let O : Set Key := {κ | ∃ Φ l fb c' K rv D m, ρ = ⟨Φ, .given l fb⟩ ∧
    Φ.instance.argument l = none ∧ Widens c c' ∧ Key.Matches (Φ.keyOf l) K ∧ c.req K = none ∧
    c'.req K = some rv ∧ c.prog.definitions[Φ.instance.definition]? = some D ∧
    D.member l = some m ∧ Shape c' Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ ∧
    Key.rows κ ≤ N}
  have hF : F.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro κ ⟨Φ, l, fb, rfl, -, rfl, -⟩ κ' ⟨Φ', l', fb', h, -, rfl, -⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rfl
  have hB : B.Finite := by
    let G : Key → Set Key := fun K => {κ | ∃ rv, c.req K = some rv ∧ κ ∈ finPRowKeys rv}
    have hG : ∀ K, (G K).Finite := by
      intro K
      cases hK : c.req K with
      | none =>
        refine Set.finite_empty.subset ?_
        rintro κ ⟨rv, h, -⟩
        rw [hK] at h; cases h
      | some rv =>
        refine (finPRowKeys rv).finite_toSet.subset ?_
        rintro κ ⟨rv', h, hm⟩
        rw [hK] at h; cases h
        exact hm
    refine (hS.intake.finite.biUnion fun K _ => hG K).subset ?_
    rintro κ ⟨Φ, l, fb, K, rv, D, m, -, -, -, hK, -, -, -, hr, -⟩
    exact Set.mem_biUnion (x := K) (show c.req K ≠ none by rw [hK]; simp)
      ⟨rv, hK, finP_rowKey_mem hr⟩
  have hO : (finPZero '' O).Finite := by
    refine (finP_zero_sites_finite hS.planned.hshaped hsc hann N).subset ?_
    rintro z ⟨κ, ⟨Φ, l, fb, c', K, rv, D, m, -, -, hW, -, -, -, -, -, hsh, hr, hN⟩, rfl⟩
    have hsh' : Shape c Φ.instance.definition l m.ty rv :=
      finP_shape_congr hW.1.1 hW.1.2.2.1 hsh
    obtain ⟨x, dd, -, -, hs, hpre, -, -⟩ := finP_rowKey_prefix hsh' hr
    exact ⟨x, dd, κ, hs, hpre, hN, rfl⟩
  refine ⟨hF.toFinset ∪ hB.toFinset ∪ hO.toFinset, fun k => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨κ, ⟨Φ, l, fb, hρ, harg, hκ⟩, hm⟩, hkN⟩
    have hN : Key.rows κ ≤ N := by rw [← finP_matches_rows hm]; exact hkN
    rcases hκ with hκ | ⟨c', K, rv, D, m, hW, hKm, hrv, hD, hmm, hsh, hr⟩
    · exact ⟨κ, Or.inl (Or.inl ⟨Φ, l, fb, hρ, harg, hκ, hN⟩), hm⟩
    · cases hK : c.req K with
      | some rv0 =>
        have h1 := hW.1.2.2.2.1 K rv0 hK
        rw [hrv] at h1
        cases h1
        have hsh' : Shape c Φ.instance.definition l m.ty rv :=
          finP_shape_congr hW.1.1 hW.1.2.2.1 hsh
        exact ⟨κ, Or.inl (Or.inr ⟨Φ, l, fb, K, rv, D, m, hρ, harg, hKm, hK, hD, hmm, hsh', hr,
          hN⟩), hm⟩
      | none =>
        have hsh' : Shape c Φ.instance.definition l m.ty rv :=
          finP_shape_congr hW.1.1 hW.1.2.2.1 hsh
        obtain ⟨-, -, -, -, -, -, -, h0⟩ := finP_rowKey_prefix hsh' hr
        have hk : k = κ := Key.eq_of_matches h0 hm
        subst hk
        exact ⟨finPZero k, Or.inr ⟨k, ⟨Φ, l, fb, c', K, rv, D, m, hρ, harg, hW, hKm, hK, hrv, hD,
          hmm, hsh, hr, hN⟩, rfl⟩, finP_matches_zero h0⟩
  · rintro ⟨p, (hp | hp) | ⟨κ0, hκ0, rfl⟩, hm⟩
    · obtain ⟨Φ, l, fb, hρ, harg, rfl, hN⟩ := hp
      exact ⟨⟨_, ⟨Φ, l, fb, hρ, harg, Or.inl rfl⟩, hm⟩, by rw [finP_matches_rows hm]; exact hN⟩
    · obtain ⟨Φ, l, fb, K, rv, D, m, hρ, harg, hKm, hK, hD, hmm, hsh, hr, hN⟩ := hp
      exact ⟨⟨p, ⟨Φ, l, fb, hρ, harg, Or.inr ⟨c, K, rv, D, m, finP_widens_refl hS, hKm, hK, hD,
        hmm, hsh, hr⟩⟩, hm⟩, by rw [finP_matches_rows hm]; exact hN⟩
    · obtain ⟨Φ, l, fb, c', K, rv, D, m, hρ, harg, hW, hKm, hK, hrv, hD, hmm, hsh, hr, hN⟩ := hκ0
      have hsh' : Shape c Φ.instance.definition l m.ty rv :=
        finP_shape_congr hW.1.1 hW.1.2.2.1 hsh
      obtain ⟨-, -, q, l', -, -, hκq, h0⟩ := finP_rowKey_prefix hsh' hr
      obtain ⟨hzk, h0k⟩ := finP_matches hm
      rw [finP_zero_zero, hκq, finP_zero_append] at hzk
      obtain ⟨q', l₂, rfl, hq', hl₂⟩ := List.map_eq_append_iff.mp hzk
      obtain ⟨s, rfl, hs⟩ := finP_map_one hl₂
      have hs' : s = .label l' := finPZ_label hs
      subst hs'
      have h0q : Segment.position 0 ∉ q := fun h => h0 (by rw [hκq]; exact List.mem_append_left _ h)
      have h0q' : Segment.position 0 ∉ q' := fun h => h0k (List.mem_append_left _ h)
      obtain ⟨rv', hsh'', hr'⟩ := finP_rowKey_move (c := c') hq'.symm h0q h0q' hr hκq hsh
      have hrows : Key.rows (q' ++ [.label l']) ≤ N := by
        have h1 : finPZero (q' ++ [.label l']) = finPZero κ0 := by
          rw [hκq, finP_zero_append, finP_zero_append, ← hq']
          rfl
        rw [← finP_rows_zero, h1, finP_rows_zero]
        exact hN
      refine ⟨⟨q' ++ [.label l'], ⟨Φ, l, fb, hρ, harg, Or.inr ⟨_, K, rv', D, m,
        finP_widens_set hW hK (by rw [hrv]; simp) rv', hKm, by simp, hD, hmm,
        finP_shape_congr (c := { c' with req := fun x => if x = K then some rv' else c'.req x })
          (c' := c') rfl rfl hsh'', hr'⟩⟩, finP_matches_self h0k⟩, hrows⟩

/-- **The pattern of `reach`**: when the answer for `π` reaches finitely many places, the keys of
its reach through at most `N` rows are those that finitely many keys of the world match. -/
theorem fin_reach_pattern {c : Ctx} {A : Annotations} (hS : Setup c A) {π : Place}
    (hR : {ρ | Reaches (c.widening A) π ρ}.Finite) (N : Nat) :
    ∃ P : Finset Key, ∀ k, (Reach c A π k ∧ Key.rows k ≤ N) ↔ ∃ p ∈ P, Key.Matches p k := by
  obtain ⟨P, hP⟩ := finP_union hR (Q := fun ρ k => finPCons c ρ k ∧ Key.rows k ≤ N)
    (finP_place_pattern hS N)
  refine ⟨P, fun k => ?_⟩
  rw [← hP k]
  constructor
  · rintro ⟨⟨ρ, κ, hr, hc, hm⟩, hN⟩
    exact ⟨ρ, hr, ⟨κ, hc, hm⟩, hN⟩
  · rintro ⟨ρ, hr, ⟨κ, hc, hm⟩, hN⟩
    exact ⟨⟨ρ, κ, hr, hc, hm⟩, hN⟩

/-- A key of a member with a fallback stays one when its positions change. -/
theorem finP_fallback_move {c : Ctx} {p k k0 : Key} (hm : Key.Matches p k) (hm0 : Key.Matches p k0)
    (hf : c.evidence.KeyOfFallback c.prog k0) : c.evidence.KeyOfFallback c.prog k := by
  obtain ⟨hz, h0⟩ := finP_matches hm
  obtain ⟨hz0, h00⟩ := finP_matches hm0
  obtain ⟨p0, l, d, D, m, e, rfl, hs, hD, hm', he⟩ := hf
  rw [← hz0, finP_zero_append] at hz
  obtain ⟨p1, l₂, rfl, hp1, hl₂⟩ := List.map_eq_append_iff.mp hz
  obtain ⟨s, rfl, hs'⟩ := finP_map_one hl₂
  have : s = .label l := finPZ_label hs'
  subst this
  have hse : c.evidence.site p1 = c.evidence.site p0 := by
    refine finP_site_eq c hp1 ?_
    constructor
    · intro h; exact absurd (List.mem_append_left _ h) h0
    · intro h; exact absurd (List.mem_append_left _ h) h00
  exact ⟨p1, l, d, D, m, e, rfl, by rw [hse]; exact hs, hD, hm', he⟩

/-- **The pattern of `known`**: when the answer for `π` reaches finitely many places, the keys of
`known` through at most `N` rows are those that finitely many keys of the world match: the keys of
the reach of members with a fallback, and the keys of the reach that the request supplies. -/
theorem fin_known_pattern {c : Ctx} {A : Annotations} (hS : Setup c A) {π : Place}
    (hR : {ρ | Reaches (c.widening A) π ρ}.Finite) (N : Nat) :
    ∃ P : Finset Key, ∀ k, (Known c A π k ∧ Key.rows k ≤ N) ↔ ∃ p ∈ P, Key.Matches p k := by
  obtain ⟨PR, hPR⟩ := fin_reach_pattern hS hR N
  have hSup : {k | (Reach c A π k ∧ Key.rows k ≤ N) ∧ c.req k ≠ none}.Finite :=
    hS.intake.finite.subset fun k hk => hk.2
  have hI := hS.intake
  refine ⟨PR.filter (fun p => ∃ k0, Key.Matches p k0 ∧ c.evidence.KeyOfFallback c.prog k0) ∪
    hSup.toFinset, fun k => ?_⟩
  simp only [Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hr, hv⟩, hN⟩
    have hr := And.intro hr hN
    rcases hv with hv | hv
    · exact ⟨k, Or.inr ⟨hr, hv⟩, finP_matches_self (QuerySimGiven.no_zero_of_req hI hv)⟩
    · obtain ⟨p, hp, hm⟩ := (hPR k).mp hr
      exact ⟨p, Or.inl ⟨hp, k, hm, hv⟩, hm⟩
  · rintro ⟨p, (⟨hp, k0, hm0, hf⟩ | ⟨hr, hv⟩), hm⟩
    · have h := (hPR k).mpr ⟨p, hp, hm⟩
      exact ⟨⟨h.1, Or.inr (finP_fallback_move hm hm0 hf)⟩, h.2⟩
    · have hk : k = p := Key.eq_of_matches (QuerySimGiven.no_zero_of_req hI hv) hm
      subst hk
      exact ⟨⟨hr.1, Or.inl hv⟩, hr.2⟩

end QueryFinitePattern

end Lemma.Ir
