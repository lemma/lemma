module
public import Proofs.QueryTheorems
public import Proofs.QueryIrrelevance
public import Proofs.QueryFinitePatternReach

/-! Query at the empty request. A widening can supply a reached key which was never
pending. A fallback override need not even preserve reach. For arbitrary requests we
also identify the least accepted request from which each one is an extension. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryTheorems QueryIrrelevance

/-- Keep the program, precision and annotations and supply nothing. -/
def Ctx.empty (c : Ctx) : Ctx := { c with req := fun _ => none }

namespace EmptyQuery

variable {c b : Ctx} {A : Annotations} {π : Place} {k : Key}

theorem setup (hp : Planned c.prog A) (ha : c.ann = A) : Setup c.empty A :=
  ⟨hp, ha, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
    Set.finite_empty.subset fun _ h => absurd rfl h⟩

theorem disjoint (h : c.evidence.KeyOfNoFallback c.prog k) :
    ¬ c.evidence.KeyOfFallback c.prog k := by
  obtain ⟨p, l, d, D, m, rfl, hs, hd, hm, he⟩ := h
  rintro ⟨p', l', d', D', m', x, hk, hs', hd', hm', he'⟩
  obtain ⟨rfl, hl⟩ := List.append_inj' hk rfl
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  rw [hs] at hs'
  cases hs'
  rw [hd] at hd'
  cases hd'
  rw [hm] at hm'
  cases hm'
  rw [he] at he'
  cases he'

/-- The two possibilities for a supplied key, using the planned label of its given. -/
theorem noFallback (hS : Setup c A) (hk : c.req k ≠ none)
    (hf : ¬ c.evidence.KeyOfFallback c.prog k) : c.evidence.KeyOfNoFallback c.prog k := by
  have hn : NK c k := by
    by_contra hn
    exact hf (keyOfFallback_of_keyOf hS (hS.intake.legal k hk) hn)
  obtain ⟨p, l, d, D, m, he, hs, hd, hm, hx, -⟩ := hn
  exact ⟨p, l, d, D, m, he, hs, hd, hm, hx⟩

/-- For an accepted request, exactly the fallback overrides obstruct widening from empty. -/
theorem widens_iff (hS : Setup c A) :
    Widens c.empty c ↔ ∀ k, c.evidence.KeyOfFallback c.prog k → c.req k = none := by
  constructor
  · intro h k hf
    by_contra hk
    exact disjoint (c := c) (h.1.2.2.2.2 k rfl hk) hf
  · exact fun h => ⟨⟨rfl, rfl, rfl, (fun _ _ he => nomatch he),
      fun k _ hk => noFallback (c := c) hS hk (fun hf => hk (h k hf))⟩, hS.intake.legal⟩

theorem demand_reach (hn : SourceDemand c A π k) : Reach c A π k := by
  obtain ⟨Φ, l, hp, ha, hm, -⟩ := hn
  exact ⟨_, _, hp.reaches, ⟨Φ, l, none, rfl, ha, Or.inl rfl⟩, hm⟩

/-- The known graph at empty filters reach by fallback. -/
theorem known_iff : Known c.empty A π k ↔
    Reach c.empty A π k ∧ c.evidence.KeyOfFallback c.prog k := by
  simp [Known, Ctx.HasValue, Ctx.empty, Ctx.evidence]

/-- A key that has a value has its rows on paths of sites. -/
theorem hasValue_rowsSited (hS : Setup c A) (h : c.HasValue k) : c.RowsSited k := by
  rcases h with h | h
  · exact (hS.intake.legal k h).rowsSited
  · exact h.rowsSited

/-- Semantic inclusion needs no entry hypothesis. At a fixed target, the keys newly
known are exactly the supplied keys still reached. Some were never needed. The reach
gains no key whose rows are on paths of sites (`Ctx.RowsSited`). -/
theorem bounds (hS : Setup c A) (hw : Widens c.empty c) (π : Place) (k : Key) :
    (SourceDemand c A π k → SourceDemand c.empty A π k) ∧
    (c.RowsSited k → Reach c A π k → Reach c.empty A π k) ∧
    (Known c A π k ↔ Reach c A π k ∧ (Known c.empty A π k ∨ c.req k ≠ none)) ∧
    (Known c A π k ∧ ¬ Known c.empty A π k ↔ Reach c A π k ∧ c.req k ≠ none) := by
  have h0 := setup hS.planned hS.ann
  have hr : c.RowsSited k → Reach c A π k → Reach c.empty A π k :=
    fun hks => reach_shrinks h0 hS hw.1 π k hks
  have hfs : c.evidence.KeyOfFallback c.prog k → c.RowsSited k := fun h => h.rowsSited
  refine ⟨demand_shrinks h0 hS hw.1 π k, hr, ?_, ?_⟩
  · rw [known_iff]
    change (Reach c A π k ∧ (c.req k ≠ none ∨ c.evidence.KeyOfFallback c.prog k)) ↔ _
    tauto
  · rw [known_iff]
    have hf := (widens_iff hS).mp hw k
    unfold Known Ctx.HasValue
    tauto

/-- The exact obstruction to using the two empty graphs as an upper bound, even for
extensions. The exceptional key must be supplied, reached and absent from empty needed. -/
theorem missed_iff (hS : Setup c A) (hw : Widens c.empty c) :
    ((SourceDemand c A π k ∨ Known c A π k) ∧
      ¬ (SourceDemand c.empty A π k ∨ Known c.empty A π k)) ↔
    Reach c A π k ∧ c.req k ≠ none ∧ ¬ SourceDemand c.empty A π k := by
  obtain ⟨hn, -, -, hk⟩ := bounds hS hw π k
  constructor
  · rintro ⟨hn' | hk', h⟩
    · exact absurd (Or.inl (hn hn')) h
    · obtain ⟨hr, hs⟩ := hk.mp ⟨hk', fun h' => h (.inr h')⟩
      exact ⟨hr, hs, fun h' => h (.inl h')⟩
  · rintro ⟨hr, hs, h⟩
    obtain ⟨hk', h0⟩ := hk.mpr ⟨hr, hs⟩
    exact ⟨.inr hk', not_or.mpr ⟨h, h0⟩⟩

/-- A concrete fallback key cannot be supplied by a widening of empty. Consequently
its given consults only that key, even for an amount whose override could name rows. -/
theorem fallback_consults {Φ : Frame} {l : Nat} {x : Expr}
    (ha : Φ.instance.argument l = none) (hz : Segment.position 0 ∉ Φ.instance.path)
    (hf : c.evidence.KeyOfFallback c.prog (Φ.keyOf l)) :
    c.empty.Consults ⟨Φ, .given l (some x)⟩ k ↔ k = Φ.keyOf l := by
  constructor
  · rintro ⟨Ψ, i, fb, he, -, hk⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases hk with h | ⟨τ, K, rv, D, m, hw, hm, hv, -⟩
    · exact h
    · obtain rfl := Key.eq_of_matches (Frame.keyOf_no_zero hz) hm
      exact absurd hf (disjoint (c := c) (hw.1.2.2.2.2 _ rfl (by simp [hv])))
  · exact fun h => ⟨Φ, l, some x, rfl, ha, .inl h⟩

theorem answer_reaches (hS : Setup c A) {es : List Entry}
    (ht : TotalLaw c es) {ρ : Place} (hr : Reached es π ρ) :
    Reaches (c.answerWorld) π ρ := by
  induction hr with
  | here => exact .here
  | read h hmem hb ih =>
    obtain ⟨e, he', eq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
    exact .read ih ((answer_sound hS ht i e hi).2 _ hb)

/-- Each actual read path has a representative in the widening world. The end frame
can differ, for instance at a concrete row represented by the unknown row. -/
theorem reads (hS : Setup c A) (hB : Setup b A) (he : Extends b c)
    {es : List Entry} (ht : TotalLaw c es)
    {ρ : Place} (hr : Reached es π ρ) :
    ∃ σ, PRel (b.widening A) ρ σ ∧ Reaches (b.widening A) π σ :=
  sim_reaches_answer hB hS he (answer_reaches hS ht hr) (PRel.refl _ π)

/-- A reached given with a shaped supplied value contributes every row key of its unit
paths. The earlier request can be empty or the least predecessor. -/
theorem supplied_row (hS : Setup c A) (hB : Setup b A) (he : Extends b c)
    {es : List Entry} (ht : TotalLaw c es)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    (hr : Reached es π ⟨Φ, .given l fb⟩) (ha : Φ.instance.argument l = none)
    (hv : c.req (Φ.keyOf l) = some rv)
    (hd : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : Shape c Φ.instance.definition l m.ty rv) (hk : ReqVal.RowKey rv k) :
    Reach b A π k := by
  have hz := Evidence.KeyOf.no_zero (hS.intake.legal (Φ.keyOf l) (by simp [hv]))
  obtain ⟨-, -, -, -, -, -, -, h0⟩ := QueryFinitePattern.finP_rowKey_prefix hs hk
  obtain ⟨x, dd, q, l', j, rest, hsite, hx, rfl⟩ := QueryFinitePattern.finP_rowKey_site hk hs
  have hks : c.RowsSited (q ++ [.label l']) := by
    have h1 := Ctx.rowsSited_of_site hsite 0
    rw [hx] at h1
    exact Ctx.RowsSited.init (x := [.position j] ++ rest ++ [.label 0]) (by simpa using h1)
  exact reach_shrinks hB hS he π _ (hks.congr (Ctx.evidence_eq he.1 he.2.2.1))
    (reach_row hS (answer_reaches hS ht hr) rfl ha hz (Widens.refl hS) hv hd hm hs hk h0)

/-! ## The least accepted request that a request extends -/

/-- Retain each supplied fallback and the row counts on the path to it. An amount's
unit paths are data, not keys which intake requires the request to make. -/
def Retain (c : Ctx) (k : Key) : Prop :=
  ∃ t, c.req t ≠ none ∧ c.evidence.KeyOfFallback c.prog t ∧
    (k = t ∨ ∃ q l j rest, k = q ++ [.label l] ∧ t = q ++ [.label l, .position j] ++ rest)

noncomputable def base (c : Ctx) : Ctx :=
  { c with req := fun k => if Retain c k then c.req k else none }

theorem base_some {v : ReqVal} (h : (base c).req k = some v) : c.req k = some v := by
  by_cases ht : Retain c k <;> simp_all [base]

theorem base_ne (h : (base c).req k ≠ none) : Retain c k ∧ c.req k ≠ none := by
  by_cases ht : Retain c k
  · exact ⟨ht, by simpa [base, ht] using h⟩
  · simp [base, ht] at h

theorem base_setup (hS : Setup c A) : Setup (base c) A := by
  refine ⟨hS.planned, hS.ann, fun k hk => hS.intake.legal k (base_ne hk).2, ?_, ?_⟩
  · intro k hk q l j rest he
    obtain ⟨⟨t, ht, hf, hp⟩, h⟩ := base_ne hk
    obtain ⟨n, hn, hj⟩ := hS.intake.made k h q l j rest he
    have hr : Retain c (q ++ [.label l]) := by
      refine ⟨t, ht, hf, .inr ?_⟩
      rcases hp with rfl | ⟨u, a, i, s, hku, htu⟩
      · exact ⟨q, l, j, rest, rfl, he⟩
      · refine ⟨q, l, j, rest ++ [.position i] ++ s, rfl, ?_⟩
        rw [show t = k ++ [.position i] ++ s by simp [hku, htu], he]
        simp only [List.append_assoc]
    exact ⟨n, by simpa [base, hr] using hn, hj⟩
  · exact hS.intake.finite.subset fun k hk => (base_ne hk).2

/-- The subrequest uses a subset of the same keys, with the same values. -/
theorem base_representable (hc : c.Representable) : (base c).Representable := by
  obtain ⟨hp, ha, ⟨ks, hk⟩, hnamed⟩ := hc
  exact ⟨hp, ha, ⟨ks, fun k h => hk k (base_ne h).2⟩, fun k v h => hnamed k v (base_some h)⟩

theorem extends_base (hS : Setup c A) : Extends (base c) c := by
  refine ⟨rfl, rfl, rfl, fun _ _ h => base_some h, ?_⟩
  intro k hb hk
  apply noFallback (c := c) hS hk
  intro hf
  have hr : Retain c k := ⟨k, hk, hf, .inl rfl⟩
  exact hk (by simpa [base, hr] using hb)

/-- Any accepted predecessor contains the retained values. It cannot omit a supplied
fallback, and intake requires every enclosing row count even when it has no fallback. -/
theorem least (hB : Setup b A) (he : Extends b c) {v : ReqVal}
    (hv : (base c).req k = some v) : b.req k = some v := by
  obtain ⟨⟨t, ht, hf, hp⟩, -⟩ := base_ne (show (base c).req k ≠ none by simp [hv])
  have ht' : b.req t ≠ none := by
    intro h
    rw [Ctx.evidence_eq he.1 he.2.2.1, he.1] at hf
    exact disjoint (he.2.2.2.2 t h ht) hf
  have hk : b.req k ≠ none := by
    rcases hp with rfl | ⟨q, l, j, r, rfl, eq⟩
    · exact ht'
    · obtain ⟨n, hn, -⟩ := hB.intake.made _ ht' _ _ _ _ eq
      simp [hn]
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hk
  exact hu.trans ((he.2.2.2.1 k u hu).symm.trans (base_some hv))

/-- The least predecessor in the extension order, including its no-fallback condition. -/
theorem least_extension (hB : Setup b A) (he : Extends b c) : Extends (base c) b := by
  refine ⟨he.1.symm, he.2.1.symm, he.2.2.1.symm, fun _ _ h => least hB he h, ?_⟩
  intro k h0 hk
  change c.evidence.KeyOfNoFallback c.prog k
  rw [Ctx.evidence_eq he.1 he.2.2.1, he.1]
  apply noFallback hB hk
  intro hf
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hk
  have hc := he.2.2.2.1 k v hv
  have hr : Retain c k := by
    refine ⟨k, by simp [hc], ?_, .inl rfl⟩
    rw [Ctx.evidence_eq he.1 he.2.2.1, he.1]
    exact hf
  simp [base, hr, hc] at h0

theorem base_fixed (c : Ctx) : base (base c) = base c := by
  have h : ∀ k, Retain (base c) k ↔ Retain c k := by
    intro k
    constructor
    · rintro ⟨t, ht, hf, hp⟩
      exact ⟨t, (base_ne ht).2, hf, hp⟩
    · rintro ⟨t, ht, hf, hp⟩
      have hr : Retain c t := ⟨t, ht, hf, .inl rfl⟩
      exact ⟨t, by simpa [base, hr] using ht, hf, hp⟩
  unfold base at h ⊢
  simp [h]
  funext k
  split <;> simp_all

theorem base_empty_iff (hS : Setup c A) : base c = c.empty ↔ Widens c.empty c := by
  constructor
  · intro h
    rw [← h]
    exact Widens.of_extends hS (extends_base hS)
  · intro h
    have hn : ∀ k, ¬ Retain c k := by
      rintro k ⟨t, ht, hf, -⟩
      exact ht ((widens_iff hS).mp h t hf)
    simp [base, hn, Ctx.empty]

/-- Every request is covered at its least accepted predecessor, including the row keys
consulted by shaped amounts whose rows are on paths of sites (`Ctx.RowsSited`). No assumption on
which fallbacks are supplied. -/
theorem all_requests (hS : Setup c A) (π : Place) (k : Key) :
    (SourceDemand c A π k → SourceDemand (base c) A π k) ∧
    (c.RowsSited k → Reach c A π k → Reach (base c) A π k) ∧
    (Known c A π k → Known (base c) A π k ∨
      (Reach (base c) A π k ∧ ¬ (base c).HasValue k ∧ c.req k ≠ none)) := by
  have hr : c.RowsSited k → Reach c A π k → Reach (base c) A π k :=
    fun hks => reach_shrinks (base_setup hS) hS (extends_base hS) π k hks
  refine ⟨demand_shrinks (base_setup hS) hS (extends_base hS) π k, hr, ?_⟩
  rintro ⟨h, hv⟩
  have hks := hasValue_rowsSited hS hv
  by_cases hb : (base c).HasValue k
  · exact .inl ⟨hr hks h, hb⟩
  · exact .inr ⟨hr hks h, hb, hv.resolve_right (fun hf => hb (.inr hf))⟩

/-- Exact static unions over representable accepted requests at one semantic target, for the
reach at a key whose rows are on paths of sites (`Ctx.RowsSited`).
This gives no enumeration algorithm. A root member exists in every total. -/
theorem static_union (c : Ctx) (A : Annotations) (π : Place) (k : Key) :
    let valid := fun b : Ctx => b.empty = c.empty ∧ b.Representable ∧ Setup b A
    ((∃ b, valid b ∧ SourceDemand b A π k) ↔
      ∃ b, valid b ∧ base b = b ∧ SourceDemand b A π k) ∧
    (c.RowsSited k → ((∃ b, valid b ∧ Reach b A π k) ↔
      ∃ b, valid b ∧ base b = b ∧ Reach b A π k)) := by
  intro valid
  have keep : ∀ b, valid b → valid (base b) :=
    fun b hb => ⟨hb.1, base_representable hb.2.1, base_setup hb.2.2⟩
  constructor
  · constructor
    · rintro ⟨b, hb, hn⟩
      exact ⟨base b, keep b hb, base_fixed b, (all_requests hb.2.2 π k).1 hn⟩
    · rintro ⟨b, hb, -, hn⟩
      exact ⟨b, hb, hn⟩
  · intro hks
    constructor
    · rintro ⟨b, hb, hr⟩
      have hkb : b.RowsSited k := hks.congr (Ctx.evidence_eq (c' := c) (c := b)
        (congrArg Ctx.prog hb.1).symm (congrArg Ctx.ann hb.1).symm)
      exact ⟨base b, keep b hb, base_fixed b, (all_requests hb.2.2 π k).2.1 hkb hr⟩
    · rintro ⟨b, hb, -, hr⟩
      exact ⟨b, hb, hr⟩

end EmptyQuery
end Lemma.Ir

namespace Lemma.Proofs

open Lemma.Ir

/-- The request that supplies nothing names the empty key only. -/
theorem requestWork_empty (c : Ctx) : c.empty.requestWork = 1 := by
  have hv : c.empty.reqVals = ∅ := by
    ext y; simp [Ctx.reqVals, Ctx.empty]
  have hp : c.empty.reqPaths = {[]} := by
    ext k
    simp only [Ctx.reqPaths, hv]
    simp [Ctx.empty]
  have hi : c.empty.requestIndex = 0 := by
    unfold Ctx.requestIndex
    rw [hp, hv]
    exact Nat.sInf_eq_zero.mpr (Or.inl (by simp))
  simp [Ctx.requestWork, Ctx.requestPaths, hv, hp, hi]

end Lemma.Proofs
