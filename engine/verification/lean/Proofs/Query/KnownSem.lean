module
public import Proofs.QueryClosureWalk
public import Proofs.QueryFiniteDemand
public import Proofs.QueryBasic
public import Proofs.Paths.Run

/-! What the reach of the place of an entry is, `given` by `given` of the closure `Reaches`
(`reach_iff`). What the rule of a `given` that no argument binds consults (`Ctx.Consults`) is, in a
request that widens the request (`consults_split`):

- its own key;
- the row keys of the value that the request supplies at a key its key matches, when the value has
  the shape of the member. A key of the world with a position `0` is below a row that the request
  does not give (`finPOpenRows`), so no key it matches is supplied, and the key is its own key;
- when a request of the world may yet supply it (`World.Supplies`, `GivenAt::open`), the row keys of
  every value of the shape of the member, which the site walk spells (`openWalk_iff`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Closure

open QueryFinitePattern

section Consults

variable {c : Ctx} {A : Annotations}

/-- **What the rule of a `given` consults**: its own key; the row keys of the value that the request
supplies at a key its key matches; and, when a request of the world may yet supply it, the row keys
of every value of the shape of the member. -/
theorem consults_split (hS : Setup c A) {Φ : Frame} {l : Nat} {fb : Option Expr} {κ : Key} :
    c.Consults ⟨Φ, .given l fb⟩ κ ↔ Φ.instance.argument l = none ∧
      (κ = Φ.keyOf l ∨
        (∃ K rv D m, Key.Matches (Φ.keyOf l) K ∧ c.req K = some rv ∧
          c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
          Shape c Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ) ∨
        ((c.widening A).Supplies Φ l ∧ ∃ D m rv,
          c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
          Shape c Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ)) := by
  constructor
  · rintro ⟨Φ', l', fb', heq, hb, hκ⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    refine ⟨hb, ?_⟩
    rcases hκ with hκ | ⟨c', K, rv, D, m, hW, hKm, hrv, hD, hmm, hsh, hrk⟩
    · exact Or.inl hκ
    have hsh' : Shape c Φ.instance.definition l m.ty rv := finP_shape_congr hW.1.1 hW.1.2.2.1 hsh
    cases hK : c.req K with
    | some v =>
      have h1 := hW.1.2.2.2.1 K v hK
      rw [hrv] at h1
      cases h1
      exact Or.inr (Or.inl ⟨K, rv, D, m, hKm, hK, hD, hmm, hsh', hrk⟩)
    | none =>
      have hne : c'.req K ≠ none := by rw [hrv]; simp
      have hev : c'.evidence = c.evidence := Ctx.evidence_eq hW.1.1 hW.1.2.2.1
      have hKO : c.evidence.KeyOf c.prog K := by
        have := hW.2 K hne
        rwa [hev, hW.1.1] at this
      exact Or.inr (Or.inr ⟨⟨K, hKm, hK, hW.1.2.2.2.2 K hK hne, hKO⟩, D, m, rv, hD, hmm, hsh', hrk⟩)
  · rintro ⟨hb, hκ | ⟨K, rv, D, m, hKm, hK, hD, hmm, hsh, hrk⟩ |
      ⟨⟨K, hKm, hO⟩, D, m, rv, hD, hmm, hsh, hrk⟩⟩
    · exact ⟨Φ, l, fb, rfl, hb, Or.inl hκ⟩
    · exact ⟨Φ, l, fb, rfl, hb, Or.inr ⟨c, K, rv, D, m, Lemma.Ir.Widens.refl hS, hKm, hK, hD, hmm, hsh,
        hrk⟩⟩
    · obtain ⟨hK, hNF, hKO⟩ : c.req K = none ∧ c.evidence.KeyOfNoFallback c.prog K ∧
          c.evidence.KeyOf c.prog K := hO
      let c' : Ctx := { c with req := fun x => if x = K then some rv else c.req x }
      have hW : Widens c c' := by
        refine ⟨⟨rfl, rfl, rfl, fun x v hx => ?_, fun x hx hx' => ?_⟩, fun x hx => ?_⟩
        · show (if x = K then some rv else c.req x) = some v
          by_cases hxK : x = K
          · subst hxK; rw [hK] at hx; cases hx
          · simp only [hxK, ↓reduceIte]; exact hx
        · by_cases hxK : x = K
          · subst hxK; exact hNF
          · exact (hx' (by
              show (if x = K then some rv else c.req x) = none
              simp only [hxK, ↓reduceIte]; exact hx)).elim
        · change c.evidence.KeyOf c.prog x
          by_cases hxK : x = K
          · subst hxK; exact hKO
          · exact hS.intake.1 x (by
              have : (if x = K then some rv else c.req x) ≠ none := hx
              simpa only [hxK, ↓reduceIte] using this)
      exact ⟨Φ, l, fb, rfl, hb, Or.inr ⟨c', K, rv, D, m, hW, hKm,
        (by show (if K = K then some rv else c.req K) = some rv; simp), hD, hmm,
        finP_shape_congr (c := c') (c' := c) rfl rfl hsh, hrk⟩⟩

theorem no_zero_rowKey {d l : Nat} {T : Ty} {rv : ReqVal} {κ : Key} (hsh : Shape c d l T rv)
    (h : ReqVal.RowKey rv κ) : Segment.position 0 ∉ κ := by
  obtain ⟨-, -, -, -, -, -, -, h0⟩ := finP_rowKey_prefix hsh h
  exact h0

end Consults

/-! ## The reach, `given` by `given` -/

/-- What the rule of the `given` of the member `l` in a frame `Φ` of the closure consults, as the
reach graph spells it: its own key, the row keys of the value that the request supplies at its key
when the value has the shape of the member, and, when a request of the world may yet supply it, the
open walk of the member. -/
def ConsK (c : Ctx) (A : Annotations) (Φ : Frame) (l : Nat) (k : Key) : Prop :=
  Key.Matches (Φ.keyOf l) k ∨
    (∃ D m rv, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      c.req (Φ.keyOf l) = some rv ∧ Shape c Φ.instance.definition l m.ty rv ∧
      ReqVal.RowKey rv k) ∨
    ((c.widening A).Supplies Φ l ∧ OpenWalk c Φ.instance.definition l (fun _ _ => True) k)

section Reach

variable {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}

/-- **The reach of the place of an entry, `given` by `given`**: the keys that some `given` that no
argument binds, reached from it, consults (`ConsK`). -/
theorem reach_iff (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es) (k : Key) :
    Reach c A e.place k ↔ ∃ Φ l fb, Reaches (c.widening A) e.place ⟨Φ, .given l fb⟩ ∧
      Φ.instance.argument l = none ∧ ConsK c A Φ l k := by
  constructor
  · rintro ⟨ρ, κ, hr, hc, hm⟩
    have hc' := hc
    obtain ⟨Φ, l, fb, rfl, -, -⟩ := hc
    rw [consults_split hS] at hc'
    obtain ⟨hb, hκ | ⟨K, rv, D, m, hKm, hK, hD, hmm, hsh, hrk⟩ |
      ⟨hs, D, m, rv, hD, hmm, hsh, hrk⟩⟩ := hc'
    · subst hκ
      exact ⟨Φ, l, fb, hr, hb, Or.inl hm⟩
    · have hk : k = κ := Key.eq_of_matches (no_zero_rowKey hsh hrk) hm
      subst hk
      have hne : c.req K ≠ none := by rw [hK]; simp
      have hz : Segment.position 0 ∉ Φ.instance.path := by
        intro hz
        exact hne (finP_unsupplied hS.intake
          (QueryFiniteDemand.finN_reaches hT he hr).instance'.holds hz hKm)
      rw [Key.eq_of_matches (Frame.keyOf_no_zero hz) hKm] at hK
      exact ⟨Φ, l, fb, hr, hb, Or.inr (Or.inl ⟨D, m, rv, hD, hmm, hK, hsh, hrk⟩)⟩
    · have hk : k = κ := Key.eq_of_matches (no_zero_rowKey hsh hrk) hm
      subst hk
      exact ⟨Φ, l, fb, hr, hb, Or.inr (Or.inr ⟨hs, (openWalk_iff hD hmm k).mpr ⟨rv, hsh, hrk⟩⟩)⟩
  · rintro ⟨Φ, l, fb, hr, hb, hk⟩
    rcases hk with hm | ⟨D, m, rv, hD, hmm, hK, hsh, hrk⟩ | ⟨hs, hw⟩
    · exact ⟨_, Φ.keyOf l, hr, (consults_split hS).mpr ⟨hb, Or.inl rfl⟩, hm⟩
    · have hz : Segment.position 0 ∉ Φ.keyOf l :=
        QuerySimGiven.no_zero_of_req hS.intake (by rw [hK]; simp)
      exact ⟨_, k, hr, (consults_split hS).mpr ⟨hb, Or.inr (Or.inl ⟨_, rv, D, m,
        Lemma.Ir.QueryFinitePattern.finP_matches_self hz, hK, hD, hmm, hsh, hrk⟩)⟩, Lemma.Ir.QueryFinitePattern.finP_matches_self (no_zero_rowKey hsh hrk)⟩
    · obtain ⟨D, m, dim, hD, hmm, -, -⟩ := hw.1
      obtain ⟨rv, hsh, hrk⟩ := (openWalk_iff hD hmm k).mp hw
      exact ⟨_, k, hr, (consults_split hS).mpr ⟨hb, Or.inr (Or.inr ⟨hs, D, m, rv, hD, hmm, hsh,
        hrk⟩)⟩, Lemma.Ir.QueryFinitePattern.finP_matches_self (no_zero_rowKey hsh hrk)⟩

end Reach

/-! ## `known`, `given` by `given` -/

section Known

variable {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}

theorem matches_keyOne (k : Key) : Key.Matches k (Key.one k) := by
  induction k with
  | nil => exact List.Forall₂.nil
  | cons s k ih =>
    refine List.Forall₂.cons ?_ ih
    rcases s with l | n | j
    · simp [Segment.one, Segment.Matches]
    · simp [Segment.one, Segment.Matches]
    · rcases j with _ | j
      · simp [Segment.one, Segment.Matches]
      · simp [Segment.one, Segment.Matches]

theorem keyOfFallback_snoc {q : Key} {l : Nat} :
    c.evidence.KeyOfFallback c.prog (q ++ [.label l]) ↔
      ∃ d, c.evidence.site q = some d ∧ HasFallback c.prog d l := by
  constructor
  · rintro ⟨p, l', d, D, m, ex, hk, hs, hD, hm, he⟩
    obtain ⟨rfl, hl⟩ := List.append_inj' hk rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    exact ⟨d, hs, D, m, ex, hD, hm, he⟩
  · rintro ⟨d, hs, D, m, ex, hD, hm, he⟩
    exact ⟨q, l, d, D, m, ex, rfl, hs, hD, hm, he⟩

/-- **A key that the key of a `given` matches is of a member with a fallback** exactly when the
member of the site of the path of its instance, with every position `0` made `1`, has one
(`own_fallback`: `Paths::at` reads the site so). -/
theorem keyOfFallback_one {p k : Key} {l : Nat} (hm : Key.Matches (p ++ [.label l]) k) :
    c.evidence.KeyOfFallback c.prog k ↔
      ∃ d, c.evidence.site (Key.one p) = some d ∧ HasFallback c.prog d l := by
  have h1 : Key.Matches (p ++ [.label l]) (Key.one p ++ [.label l]) := by
    have h := matches_keyOne (p ++ [.label l])
    rwa [Key.one_append] at h
  rw [← keyOfFallback_snoc]
  exact ⟨fun h => finP_fallback_move h1 hm h, fun h => finP_fallback_move hm h1 h⟩

/-- What the rule of the `given` of the member `l` in a frame `Φ` consults that has a fallback, as
the known graph spells it: its own key when the member of its site has a fallback, the row keys of
the value supplied at its key that have one, and the open walk that ends only at members with one. -/
def ConsKF (c : Ctx) (A : Annotations) (Φ : Frame) (l : Nat) (k : Key) : Prop :=
  (Key.Matches (Φ.keyOf l) k ∧
      ∃ d, c.evidence.site (Key.one Φ.instance.path) = some d ∧ HasFallback c.prog d l) ∨
    (∃ D m rv, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      c.req (Φ.keyOf l) = some rv ∧ Shape c Φ.instance.definition l m.ty rv ∧
      ReqVal.RowKey rv k ∧ c.evidence.KeyOfFallback c.prog k) ∨
    ((c.widening A).Supplies Φ l ∧ Gate c Φ.instance.definition l ∧
      WalkSpells c (OpenUnits c Φ.instance.definition l) (HasFallback c.prog) k)

theorem consKF_iff {Φ : Frame} {l : Nat} {k : Key} :
    ConsKF c A Φ l k ↔ ConsK c A Φ l k ∧ c.evidence.KeyOfFallback c.prog k := by
  constructor
  · rintro (⟨hm, hf⟩ | ⟨D, m, rv, hD, hmm, hK, hsh, hrk, hf⟩ | ⟨hs, hg, hw⟩)
    · exact ⟨Or.inl hm, (keyOfFallback_one hm).mpr hf⟩
    · exact ⟨Or.inr (Or.inl ⟨D, m, rv, hD, hmm, hK, hsh, hrk⟩), hf⟩
    · obtain ⟨hw', hf⟩ := (walkSpells_fallback k).mp hw
      exact ⟨Or.inr (Or.inr ⟨hs, hg, hw'⟩), hf⟩
  · rintro ⟨hm | ⟨D, m, rv, hD, hmm, hK, hsh, hrk⟩ | ⟨hs, hg, hw⟩, hf⟩
    · exact Or.inl ⟨hm, (keyOfFallback_one hm).mp hf⟩
    · exact Or.inr (Or.inl ⟨D, m, rv, hD, hmm, hK, hsh, hrk, hf⟩)
    · exact Or.inr (Or.inr ⟨hs, hg, (walkSpells_fallback k).mpr ⟨hw, hf⟩⟩)

/-- **`known` of the place of an entry, `given` by `given`**: what some `given` reached consults
that has a fallback (`ConsKF`), and every key of the reach that the request supplies. -/
theorem known_iff (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es) (k : Key) :
    Known c A e.place k ↔
      (∃ Φ l fb, Reaches (c.widening A) e.place ⟨Φ, .given l fb⟩ ∧
        Φ.instance.argument l = none ∧ ConsKF c A Φ l k) ∨
      (c.req k ≠ none ∧ Reach c A e.place k) := by
  unfold Known Ctx.HasValue
  constructor
  · rintro ⟨hR, hreq | hf⟩
    · exact Or.inr ⟨hreq, hR⟩
    · obtain ⟨Φ, l, fb, hr, hb, hk⟩ := (reach_iff hS hT he k).mp hR
      exact Or.inl ⟨Φ, l, fb, hr, hb, consKF_iff.mpr ⟨hk, hf⟩⟩
  · rintro (⟨Φ, l, fb, hr, hb, hk⟩ | ⟨hreq, hR⟩)
    · obtain ⟨hk, hf⟩ := consKF_iff.mp hk
      exact ⟨(reach_iff hS hT he k).mpr ⟨Φ, l, fb, hr, hb, hk⟩, Or.inr hf⟩
    · exact ⟨hR, Or.inl hreq⟩

end Known

end Closure

end Lemma.Ir
