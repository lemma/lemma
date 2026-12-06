module
public import Proofs.QueryRenameRead
public import Proofs.QuerySimBasic

/-! The keys of a place of the regions under the swap of two roots of one class (design A.7 and
G.4, revision 3), so that one graph node stands for a region class: what `must` gives is the same
(`must_iff`); what `needed` and `known` give is the same, but for the keys of the `given`s of the
regions, which are the same keys below the other root (`needed_class`, `known_class`). The places
that may change are renamed with the place (`changes_iff_widening`, `changes_iff_accepting`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-! ## The places that may change -/

section Changes

variable {c : Ctx} {A : Annotations} {L : Limits} {R1 R2 : Key} {dd : Nat}

theorem changes_iff_widening (hS : Setup c A L) (hc : OneClass (c.widening A L) R1 R2 dd)
    {π : Place} (hπ : oP (Below R1 R2) π) :
    (c.widening A L).Changes (rP (swapK R1 R2) π) ↔ (c.widening A L).Changes π := by
  have hW := wlaws_widening hS hc
  refine ⟨fun h => ?_, hW.ch π hπ⟩
  have := hW.ch _ (oP_rP hW.laws.keep hπ) h
  rwa [rP_rP hW.laws.inv] at this

theorem changes_iff_accepting (hc : OneClass (c.accepting A L) R1 R2 dd) {π : Place}
    (hπ : oP (Below R1 R2) π) :
    (c.accepting A L).Changes (rP (swapK R1 R2) π) ↔ (c.accepting A L).Changes π := by
  have hW := wlaws_accepting hc
  refine ⟨fun h => ?_, hW.ch π hπ⟩
  have := hW.ch _ (oP_rP hW.laws.keep hπ) h
  rwa [rP_rP hW.laws.inv] at this

end Changes

/-! ## Must -/

section Must

variable {c : Ctx} {A : Annotations} {L : Limits} {fk : Key → Key} {K : Key → Prop}

mutual

theorem must_ren (hW : WLaws (c.accepting A L) fk K) (hpos : ∀ k, K k → Segment.position 0 ∈ k)
    {π : Place} {k : Key} (h : Must c A L π k) : oP K π → Must c A L (rP fk π) k :=
  match h with
  | .given _ hp => fun hπ => (hp (hpos _ (oI_path K (oF_instance K hπ)))).elim
  | @Must.bound _ _ _ Φ Φ' l fb e k hb h => fun hπ => by
    have hΦ' : oF K Φ' := (oT_pending K _ _).1 (oI_arg K (oF_instance K hπ) hb)
    have ih := must_ren hW hpos h hΦ'
    exact .bound (Φ' := rF fk Φ') (by rw [rF_instance, rI_argument, hb]; rfl) ih
  | @Must.name _ _ _ Φ l D m k hD hm h => fun hπ => by
    have ih := must_ren hW hpos h (oI_frame K (oF_instance K hπ) l)
    exact .name (by simpa using hD) hm (by simpa [rP] using ih)
  | @Must.binder _ _ _ Φ Φ' i e k ht hj h => fun hπ => by
    have hΦ' : oF K Φ' := (oT_pending K _ _).1 (oF_binder K hπ ht)
    have ih := must_ren hW hpos h hΦ'
    exact .binder (Φ' := rF fk Φ') (by simp [ht, rT]) (by simpa using hj) ih
  | .strict hp h => fun hπ => .strict hp (must_ren hW hpos h hπ)
  | .and hne h => fun hπ => .and hne fun p hp => must_ren hW hpos (h p hp) hπ
  | .or hne h => fun hπ => .or hne fun p hp => must_ren hW hpos (h p hp) hπ
  | .choose h => fun hπ => .choose (mustChoose_ren hW hpos h hπ)
  | .operand h => fun hπ => .operand (must_ren hW hpos h hπ)
  | @Must.member _ _ _ Φ e l ds ty k h => fun hπ => .member fun j hj D m hD hm => by
    have hj0 : MayOut (c.accepting A L) ⟨Φ, e⟩ (.val (.inst (rI fk j))) := by
      refine (mayOut_iff hW (π := ⟨Φ, e⟩) hπ).2 ?_
      simpa [Ctx.MayInst, rP, rO, rV, rI_rI hW.laws.inv] using hj
    have hjK : oI K (rI fk j) := (oV_inst K _).1 ((oO_val K).1 (mayOut_ren hW hj0 hπ).1)
    have ih := must_ren hW hpos (h (rI fk j) hj0 D m (by simpa using hD) hm) (oI_frame K hjK l)
    simpa [rP, rI_rI hW.laws.inv] using ih
  | .violate => fun _ => .violate
termination_by structural h

theorem mustChoose_ren (hW : WLaws (c.accepting A L) fk K)
    (hpos : ∀ k, K k → Segment.position 0 ∈ k) {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {k : Key} (h : MustChoose c A L Φ bs d k) : oF K Φ → MustChoose c A L (rF fk Φ) bs d k :=
  match h with
  | .default h => fun hΦ => .default (must_ren hW hpos h hΦ)
  | .cond h => fun hΦ => .cond (must_ren hW hpos h hΦ)
  | .ways hb hr => fun hΦ => .ways (must_ren hW hpos hb hΦ) (mustChoose_ren hW hpos hr hΦ)
termination_by structural h

end

/-- **What `must` gives for a place of the regions is what it gives for the renamed place.** -/
theorem must_iff {R1 R2 : Key} {dd : Nat} (hc : OneClass (c.accepting A L) R1 R2 dd) {π : Place}
    (hπ : oP (Below R1 R2) π) (k : Key) :
    Must c A L π k ↔ Must c A L (rP (swapK R1 R2) π) k := by
  have hW := wlaws_accepting hc
  have hpos : ∀ k, Below R1 R2 k → Segment.position 0 ∈ k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨q, l, rfl⟩ := hc.root1.shape
      exact hk.subset (by simp)
    · obtain ⟨q, l, rfl⟩ := hc.root2.shape
      exact hk.subset (by simp)
  refine ⟨fun h => must_ren hW hpos h hπ, fun h => ?_⟩
  have := must_ren hW hpos h (oP_rP hW.laws.keep hπ)
  rwa [rP_rP hW.laws.inv] at this

end Must

/-! ## Needed -/

/-- The keys, with unknown positions, of the `given`s that `needed` reads at a place. -/
def NeededAt (w : World) (π : Place) (κ : Key) : Prop :=
  ∃ Φ l, Pending w π ⟨Φ, .given l none⟩ ∧ Φ.instance.argument l = none ∧ Φ.keyOf l = κ

theorem needed_iff_at {c : Ctx} {A : Annotations} {L : Limits} {π : Place} {k : Key} :
    Needed c A L π k ↔
      ∃ κ, NeededAt (c.widening A L) π κ ∧ Key.Matches κ k ∧ c.req k = none := by
  constructor
  · rintro ⟨Φ, l, hp, hb, hm, hr⟩
    exact ⟨_, ⟨Φ, l, hp, hb, rfl⟩, hm, hr⟩
  · rintro ⟨_, ⟨Φ, l, hp, hb, rfl⟩, hm, hr⟩
    exact ⟨Φ, l, hp, hb, hm, hr⟩

/-- The keys that `needed` reads at a place of the regions, renamed: a key of the regions renamed,
or the same key. -/
theorem neededAt_ren {fk : Key → Key} {K : Key → Prop} {w : World} (hW : WLaws w fk K)
    {π : Place} (hπ : oP K π) {κ : Key} (h : NeededAt w π κ) :
    (K κ ∧ NeededAt w (rP fk π) (fk κ)) ∨ NeededAt w (rP fk π) κ := by
  obtain ⟨Φ, l, hp, hb, rfl⟩ := h
  rcases needed_given_ren hW hp hb hπ with ⟨hΦ, h', hb', hk⟩ | h'
  · exact Or.inl ⟨hW.laws.ext _ _ (oI_path K (oF_instance K hΦ)), ⟨rF fk Φ, l, h', hb', hk⟩⟩
  · exact Or.inr ⟨Φ, l, h', hb, rfl⟩

section Class

variable {c : Ctx} {A : Annotations} {L : Limits} {R1 R2 : Key} {dd : Nat}

/-- The swap of a key below a root is the key below the other root. -/
theorem swap_cases {κ : Key}
    (hK : Below R1 R2 κ) :
    ∃ Ra Rb x, ((Ra = R1 ∧ Rb = R2) ∨ (Ra = R2 ∧ Rb = R1)) ∧ κ = Ra ++ x ∧
      swapK R1 R2 κ = Rb ++ x := by
  by_cases h1 : R1 <+: κ
  · obtain ⟨x, rfl⟩ := h1
    exact ⟨R1, R2, x, Or.inl ⟨rfl, rfl⟩, rfl, swap_below x⟩
  · rcases hK with hK | hK
    · exact absurd hK h1
    obtain ⟨x, rfl⟩ := hK
    refine ⟨R2, R1, x, Or.inr ⟨rfl, rfl⟩, rfl, ?_⟩
    rw [swap_two h1 (List.prefix_append _ _), List.drop_left]

/-- **`needed` of a place of the regions and of the renamed place**: the same key, or a key of a
`given` of the regions, `a ++ b` with `a` a row of one root, which is needed at `a' ++ b` for every
row `a'` of the other root that the request does not supply below. -/
theorem needed_class (hS : Setup c A L) (hc : OneClass (c.widening A L) R1 R2 dd) {π : Place}
    (hπ : oP (Below R1 R2) π) {k : Key} (h : Needed c A L π k) :
    Needed c A L (rP (swapK R1 R2) π) k ∨
      ∃ Ra Rb x a b, ((Ra = R1 ∧ Rb = R2) ∨ (Ra = R2 ∧ Rb = R1)) ∧ k = a ++ b ∧
        Key.Matches Ra a ∧ Key.Matches x b ∧
        ∀ a', Key.Matches Rb a' → c.req (a' ++ b) = none →
          Needed c A L (rP (swapK R1 R2) π) (a' ++ b) := by
  have hW := wlaws_widening hS hc
  obtain ⟨κ, hκ, hm, hr⟩ := needed_iff_at.1 h
  rcases neededAt_ren hW hπ hκ with ⟨hK, hκ'⟩ | hκ'
  · obtain ⟨Ra, Rb, x, hab, rfl, he⟩ := swap_cases hK
    rw [he] at hκ'
    obtain ⟨a, b, rfl, ha, hb⟩ := matches_append hm
    exact Or.inr ⟨Ra, Rb, x, a, b, hab, rfl, ha, hb, fun a' ha' hr' =>
      needed_iff_at.2 ⟨_, hκ', matches_join ha' hb, hr'⟩⟩
  · exact Or.inl (needed_iff_at.2 ⟨κ, hκ', hm, hr⟩)

end Class

/-! ## Known -/

/-- No key below a row of the root is supplied. -/
def Free (c : Ctx) (R : Key) : Prop := ∀ a y, Key.Matches R a → c.req (a ++ y) = none

section Known

variable {c : Ctx} {A : Annotations} {L : Limits}

/-- The keys whose rows a value supplied for a `given` below a root names are those that a value
supplied for the `given` below the other root names. -/
theorem consults_shift (hS : Setup c A L) {Ra Rb : Key} {dd : Nat}
    (ha : IsRoot (c.widening A L) Ra dd) (hb : IsRoot (c.widening A L) Rb dd) (hf : Free c Ra)
    {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {y κ : Key}
    (hp : Φ.instance.path = Ra ++ y) (hp' : Φ'.instance.path = Rb ++ y)
    (hd : Φ'.instance.definition = Φ.instance.definition)
    (hb' : Φ'.instance.argument l = none) (h : c.Consults L ⟨Φ, .given l fb⟩ κ) :
    κ = Φ.keyOf l ∨ c.Consults L ⟨Φ', .given l fb⟩ κ := by
  obtain ⟨Φ0, l0, fb0, heq, -, hκ⟩ := h
  simp only [Place.mk.injEq, Expr.given.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rcases hκ with hκ | ⟨c', K, rv, D, m, hW', hm, hr, hD, hmm, hsh, hrk, hrows⟩
  · exact Or.inl hκ
  right
  have hkey : Φ.keyOf l = Ra ++ (y ++ [.label l]) := by simp [Frame.keyOf, hp]
  rw [hkey] at hm
  obtain ⟨a, b, rfl, hma, hmb⟩ := matches_append hm
  have hreqK : c.req (a ++ b) = none := hf a b hma
  have hcne : c'.req (a ++ b) ≠ none := by rw [hr]; simp
  have hprog : c'.prog = c.prog := hW'.1.1
  have hev : c'.evidence = c.evidence := Ctx.evidence_eq hW'.1.1 hW'.1.2.2.1
  have hNF : c.evidence.KeyOfNoFallback c.prog (a ++ b) := hW'.1.2.2.2.2 _ hreqK hcne
  have hKO : c.evidence.KeyOf c.prog (a ++ b) := by
    have := hW'.2 _ hcne
    rwa [hev, hprog] at this
  obtain ⟨j, haL⟩ := matches_last hma ha.last
  have hsr := Ctx.sitesRight c
  obtain ⟨y0, l1, rfl, d, hd0⟩ := keyOf_split haL hKO
  obtain ⟨d0, hsd0⟩ := site_prefix _ y0 (le_refl _) haL ((hsr _ _).mp hd0)
  have hd0' : d0 = dd := root_ms ha a hma d0 ((hsr _ _).mpr hsd0)
  subst hd0'
  have hsa : c.evidence.site a = some d0 := (hsr _ _).mpr hsd0
  obtain ⟨k0, hO0, hm0, hs0⟩ := root_site hb (fun _ hk => hk.2.2)
  have hNF'' := keyOfNoFallback_shift haL hsa hs0 hNF
  have hKO'' := keyOf_shift (j' := 1) haL (by simp) hsa hs0 hKO
  set K'' : Key := (k0 ++ [.position 1]) ++ (y0 ++ [.label l1]) with hK''
  have hreq'' : c.req K'' = none := by
    obtain ⟨hr0, -, hk0⟩ := hO0
    obtain ⟨p, l', -, -, -, hkp, -⟩ := hk0
    by_contra hne
    obtain ⟨n, hn, -⟩ := hS.intake.2.1 K'' p l' 1 (y0 ++ [.label l1]) hne
      (by rw [hK'', hkp]; simp)
    have hr0' : c.req (p ++ [.label l']) = none := by rw [← hkp]; exact hr0
    rw [hr0'] at hn
    cases hn
  let c'' : Ctx := { c with req := fun k => if k = K'' then some rv else c.req k }
  have hWid : Widens c c'' := by
    refine ⟨⟨rfl, rfl, rfl, fun k v hk => ?_, fun k hk hk' => ?_⟩, fun k hk => ?_⟩
    · show (if k = K'' then some rv else c.req k) = some v
      by_cases hkK : k = K''
      · subst hkK; rw [hreq''] at hk; cases hk
      · simp only [hkK, ↓reduceIte]; exact hk
    · by_cases hkK : k = K''
      · subst hkK; exact hNF''
      · exact (hk' (by show (if k = K'' then some rv else c.req k) = none; simp only [hkK, ↓reduceIte]; exact hk)).elim
    · change c.evidence.KeyOf c.prog k
      by_cases hkK : k = K''
      · subst hkK; exact hKO''
      · exact hS.intake.1 k (by
          have : (if k = K'' then some rv else c.req k) ≠ none := hk
          simpa only [hkK, ↓reduceIte] using this)
  refine ⟨Φ', l, fb, rfl, hb', Or.inr ⟨c'', K'', rv, D, m, hWid, ?_, ?_, by rw [hd]; exact hD, hmm,
    ?_, hrk, hrows⟩⟩
  · have : Φ'.keyOf l = Rb ++ (y ++ [.label l]) := by simp [Frame.keyOf, hp']
    rw [this, hK'']
    exact matches_join hm0 hmb
  · show (if K'' = K'' then some rv else c.req K'') = some rv
    simp only [↓reduceIte]
  · rw [hd]
    exact Shape.congr (c' := c'') hprog hW'.1.2.2.1 hsh

/-- `known` at a `given` below a root, read from a place: the same key at the `given` below the
other root, or the key of the `given` itself, below the other root. -/
theorem known_below (hS : Setup c A L) {Ra Rb : Key} {dd : Nat}
    (ha : IsRoot (c.widening A L) Ra dd) (hb : IsRoot (c.widening A L) Rb dd) (hf : Free c Ra)
    {π' : Place} {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {y κ k : Key}
    (hp : Φ.instance.path = Ra ++ y) (hp' : Φ'.instance.path = Rb ++ y)
    (hd : Φ'.instance.definition = Φ.instance.definition)
    (hb' : Φ'.instance.argument l = none) (hcon : c.Consults L ⟨Φ, .given l fb⟩ κ)
    (hm : Key.Matches κ k) (hv : c.HasValue k)
    (hρ : Reaches (c.widening A L) π' ⟨Φ', .given l fb⟩) :
    Known c A L π' k ∨
      ∃ x a b, k = a ++ b ∧ Key.Matches Ra a ∧ Key.Matches x b ∧
        ∀ a', Key.Matches Rb a' → c.HasValue (a' ++ b) → Known c A L π' (a' ++ b) := by
  rcases consults_shift hS ha hb hf hp hp' hd hb' hcon with rfl | hcon'
  · have hkey : Φ.keyOf l = Ra ++ (y ++ [.label l]) := by simp [Frame.keyOf, hp]
    have hkey' : Φ'.keyOf l = Rb ++ (y ++ [.label l]) := by simp [Frame.keyOf, hp']
    rw [hkey] at hm
    obtain ⟨a, b, rfl, hma, hmb⟩ := matches_append hm
    refine Or.inr ⟨y ++ [.label l], a, b, rfl, hma, hmb, fun a' ha' hv' => ⟨⟨_, Φ'.keyOf l, hρ,
      ⟨Φ', l, fb, rfl, hb', Or.inl rfl⟩, ?_⟩, hv'⟩⟩
    rw [hkey']
    exact matches_join ha' hmb
  · exact Or.inl ⟨⟨_, κ, hρ, hcon', hm⟩, hv⟩

/-- **A root whose path to its list has no unknown position is free**: the request supplies no
key below its rows. -/
theorem free_of_concrete (hS : Setup c A L) {R : Key} {dd : Nat}
    (h : IsRoot (c.widening A L) R dd)
    (h0 : ∀ q l, R = q ++ [.label l, .position 0] → Segment.position 0 ∉ q) : Free c R := by
  obtain ⟨Φ, l, D, m, hR, -, -, -, hT, hU⟩ := h
  have hq0 := h0 Φ.instance.path l (by rw [hR]; simp [Frame.keyOf])
  have hnone : c.req (Φ.instance.path ++ [.label l]) = none := by
    rcases hU with ⟨k, hk, hOk⟩ | ⟨rv, f, hr, hsh, hf, -⟩
    · have hk0 : Segment.position 0 ∉ Φ.keyOf l := Frame.keyOf_no_zero hq0
      have := Key.eq_of_matches hk0 hk
      rw [this] at hOk
      simpa [Frame.keyOf] using hOk.1
    · obtain ⟨n, rfl⟩ := shape_rows hT hsh
      exact (names_rows hf).elim
  intro a y ha
  rw [hR] at ha
  simp only [Frame.keyOf] at ha
  obtain ⟨a1, a2, rfl, ha1, ha2⟩ := matches_append ha
  obtain ⟨t, rfl, ht⟩ := matches_one ha2
  obtain ⟨j, rfl, hj⟩ := ht
  have ha1' := Key.eq_of_matches (by simpa [Frame.keyOf] using Frame.keyOf_no_zero (l := l) hq0) ha1
  by_contra hne
  obtain ⟨n, hn, hj1, hjn⟩ := hS.intake.2.1 (a1 ++ [.position j] ++ y) Φ.instance.path l j y hne
    (by rw [ha1']; simp)
  rw [hnone] at hn
  cases hn

/-- **No key below a row at the position `0` on the way to an instance is supplied**: a row at the
position `0` comes only from a list that a request may yet supply or that the request supplies a value
of that names a unit (`World.Unsettled`), so the request gives no rows of it, and every key below its
rows is one it does not supply (`Ctx.Intake`). -/
theorem free_way (hS : Setup c A L) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt (c.widening A L) p i rs) :
    ∀ a y, Key.Matches p a → Segment.position 0 ∈ p → c.req (a ++ y) = none :=
  match h with
  | .root => by intro _ _ _ h0; simp at h0
  | @AInstanceAt.app _ p i j n l e rs hi he hm hp => by
    have ih := free_way hS hi
    intro a y ha h0
    obtain ⟨a1, a2, rfl, ha1, -⟩ := matches_append ha
    have h0' : Segment.position 0 ∈ p := by simpa using h0
    rw [List.append_assoc]
    exact ih a1 (a2 ++ y) ha1 h0'
  | @AInstanceAt.row _ p i r l k D m t rs hi hD hmm hr ht hf hp => by
    have ih := free_way hS hi
    intro a y ha h0
    have hsplit : p ++ [Segment.label l, .position k] = (p ++ [.label l]) ++ [.position k] := by simp
    rw [hsplit] at ha
    obtain ⟨a1, a2, rfl, ha1, ha2⟩ := matches_append ha
    by_cases hp0 : Segment.position 0 ∈ p
    · obtain ⟨b1, b2, rfl, hb1, -⟩ := matches_append ha1
      rw [List.append_assoc, List.append_assoc]
      exact ih b1 (b2 ++ (a2 ++ y)) hb1 hp0
    have hk : k = 0 := by
      rw [hsplit] at h0
      simp only [List.mem_append, List.mem_singleton, Segment.position.injEq, reduceCtorEq,
        or_false] at h0
      rcases h0 with h0 | h0
      · exact absurd h0 hp0
      · exact h0.symm
    subst hk
    have hpl : Segment.position 0 ∉ p ++ [.label l] := by simpa using hp0
    have ha1' := Key.eq_of_matches hpl ha1
    subst ha1'
    obtain ⟨t', rfl, ht'⟩ := matches_one ha2
    obtain ⟨j', rfl, -⟩ := ht'
    have hip := hi.path_eq
    obtain ⟨fb, he, hfb⟩ := rowsRead_given (QueryDepthW.TS.hyp_widening hS _) hi hD hmm hr
    rw [he] at ht
    obtain ⟨-, d, j, rfl, hU⟩ := force_row (given_elem ht hr.1 hfb) hf
    have hj : j = 0 := by
      change i.path ++ [Segment.label l, .position j] = p ++ [.label l, .position 0] at hp
      rw [hip] at hp
      simpa using hp
    obtain ⟨T, hU⟩ := hU hj
    have hkey : (i.frame l).keyOf l = p ++ [.label l] := by
      change i.path ++ [.label l] = _
      rw [hip]
    by_contra hne
    obtain ⟨n, hn, -, -⟩ := hS.intake.2.1 ((p ++ [.label l]) ++ [.position j'] ++ y) p l j' y hne
      (by simp)
    rcases hU with ⟨k', hk', hOk⟩ | ⟨rv, f, hrv, -, hf', -⟩
    · rw [hkey] at hk'
      have := Key.eq_of_matches hpl hk'
      subst this
      have h1 : c.req (p ++ [.label l]) = none := hOk.1
      rw [h1] at hn
      cases hn
    · rw [hkey] at hrv
      have h1 : c.req (p ++ [.label l]) = some rv := hrv
      rw [h1] at hn
      cases hn
      exact names_rows hf'
termination_by structural h

/-- **A reached root is free**: no key below its rows is supplied. -/
theorem free_of_reached (hS : Setup c A L) {R : Key} {dd : Nat}
    (hR : IsRoot (c.widening A L) R dd) (h : Reached (c.widening A L) R dd) : Free c R := by
  obtain ⟨rs, h⟩ := h
  obtain ⟨Φ, l, D, m, hRk, -⟩ := hR
  intro a y ha
  exact free_way hS h a y ha (by rw [hRk]; simp)

/-- In the world of the requests that a plan may accept, no key is supplied: every root is free. -/
theorem free_accepting (R : Key) : Free (c.accepting A L).ctx R := fun _ _ _ => rfl

/-- **`known` of a place of the regions and of the renamed place**: the same key, or the key of a
`given` of the regions, `a ++ b` with `a` a row of one root, which is known at `a' ++ b` for every
row `a'` of the other root at which it has a value; when the roots are reached, so that no key below
their rows is supplied (`free_of_reached`). -/
theorem known_class (hS : Setup c A L) {R1 R2 : Key} {dd : Nat}
    (hc : OneClass (c.widening A L) R1 R2 dd) (hr : Reached (c.widening A L) R1 dd) {π : Place}
    (hπ : oP (Below R1 R2) π) {k : Key} (h : Known c A L π k) :
    Known c A L (rP (swapK R1 R2) π) k ∨
      ∃ Ra Rb x a b, ((Ra = R1 ∧ Rb = R2) ∨ (Ra = R2 ∧ Rb = R1)) ∧ k = a ++ b ∧
        Key.Matches Ra a ∧ Key.Matches x b ∧
        ∀ a', Key.Matches Rb a' → c.HasValue (a' ++ b) →
          Known c A L (rP (swapK R1 R2) π) (a' ++ b) := by
  have hW := wlaws_widening hS hc
  have hf1 := free_of_reached hS hc.root1 hr
  have hf2 := free_of_reached hS hc.root2 (hc.reached.mp hr)
  obtain ⟨⟨ρ, κ, hρ, hcon, hm⟩, hv⟩ := h
  rcases reaches_ren hW hρ hπ with ⟨hρK, hρ'⟩ | hρ'
  · have hcon0 := hcon
    obtain ⟨Φ, l, fb, rfl, hb, -⟩ := hcon0
    have hΦ : oF (Below R1 R2) Φ := hρK
    have hpK := oI_path _ (oF_instance _ hΦ)
    obtain ⟨Ra, Rb, y, hab, hp, he⟩ := swap_cases hpK
    have hp' : (rF (swapK R1 R2) Φ).instance.path = Rb ++ y := by
      rw [rF_instance, rI_path, he]
    have hb' : (rF (swapK R1 R2) Φ).instance.argument l = none := by
      rw [rF_instance, rI_argument, hb]; rfl
    have hd : (rF (swapK R1 R2) Φ).instance.definition = Φ.instance.definition := by simp
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases known_below hS hc.root1 hc.root2 hf1 hp hp' hd hb' hcon hm hv hρ' with h' | h'
      · exact Or.inl h'
      · obtain ⟨x, a, b, rfl, ha, hb, hall⟩ := h'
        exact Or.inr ⟨_, _, x, a, b, Or.inl ⟨rfl, rfl⟩, rfl, ha, hb, hall⟩
    · rcases known_below hS hc.root2 hc.root1 hf2 hp hp' hd hb' hcon hm hv hρ' with h' | h'
      · exact Or.inl h'
      · obtain ⟨x, a, b, rfl, ha, hb, hall⟩ := h'
        exact Or.inr ⟨_, _, x, a, b, Or.inr ⟨rfl, rfl⟩, rfl, ha, hb, hall⟩
  · exact Or.inl ⟨⟨ρ, κ, hρ', hcon, hm⟩, hv⟩

end Known

end Ren

end Lemma.Ir
