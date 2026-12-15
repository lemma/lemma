module
public import Proofs.QueryRenameRoots

/-! What a request of the world may yet supply below two roots of one class is the same
(`WLaws.sup`): a key below a root is a key at a site only through a row of the root, whose site has
the definition of the root (`root_ms`), and the site of the part below is that of the definition
(`site_shift`); whether no application seals a member, whether its `given` has a fallback, and
whether the request supplies the key are read there too (`OpenShift`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

open FramesSitedProof

/-! ## Sites below a row -/

section Sites

variable {P : Program} {ev : Evidence}

theorem site_snoc_inv {p : Key} {s : Segment} {d : Nat} (h : Site P ev (p ++ [s]) d) :
    (∃ n d0 l args, s = .application n ∧ Site P ev p d0 ∧
      ev.application d0 n = some (l, .apply d n args)) ∨
    (∃ p0 lb j d0 D m, p = p0 ++ [.label lb] ∧ s = .position j ∧ Site P ev p0 d0 ∧
      P.definitions[d0]? = some D ∧ D.member lb = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)) ∧ 1 ≤ j) := by
  generalize hq : p ++ [s] = q at h
  cases h with
  | root => simp at hq
  | @app p' d0 n f args hp ha =>
    obtain ⟨rfl, hs⟩ := List.append_inj' hq rfl
    simp only [List.cons.injEq, and_true] at hs
    obtain ⟨l, hl⟩ := ha
    exact Or.inl ⟨n, d0, l, args, hs, hp, hl⟩
  | @row p' d0 lb f j D m hp hD hm hg ht hj =>
    have hq' : p ++ [s] = (p' ++ [.label lb]) ++ [.position j] := by simpa using hq
    obtain ⟨rfl, hs⟩ := List.append_inj' hq' rfl
    simp only [List.cons.injEq, and_true] at hs
    exact Or.inr ⟨p', lb, j, d0, D, m, rfl, hs, hp, hD, hm, hg, ht, hj⟩

theorem last_ne_label {a : Key} {j : Nat} (ha : a.getLast? = some (.position j)) {p0 : Key}
    {lb : Nat} (h : a = p0 ++ [.label lb]) : False := by
  rw [h] at ha
  simp at ha

/-- The site of a path below a row is that of the part below from the definition of the row. -/
theorem site_shift : ∀ (n : Nat) (b : Key), b.length ≤ n → ∀ {a a' : Key} {d d0 j : Nat},
    a.getLast? = some (.position j) → Site P ev (a ++ b) d → Site P ev a d0 → Site P ev a' d0 →
    Site P ev (a' ++ b) d
  | 0, b, hb, a, a', d, d0, j, ha, h, h0, h0' => by
    have : b = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hb)
    subst this
    rw [List.append_nil] at h ⊢
    rw [Site.unique h h0]
    exact h0'
  | n + 1, b, hb, a, a', d, d0, j, ha, h, h0, h0' => by
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, s, rfl⟩
    · exact site_shift 0 [] (le_refl _) ha h h0 h0'
    rw [List.concat_eq_append] at h hb ⊢
    rw [← List.append_assoc] at h ⊢
    have hb0 : b0.length ≤ n := by simp at hb; omega
    rcases site_snoc_inv h with ⟨m, d1, l, args, rfl, h1, hap⟩ |
        ⟨p0, lb, j', d1, D, mm, hp0, rfl, h1, hD, hm, hg, ht, hj⟩
    · exact Site.app (site_shift n b0 hb0 ha h1 h0 h0') ⟨l, hap⟩
    · rcases List.eq_nil_or_concat b0 with rfl | ⟨b1, t, rfl⟩
      · exact (last_ne_label ha (by simpa using hp0)).elim
      rw [List.concat_eq_append, ← List.append_assoc] at hp0
      obtain ⟨rfl, ht'⟩ := List.append_inj' hp0 rfl
      simp only [List.cons.injEq, and_true] at ht'
      subst ht'
      have hb1 : b1.length ≤ n := by simp at hb0; omega
      have := Site.row (site_shift n b1 hb1 ha h1 h0 h0') hD hm hg ht hj
      simpa using this

/-- A path below a row is a site only below a site of the row. -/
theorem site_prefix : ∀ (n : Nat) (b : Key), b.length ≤ n → ∀ {a : Key} {d j : Nat},
    a.getLast? = some (.position j) → Site P ev (a ++ b) d → ∃ d0, Site P ev a d0
  | 0, b, hb, a, d, j, _, h => by
    have : b = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hb)
    subst this
    exact ⟨d, by simpa using h⟩
  | n + 1, b, hb, a, d, j, ha, h => by
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, s, rfl⟩
    · exact ⟨d, by simpa using h⟩
    rw [List.concat_eq_append] at h hb
    rw [← List.append_assoc] at h
    have hb0 : b0.length ≤ n := by simp at hb; omega
    rcases site_snoc_inv h with ⟨m, d1, l, args, rfl, h1, -⟩ |
        ⟨p0, lb, j', d1, D, mm, hp0, rfl, h1, -⟩
    · exact site_prefix n b0 hb0 ha h1
    · rcases List.eq_nil_or_concat b0 with rfl | ⟨b1, t, rfl⟩
      · exact (last_ne_label ha (by simpa using hp0)).elim
      rw [List.concat_eq_append, ← List.append_assoc] at hp0
      obtain ⟨rfl, -⟩ := List.append_inj' hp0 rfl
      have hb1 : b1.length ≤ n := by simp at hb0; omega
      exact site_prefix n b1 hb1 ha h1

end Sites

section Keys

variable {c : Ctx}

theorem site_shift_ev {a a' y : Key} {d d0 j : Nat} (ha : a.getLast? = some (.position j))
    (h : c.evidence.site (a ++ y) = some d) (h0 : c.evidence.site a = some d0)
    (h0' : c.evidence.site a' = some d0) : c.evidence.site (a' ++ y) = some d := by
  have hs := Ctx.sitesRight c
  exact (hs _ _).mpr (site_shift _ y (le_refl _) ha ((hs _ _).mp h) ((hs _ _).mp h0)
    ((hs _ _).mp h0'))

theorem keyOf_split {a y : Key} {j : Nat} (ha : a.getLast? = some (.position j))
    (h : c.evidence.KeyOf c.prog (a ++ y)) :
    ∃ y0 l, y = y0 ++ [.label l] ∧ ∃ d, c.evidence.site (a ++ y0) = some d := by
  obtain ⟨p, l, d, D, m, hk, hs, -⟩ := h
  rcases List.eq_nil_or_concat y with rfl | ⟨y0, t, rfl⟩
  · exact (last_ne_label ha (by simpa using hk)).elim
  rw [List.concat_eq_append, ← List.append_assoc] at hk
  obtain ⟨rfl, ht⟩ := List.append_inj' hk rfl
  simp only [List.cons.injEq, and_true] at ht
  exact ⟨y0, l, by simp [ht], d, hs⟩

theorem sealed_shift {a a' y : Key} {d0 j' l : Nat} (ha' : a'.getLast? = some (.position j')) (h0 : c.evidence.site a = some d0)
    (h0' : c.evidence.site a' = some d0) (h : c.evidence.Sealed (a' ++ y) l) :
    c.evidence.Sealed (a ++ y) l := by
  obtain ⟨q, d, n, f, args, hq, hs, hap, hl⟩ := h
  rcases List.eq_nil_or_concat y with rfl | ⟨y0, t, rfl⟩
  · rw [List.append_nil] at hq
    rw [hq] at ha'
    simp at ha'
  rw [List.concat_eq_append, ← List.append_assoc] at hq
  obtain ⟨rfl, -⟩ := List.append_inj' hq rfl
  have ht : t = .application n := by
    have := List.append_inj' hq rfl
    simpa using this.2
  subst ht
  exact ⟨a ++ y0, d, n, f, args, by simp, site_shift_ev ha' hs h0' h0, hap, hl⟩

theorem keyOf_shift {a a' y : Key} {d0 j j' : Nat} (ha : a.getLast? = some (.position j))
    (ha' : a'.getLast? = some (.position j')) (h0 : c.evidence.site a = some d0)
    (h0' : c.evidence.site a' = some d0) (h : c.evidence.KeyOf c.prog (a ++ y)) :
    c.evidence.KeyOf c.prog (a' ++ y) := by
  obtain ⟨y0, l, rfl, -⟩ := keyOf_split ha h
  obtain ⟨p, l', d, D, m, hk, hs, hD, hm, hg, hsup, hns⟩ := h
  rw [← List.append_assoc] at hk
  obtain ⟨rfl, hl⟩ := List.append_inj' hk rfl
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  exact ⟨a' ++ y0, l, d, D, m, by simp, site_shift_ev ha hs h0 h0', hD, hm, hg, hsup,
    fun hse => hns (sealed_shift ha' h0 h0' hse)⟩

theorem keyOfNoFallback_shift {a a' y : Key} {d0 j : Nat} (ha : a.getLast? = some (.position j))
    (h0 : c.evidence.site a = some d0) (h0' : c.evidence.site a' = some d0)
    (h : c.evidence.KeyOfNoFallback c.prog (a ++ y)) :
    c.evidence.KeyOfNoFallback c.prog (a' ++ y) := by
  obtain ⟨p, l, d, D, m, hk, hs, hD, hm, he⟩ := h
  rcases List.eq_nil_or_concat y with rfl | ⟨y0, t, rfl⟩
  · exact (last_ne_label ha (by simpa using hk)).elim
  rw [List.concat_eq_append, ← List.append_assoc] at hk
  obtain ⟨rfl, ht⟩ := List.append_inj' hk rfl
  simp only [List.cons.injEq, and_true] at ht
  subst ht
  exact ⟨a' ++ y0, l, d, D, m, by simp, site_shift_ev ha hs h0 h0', hD, hm, he⟩

end Keys

/-! ## Keys that a key stands for, joined -/

theorem matches_join {a a' b b' : Key} (ha : Key.Matches a a') (hb : Key.Matches b b') :
    Key.Matches (a ++ b) (a' ++ b') := by
  unfold Key.Matches at ha hb ⊢
  induction ha with
  | nil => simpa using hb
  | cons hs _ ih => exact List.Forall₂.cons hs ih

theorem matches_last {a a' : Key} {j : Nat} (ha : Key.Matches a a')
    (hl : a.getLast? = some (.position j)) : ∃ j', a'.getLast? = some (.position j') := by
  rcases List.eq_nil_or_concat a with rfl | ⟨a0, s, rfl⟩
  · simp at hl
  rw [List.concat_eq_append] at ha hl
  simp at hl
  subst hl
  obtain ⟨x, y, rfl, -, hy⟩ := matches_append ha
  obtain ⟨t, rfl, ht⟩ := matches_one hy
  obtain ⟨j', rfl⟩ := seg_pos ht
  exact ⟨j', by simp⟩

/-! ## A root has a row at a site -/

theorem root_ms {w : World} {R : Key} {dd : Nat} (h : IsRoot w R dd) : MS w.ctx.evidence dd R := by
  obtain ⟨Φ, l, D, m, rfl, hF, hD, hm, hT, -⟩ := h
  have := ms_row (i := Φ.instance) hF hD hm hT 0
  simpa [Frame.keyOf] using this

theorem names_rows {n : Nat} {f : Key × Nat × Nat × Int} (h : ReqVal.Names (.rows n) f) : False := by
  cases h

theorem shape_rows {c : Ctx} {d l dd : Nat} {T : Ty} {rv : ReqVal}
    (hT : T = .list (.inst {dd}) ∨ T = .list (.row dd)) (h : Shape c d l T rv) : ∃ n, rv = .rows n := by
  cases h with
  | list he _ =>
    rcases hT with h | h <;> (injection h with h; rw [h] at he; simp [Elem.NoInstance] at he)
  | rowsInst => exact ⟨_, rfl⟩
  | rowsRow => exact ⟨_, rfl⟩
  | _ => rcases hT with h | h <;> cases h

/-- A root has a row at a site of the definition of the root, at a key that the world may supply
and then the position `1`. -/
theorem root_site {w : World} {R : Key} {dd : Nat} (h : IsRoot w R dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) :
    ∃ k0, w.Open k0 ∧ Key.Matches R (k0 ++ [.position 1]) ∧
      w.ctx.evidence.site (k0 ++ [.position 1]) = some dd := by
  obtain ⟨Φ, l, D, m, rfl, hF, hD, hm, hT, hU⟩ := h
  rcases hU with ⟨k, hk, hOk⟩ | ⟨rv, f, -, hsh, hf, -⟩
  · refine ⟨k, hOk, ?_, ?_⟩
    · exact matches_join hk (by simp [Key.Matches, Segment.Matches])
    · obtain ⟨p, l', d', D', m', hkp, hs, hD', hm', hg, -⟩ := hO k hOk
      obtain ⟨a, b, rfl, ha, hb⟩ := matches_append (show Key.Matches
        (Φ.instance.path ++ [.label l]) k from hk)
      obtain ⟨t, rfl, ht⟩ := matches_one hb
      have htl := seg_label ht
      subst htl
      obtain ⟨rfl, hl⟩ := List.append_inj' hkp rfl
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
      subst hl
      have hd : d' = Φ.instance.definition := hF a ha d' hs
      subst hd
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      have hs' := Ctx.sitesRight w.ctx
      refine (hs' _ _).mpr ?_
      have := Site.row ((hs' _ _).mp hs) hD hm hg (show m.ty = .list (.inst {dd}) ∨
        m.ty = .list (.row dd) from hT) (le_refl 1)
      simpa using this
  · obtain ⟨n, rfl⟩ := shape_rows hT hsh
    exact (names_rows hf).elim

/-! ## What the world may supply below a row -/

/-- What a world may supply at a key below a row is what it may supply at the same key below a
row of the same site that it may give. -/
def OpenShift (w : World) : Prop :=
  ∀ (a a' y : Key) (d j j' : Nat), a.getLast? = some (.position j) →
    a'.getLast? = some (.position j') → w.ctx.evidence.site a = some d →
    w.ctx.evidence.site a' = some d → (∃ k0, a' = k0 ++ [.position 1] ∧ w.Open k0) →
    w.Open (a ++ y) → w.Open (a' ++ y)

theorem openShift_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) : OpenShift (c.wideningCh A L Ch) := by
  intro a a' y d j j' ha ha' h0 h0' ⟨k0, hk0, hO0⟩ hO
  obtain ⟨-, hnf, hko⟩ := hO
  refine ⟨?_, keyOfNoFallback_shift ha h0 h0' hnf, keyOf_shift ha ha' h0 h0' hko⟩
  obtain ⟨hr0, -, hk0o⟩ := hO0
  obtain ⟨p, l, -, -, -, rfl, -⟩ := hk0o
  by_contra hne
  have := hS.intake.2.1 (a' ++ y) p l 1 y hne (by rw [hk0]; simp)
  obtain ⟨n, hn, -⟩ := this
  change c.req (p ++ [.label l]) = none at hr0
  rw [hr0] at hn
  cases hn

theorem openShift_accepting {c : Ctx} {A : Annotations} {L : Limits} (Ch : Place → Prop) :
    OpenShift (c.acceptingCh A L Ch) := by
  intro a a' y d j j' ha ha' h0 h0' _ hO
  exact keyOf_shift ha ha' h0 h0' hO

/-- **What a world may supply below a root it may supply below a root of the same definition.** -/
theorem supplies_shift {w : World} {R1 R2 : Key} {dd : Nat} (h1 : IsRoot w R1 dd)
    (h2 : IsRoot w R2 dd) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hsh : OpenShift w) {x : Key} {l : Nat}
    (h : ∃ k, Key.Matches (R1 ++ x ++ [.label l]) k ∧ w.Open k) :
    ∃ k, Key.Matches (R2 ++ x ++ [.label l]) k ∧ w.Open k := by
  obtain ⟨k, hk, hOk⟩ := h
  rw [List.append_assoc] at hk
  obtain ⟨a, y, rfl, ha, hy⟩ := matches_append hk
  obtain ⟨j, hj⟩ := matches_last ha h1.last
  obtain ⟨y0, l0, rfl, d, hd⟩ := keyOf_split hj (hO _ hOk)
  have hs := Ctx.sitesRight w.ctx
  obtain ⟨d1, hd1⟩ := site_prefix _ y0 (le_refl _) hj ((hs _ _).mp hd)
  have hd1' : d1 = dd := root_ms h1 a ha d1 ((hs _ _).mpr hd1)
  subst hd1'
  obtain ⟨k0, hO0, hm0, hs0⟩ := root_site h2 hO
  refine ⟨(k0 ++ [.position 1]) ++ (y0 ++ [.label l0]), ?_, ?_⟩
  · rw [List.append_assoc]
    exact matches_join hm0 hy
  · exact hsh a _ _ d1 j 1 hj (by simp) ((hs _ _).mpr hd1) hs0 ⟨k0, rfl, hO0⟩ hOk

/-- **`WLaws.sup` for the swap of two roots of one class.** -/
theorem sup_swap {w : World} {R1 R2 : Key} {dd : Nat} (hr1 : IsRoot w R1 dd) (hr2 : IsRoot w R2 dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) (hsh : OpenShift w)
    (Φ : Frame) (l : Nat) (hΦ : oF (Below R1 R2) Φ) (hs : w.Supplies Φ l) :
    w.Supplies (rF (swapK R1 R2) Φ) l := by
  have hp := oI_path (Below R1 R2) (oF_instance (Below R1 R2) hΦ)
  unfold World.Supplies Frame.keyOf at hs ⊢
  rw [rF_instance, rI_path]
  by_cases h1 : R1 <+: Φ.instance.path
  · obtain ⟨x, hx⟩ := h1
    rw [← hx] at hs ⊢
    rw [swap_one (List.prefix_append _ _), List.drop_left]
    exact supplies_shift hr1 hr2 hO hsh hs
  · rcases hp with hp | hp
    · exact absurd hp h1
    obtain ⟨x, hx⟩ := hp
    rw [← hx] at hs h1 ⊢
    rw [swap_two h1 (List.prefix_append _ _), List.drop_left]
    exact supplies_shift hr2 hr1 hO hsh hs

end Ren

end Lemma.Ir
