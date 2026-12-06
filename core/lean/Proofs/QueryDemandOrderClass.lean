module
public import Proofs.QueryDemand
public import Proofs.QueryRenameSup

/-! Classes of roots (part B3b):

- the site check: a key is at a site (`Sited`, a match with a site) exactly when the key with every
  position `0` made `1` is a site (`sited_iff`), the check of `class_root` (`zero_to_one`); both have
  the same definition (`site_zeroToOne`);
- the definition of a root is fixed by the root: it is that of the site of the root with its
  positions `0` made `1` (`isRoot_site`, `isRoot_unique`), so `OneClass` is an equivalence
  (`oneClass_refl`, `OneClass.symm`, `oneClass_trans`);
- two roots are of one class exactly when the key of `class_root` (the definition of the site, the
  rows, whether `AInstanceAt` reaches the row) is the same (`oneClass_iff`);
- the first root met of each class (`firstMet`, the table `classes` of `World`, which keeps the
  first value inserted at a key) is a `ClassChoice` when every root met is a root
  (`firstMet_choice`); for a class that the run does not meet it is a root of the class that can
  stand for it (`Strong`) when there is one, chosen by rows (`pick`, `repAt`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The site check -/

/-- A key with every position `0` made `1` (`canon.rs` `zero_to_one`). -/
def zeroToOne (k : Key) : Key :=
  k.map fun s => if s = .position 0 then .position 1 else s

theorem seg_zeroToOne (s : Segment) :
    Segment.Matches s (if s = .position 0 then .position 1 else s) := by
  rcases s with l | n | j
  · simp [Segment.Matches]
  · simp [Segment.Matches]
  · rcases j with _ | j
    · simp [Segment.Matches]
    · simp [Segment.Matches]

/-- A key matches itself with every position `0` made `1`. -/
theorem matches_zeroToOne (k : Key) : Key.Matches k (zeroToOne k) := by
  induction k with
  | nil => exact List.Forall₂.nil
  | cons s k ih => exact List.Forall₂.cons (seg_zeroToOne s) ih

/-- The split of a match with a key that ends in a part. -/
theorem matches_snoc_right {k p : Key} {x : Segment} (h : Key.Matches k (p ++ [x])) :
    ∃ k0 s, k = k0 ++ [s] ∧ Key.Matches k0 p ∧ Segment.Matches s x := by
  have hl : k.length = p.length + 1 := by
    have := List.Forall₂.length_eq h
    simpa using this
  rcases List.eq_nil_or_concat k with rfl | ⟨k0, s, rfl⟩
  · simp at hl
  rw [List.concat_eq_append] at h hl ⊢
  obtain ⟨a', b', he, ha, hb⟩ := matches_append h
  obtain ⟨t, rfl, ht⟩ := matches_one hb
  have hla : a'.length = p.length := by
    have := List.Forall₂.length_eq ha
    simp at hl
    omega
  obtain ⟨rfl, hx⟩ := List.append_inj' he.symm (by simp)
  simp only [List.cons.injEq, and_true] at hx
  subst hx
  exact ⟨k0, s, rfl, ha, ht⟩

/-- **A key that matches a site is a site with its positions `0` made `1`, of the same
definition.** -/
theorem site_zeroToOne {P : Program} {ev : Evidence} {q : Key} {d : Nat} (h : Site P ev q d) :
    ∀ k, Key.Matches k q → Site P ev (zeroToOne k) d := by
  induction h with
  | root =>
    intro k hk
    rw [matches_nil' hk]
    exact .root
  | @app p d n f args hs ha ih =>
    intro k hk
    obtain ⟨k0, s, rfl, hk0, hs'⟩ := matches_snoc_right hk
    have : s = .application n := by
      rcases s with l | n' | j
      · simp [Segment.Matches] at hs'
      · simpa [Segment.Matches] using hs'
      · rcases j with _ | j
        · obtain ⟨_, h1, -⟩ := hs'; cases h1
        · simp [Segment.Matches] at hs'
    subst this
    have := Site.app (ih k0 hk0) ha
    simpa [zeroToOne] using this
  | @row p d0 l f j D m hs hD hm hg ht hj ih =>
    intro k hk
    have hk' : Key.Matches k ((p ++ [.label l]) ++ [.position j]) := by simpa using hk
    obtain ⟨k1, s2, rfl, hk1, hs2⟩ := matches_snoc_right hk'
    obtain ⟨k0, s1, rfl, hk0, hs1⟩ := matches_snoc_right hk1
    have h1 : s1 = .label l := by
      rcases s1 with l' | n' | j'
      · simpa [Segment.Matches] using hs1
      · simp [Segment.Matches] at hs1
      · rcases j' with _ | j'
        · obtain ⟨_, h1, -⟩ := hs1; cases h1
        · simp [Segment.Matches] at hs1
    subst h1
    obtain ⟨j2, hz, hj2⟩ : ∃ j2, (if s2 = .position 0 then Segment.position 1 else s2) =
        .position j2 ∧ 1 ≤ j2 := by
      rcases s2 with l' | n' | j'
      · simp [Segment.Matches] at hs2
      · simp [Segment.Matches] at hs2
      · rcases j' with _ | j'
        · exact ⟨1, by simp, le_refl 1⟩
        · have : j' + 1 = j := by simpa [Segment.Matches] using hs2
          exact ⟨j' + 1, by simp, by omega⟩
    have := Site.row (ih k0 hk0) hD hm hg ht hj2
    simpa [zeroToOne, hz] using this
where
  matches_nil' {k : Key} (h : Key.Matches k []) : k = [] := by
    cases h
    rfl

/-- **The site check of `class_root` is `Sited`**: a key matches a site exactly when the key with
its positions `0` made `1` is one. -/
theorem sited_iff {k : Key} : Sited w k ↔ ∃ d, w.ctx.evidence.site (zeroToOne k) = some d := by
  constructor
  · rintro ⟨q, d, hm, hs⟩
    exact ⟨d, (Ctx.sitesRight w.ctx _ _).mpr
      (site_zeroToOne ((Ctx.sitesRight w.ctx _ _).mp hs) k hm)⟩
  · rintro ⟨d, hs⟩
    exact ⟨_, d, matches_zeroToOne k, hs⟩

/-- Every site that a key matches has the definition of the site of the key made `1`. -/
theorem site_matches_eq {k q : Key} {d d' : Nat} (hm : Key.Matches k q)
    (hs : w.ctx.evidence.site q = some d) (hs' : w.ctx.evidence.site (zeroToOne k) = some d') :
    d = d' := by
  have := (Ctx.sitesRight w.ctx _ _).mpr (site_zeroToOne ((Ctx.sitesRight w.ctx _ _).mp hs) k hm)
  rw [hs'] at this
  cases this
  rfl

/-! ## The definition of a root -/

/-- **A root is at the site of its key made `1`, of its definition.** -/
theorem isRoot_site (E : Env w A L) {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    w.ctx.evidence.site (zeroToOne R) = some dd := by
  obtain ⟨k0, -, hm, hs⟩ := root_site h E.openKey
  exact (Ctx.sitesRight w.ctx _ _).mpr (site_zeroToOne ((Ctx.sitesRight w.ctx _ _).mp hs) R hm)

/-- **The definition of a root is fixed by the root.** -/
theorem isRoot_unique (E : Env w A L) {R : Key} {dd dd' : Nat} (h : IsRoot w R dd)
    (h' : IsRoot w R dd') : dd = dd' := by
  have h1 := isRoot_site E h
  rw [isRoot_site E h'] at h1
  cases h1
  rfl

theorem oneClass_refl {R : Key} {dd : Nat} (h : IsRoot w R dd) : OneClass w R R dd :=
  ⟨h, h, rfl, Iff.rfl⟩

theorem oneClass_trans (E : Env w A L) {R1 R2 R3 : Key} {dd dd' : Nat}
    (h12 : OneClass w R1 R2 dd) (h23 : OneClass w R2 R3 dd') : OneClass w R1 R3 dd := by
  have he := isRoot_unique E h12.root2 h23.root1
  subst he
  exact ⟨h12.root1, h23.root2, h12.rows.trans h23.rows, h12.reached.trans h23.reached⟩

/-! ## The key of a class -/

/-- The key of the class of a root in `class_root`: the definition of its site made `1`, its rows,
and whether `AInstanceAt` reaches its row (`root_reached`). -/
def SameKey (w : World) (R R' : Key) : Prop :=
  w.ctx.evidence.site (zeroToOne R) = w.ctx.evidence.site (zeroToOne R') ∧
    Key.rows R = Key.rows R' ∧
    ∀ d, w.ctx.evidence.site (zeroToOne R) = some d → (Ren.Reached w R d ↔ Ren.Reached w R' d)

theorem sameKey_refl (R : Key) : SameKey w R R := ⟨rfl, rfl, fun _ _ => Iff.rfl⟩

theorem sameKey_symm {R R' : Key} (h : SameKey w R R') : SameKey w R' R :=
  ⟨h.1.symm, h.2.1.symm, fun d hd => (h.2.2 d (h.1.trans hd)).symm⟩

theorem sameKey_trans {R1 R2 R3 : Key} (h12 : SameKey w R1 R2) (h23 : SameKey w R2 R3) :
    SameKey w R1 R3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
    fun d hd => (h12.2.2 d hd).trans (h23.2.2 d (h12.1.symm.trans hd))⟩

/-- **Two roots are of one class exactly when `class_root` gives them the same key.** -/
theorem oneClass_iff (E : Env w A L) {R R' : Key} {dd dd' : Nat} (h : IsRoot w R dd)
    (h' : IsRoot w R' dd') : OneClass w R R' dd ↔ SameKey w R R' := by
  have hs := isRoot_site E h
  have hs' := isRoot_site E h'
  constructor
  · intro hc
    have he := isRoot_unique E hc.root2 h'
    subst he
    refine ⟨hs.trans hs'.symm, hc.rows, fun d hd => ?_⟩
    rw [hs] at hd
    cases hd
    exact hc.reached
  · intro hk
    have he : dd = dd' := by
      have := hk.1
      rw [hs, hs'] at this
      cases this
      rfl
    subst he
    exact ⟨h, h', hk.2.1, hk.2.2 dd hs⟩

/-! ## The first root met of each class -/

/-- A shorter root on a root has fewer rows. -/
theorem rows_take_root {x : Key} {dd n : Nat} (hx : IsRoot w x dd) (hn : RootAt x n)
    (hlt : n < x.length) : Key.rows (x.take n) < Key.rows x := by
  obtain ⟨q, l, rfl⟩ := hx.shape
  have hq : n ≤ q.length := by
    by_contra hc
    have he : n - 1 = q.length := by simp at hlt; omega
    obtain ⟨-, l', -, hp⟩ := hn
    rw [he, List.getElem?_append_right (le_refl _)] at hp
    simp at hp
  rw [List.take_append_of_le_length hq, QueryFinitePattern.finP_rows_row]
  have := rows_le_prefix (List.take_prefix n q)
  omega

/-- A root that can stand for the class of `R`: a root of the class whose roots are roots and,
but itself, their own representatives under `f`. -/
def Strong (w : World) (f : Key → Key) (R x : Key) : Prop :=
  (∃ dd, IsRoot w x dd) ∧ SameKey w R x ∧ (∀ n, RootAt x n → ∃ dd, IsRoot w (x.take n) dd) ∧
    ∀ n, RootAt x n → n < x.length → f (x.take n) = x.take n

/-- Some root of the class of `R`. -/
def Weak (w : World) (R x : Key) : Prop := (∃ dd, IsRoot w x dd) ∧ SameKey w R x

/-- The representative of `R`, given the representatives `f` of the roots with fewer rows: the first
root met with its key (the table `classes` keeps the first value inserted at a key); for a class
that the run does not meet, a root of the class that can stand for it under `f` when there is one,
else some root of it. -/
noncomputable def pick (w : World) (met : List Key) (f : Key → Key) (R : Key) : Key :=
  match met.find? (fun x => decide (SameKey w R x)) with
  | some x => x
  | none => if ∃ x, Strong w f R x then Classical.epsilon (Strong w f R)
      else Classical.epsilon (Weak w R)

/-- The representatives of the roots with fewer rows than `k`. -/
noncomputable def repAt (w : World) (met : List Key) : Nat → Key → Key
  | 0, R => R
  | k + 1, R => pick w met (repAt w met k) R

/-- The choice of `class_root`: the first root of the roots met, in the order met, with the key of
the class; for a class that the run does not meet, a root of it (`pick`). -/
noncomputable def firstMet (w : World) (met : List Key) (R : Key) : Key :=
  repAt w met (Key.rows R + 1) R

theorem strong_congr {f g : Key → Key} {R : Key} (h : ∀ y, Key.rows y < Key.rows R → f y = g y) :
    Strong w f R = Strong w g R := by
  funext x
  apply propext
  have key : ∀ (f g : Key → Key), (∀ y, Key.rows y < Key.rows R → f y = g y) →
      Strong w f R x → Strong w g R x := by
    rintro f g h ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun n hn hlt => ?_⟩
    obtain ⟨dd, hx⟩ := h1
    have hr := rows_take_root hx hn hlt
    rw [← h2.2.1] at hr
    rw [← h _ hr]
    exact h4 n hn hlt
  exact ⟨key f g h, key g f fun y hy => (h y hy).symm⟩

theorem pick_congr {met : List Key} {f g : Key → Key} {R : Key}
    (h : ∀ y, Key.rows y < Key.rows R → f y = g y) : pick w met f R = pick w met g R := by
  unfold pick
  rw [strong_congr h]

theorem repAt_stable (met : List Key) : ∀ r R, Key.rows R = r → ∀ k k', r < k → r < k' →
    repAt w met k R = repAt w met k' R := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro R hR k k' hk hk'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    exact pick_congr fun y hy => ih _ (hR ▸ hy) y rfl j j' (by omega) (by omega)

/-- The representative of a root is `pick` under the representatives themselves. -/
theorem firstMet_unfold (met : List Key) (R : Key) :
    firstMet w met R = pick w met (firstMet w met) R := by
  show pick w met (repAt w met (Key.rows R)) R = _
  exact pick_congr fun y hy => repAt_stable met _ y rfl _ _ hy (by omega)

theorem sameKey_pred {R R' : Key} (h : SameKey w R R') :
    (fun x => decide (SameKey w R x)) = (fun x => decide (SameKey w R' x)) := by
  funext x
  have : SameKey w R x ↔ SameKey w R' x :=
    ⟨fun hx => sameKey_trans (sameKey_symm h) hx, fun hx => sameKey_trans h hx⟩
  simp [this]

theorem firstMet_same {met : List Key} {R R' : Key} (h : SameKey w R R') :
    firstMet w met R = firstMet w met R' := by
  rw [firstMet_unfold, firstMet_unfold (R := R')]
  have hx : ∀ x, SameKey w R x ↔ SameKey w R' x := fun x =>
    ⟨fun hx => sameKey_trans (sameKey_symm h) hx, fun hx => sameKey_trans h hx⟩
  have hs : Strong w (firstMet w met) R = Strong w (firstMet w met) R' := by
    funext x
    simp only [Strong, hx]
  have hw : Weak w R = Weak w R' := by
    funext x
    simp only [Weak, hx]
  unfold pick
  rw [sameKey_pred h, hs, hw]

/-- The representative of a class that the run meets is the first root met with its key. -/
theorem firstMet_find {met : List Key} {R x : Key}
    (h : met.find? (fun y => decide (SameKey w R y)) = some x) : firstMet w met R = x := by
  rw [firstMet_unfold]
  unfold pick
  rw [h]

/-- The representative of a class that the run does not meet, when a root can stand for it. -/
theorem firstMet_strong {met : List Key} {R x : Key}
    (h : met.find? (fun y => decide (SameKey w R y)) = none) (hx : Strong w (firstMet w met) R x) :
    Strong w (firstMet w met) R (firstMet w met R) := by
  rw [firstMet_unfold]
  unfold pick
  rw [h]
  simp only
  split_ifs with hs
  · exact Classical.epsilon_spec hs
  · exact absurd ⟨x, hx⟩ hs

/-- The representative is a root of the class. -/
theorem firstMet_spec {met : List Key} (hmet : ∀ R ∈ met, ∃ dd, IsRoot w R dd)
    {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    (∃ dd', IsRoot w (firstMet w met R) dd') ∧ SameKey w R (firstMet w met R) := by
  rw [firstMet_unfold]
  unfold pick
  split
  · rename_i R' hR'
    have hmem := List.mem_of_find?_eq_some hR'
    have hk := List.find?_some hR'
    exact ⟨hmet R' hmem, of_decide_eq_true hk⟩
  · split_ifs with hs
    · have := Classical.epsilon_spec hs
      exact ⟨this.1, this.2.1⟩
    · exact Classical.epsilon_spec (p := Weak w R) ⟨R, ⟨dd, h⟩, sameKey_refl R⟩

/-- **The first root met of each class is a `ClassChoice`**, when every root met is a root. -/
theorem firstMet_choice (E : Env w A L) {met : List Key}
    (hmet : ∀ R ∈ met, ∃ dd, IsRoot w R dd) : ClassChoice w (firstMet w met) where
  rep R dd h := by
    obtain ⟨⟨dd', h'⟩, hk⟩ := firstMet_spec hmet h
    exact (oneClass_iff E h h').mpr hk
  one R R' dd h := by
    have hk := (oneClass_iff E h.root1 h.root2).mp h
    exact (firstMet_same hk).symm

/-- The first root met of a class that the run meets is the first of the roots met with its key. -/
theorem firstMet_met {met : List Key} {R : Key} (hR : ∃ x ∈ met, SameKey w R x) :
    met.find? (fun x => decide (SameKey w R x)) = some (firstMet w met R) := by
  cases hf : met.find? (fun x => decide (SameKey w R x)) with
  | some x => rw [firstMet_find hf]
  | none =>
    obtain ⟨x, hx, hk⟩ := hR
    have := List.find?_eq_none.mp hf x hx
    simp [hk] at this

/-! ## `must` -/

/-- **The canonical places of what `must` asks for are finitely many.** -/
theorem mustCanon_finite {ch : Key → Key} (E : Env w A L) (hch : ClassChoice w ch) {π₀ : Place}
    (hg : GoodP w A π₀) :
    {π | ∃ σ, MustDem w ch π₀ σ ∧ Canon w ch 0 σ π}.Finite := by
  refine ((mustDem_finite E hch hg).biUnion fun σ _ => canon_finite (w := w) (ch := ch) 0 σ).subset ?_
  rintro π ⟨σ, hσ, hc⟩
  exact Set.mem_biUnion hσ hc

end Demand

end Lemma.Ir
