module
public import Proofs.QueryDemandOrderClass

/-! G3 `demand_wf` (part B3b): the "needs itself" panics of `World::ensure` and of `must` are
unreachable.

`ensure` keeps a stack of places under way (`waiting`); a place under way asks for a place
(`push_need`) by one step of `EnsureStep`: its canonical place, when it is not its own
(`advance`, `Err(c)`); a place on the walk to a root that canonicalizing it meets
(`class_root`, `root_reached`); or, for a place that is its own canonical place, a place its record
demands (`compute`). The places under way are a chain of such steps, so the panic needs a cycle.
Every step goes down in `ν` (`step_props`), but for the step to the canonical place, which keeps `ν`
and ends at a place that is its own canonical place (`canon_idem`), from which every step goes down.
So there is no cycle (`ensure_acyclic`).

`must` keeps a stack of canonical places; one asks for the canonical place of a place that its rules
need (`push_needs`), which is lower in `μ` (`mustNeeds_props`, `canon_props`): no cycle
(`must_acyclic`).

That a canonical place is its own canonical place needs that the roots of a representative are
their own representatives (`RepsFixed`): the first root met of a class is met after the roots on its
path, outermost first, so this holds of the choice of `class_root`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key} {π₀ : Place}

/-! ## A canonical place is its own canonical place -/

/-- The roots on the key of the representative of a root met (`M`) are their own
representatives. -/
def RepsFixed (w : World) (ch : Key → Key) (M : Key → Prop) : Prop :=
  ∀ R dd, M R → IsRoot w R dd → ∀ n, RootAt (ch R) n → n < (ch R).length →
    ch ((ch R).take n) = (ch R).take n

/-- Every root on a key longer than `t` is at a site and its own representative. -/
def FixedFrom (w : World) (ch : Key → Key) (t : Nat) (k : Key) : Prop :=
  ∀ n, RootAt k n → t < n → Sited w (k.take n) ∧ ch (k.take n) = k.take n

/-- A place all of whose roots longer than `t` are fixed is its own canonical place from `t` on. -/
theorem canon_self (m : Nat) : ∀ (t : Nat) (π : Place), (Place.path π).length - t ≤ m →
    FixedFrom w ch t (Place.path π) → Canon w ch t π π := by
  induction m with
  | zero =>
    intro t π hm hfx
    exact Canon.stop fun n hr => by
      have := hr.le_length
      omega
  | succ m ih =>
    intro t π hm hfx
    by_cases hex : ∃ n, RootAt (Place.path π) n ∧ t < n
    · have hn : RootAt (Place.path π) (Nat.find hex) ∧ t < Nat.find hex := Nat.find_spec hex
      have hf : FirstRoot (Place.path π) t (Nat.find hex) :=
        ⟨hn.1, hn.2, fun n' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
      obtain ⟨hs, hfix⟩ := hfx _ hn.1 hn.2
      have hlen := hn.1.le_length
      refine Canon.swap hf hs (fun hne => absurd hfix hne) (fun hne => absurd hfix hne) ?_
      rw [next_self hfix, hfix, List.length_take, min_eq_left hlen]
      exact ih _ π (by omega) fun n' h1 h2 => hfx n' h1 (by omega)
    · exact Canon.stop fun n hr => by
        by_contra hlt
        exact hex ⟨n, hr, by omega⟩

theorem rootAt_append {k x : Key} {n : Nat} (hn : n ≤ k.length) :
    RootAt (k ++ x) n ↔ RootAt k n := by
  unfold RootAt
  constructor
  · rintro ⟨h2, l, hl, hp⟩
    refine ⟨h2, l, ?_, ?_⟩
    · rwa [List.getElem?_append_left (by omega)] at hl
    · rwa [List.getElem?_append_left (by omega)] at hp
  · rintro ⟨h2, l, hl, hp⟩
    refine ⟨h2, l, ?_, ?_⟩
    · rwa [List.getElem?_append_left (by omega)]
    · rwa [List.getElem?_append_left (by omega)]

theorem boundary_root {k : Key} {n : Nat} (h : RootAt k n) : Boundary (k.take n) := by
  obtain ⟨q, l, hq⟩ := h.take
  rw [hq]
  exact Or.inr (Or.inr ⟨0, by simp⟩)

/-- What canonicalizing a place whose roots up to `s` are fixed ends at: a place all of whose roots
are fixed. -/
theorem canon_fixed (E : Env w A L) (hch : ClassChoice w ch) {M : Key → Prop}
    (hfx : RepsFixed w ch M) {s : Nat} {π c : Place} (h : Canon w ch s π c) :
    (∀ R, Meets w ch s π R → M R) →
    (∀ n, RootAt (Place.path π) n → n ≤ s →
      Sited w ((Place.path π).take n) ∧ ch ((Place.path π).take n) = (Place.path π).take n) →
    FixedFrom w ch 0 (Place.path c) := by
  induction h with
  | stop hst =>
    intro _ hI n hr _
    exact hI n hr (hst n hr)
  | @swap s n π π' hf hs hr hb h ih =>
    intro hM hI
    have hM' : ∀ R, Meets w ch _ _ R → M R := fun R hm => hM R (Meets.next hf hs hr hb hm)
    have hn := hf.1.le_length
    by_cases he : ch ((Place.path π).take n) = (Place.path π).take n
    · rw [next_self he] at ih hM'
      rw [he, List.length_take, min_eq_left hn] at ih hM'
      refine ih hM' fun n' hr' hle => ?_
      by_cases hle' : n' ≤ s
      · exact hI n' hr' hle'
      by_cases heq : n' = n
      · subst heq
        exact ⟨hs, he⟩
      · exact absurd (hf.2.2 n' hr' (by omega)) (by omega)
    · rw [next_swap he] at ih hM'
      obtain ⟨dd, hrr⟩ := hr he
      have hO := hch.rep _ dd hrr
      have hR2 := hO.root2
      have hpath : Place.path (rP (swapK ((Place.path π).take n) (ch ((Place.path π).take n))) π) =
          ch ((Place.path π).take n) ++ (Place.path π).drop n := by
        rw [path_rP, swap_one (List.take_prefix _ _), List.length_take, min_eq_left hn]
      rw [hpath] at ih
      have hMR : M ((Place.path π).take n) := hM _ (Meets.here hf hs)
      refine ih hM' fun n' hr' hle => ?_
      have hr'' := (rootAt_append hle).mp hr'
      rw [List.take_append_of_le_length hle]
      refine ⟨?_, ?_⟩
      · have hS : Sited w (ch ((Place.path π).take n)) := sited_iff.mpr ⟨dd, isRoot_site E hR2⟩
        have := sited_prefix (a := (ch ((Place.path π).take n)).take n')
          (b := (ch ((Place.path π).take n)).drop n') (by rw [List.take_append_drop]; exact hS)
          (boundary_root hr'')
        exact this
      · rcases Nat.lt_or_ge n' (ch ((Place.path π).take n)).length with hlt | hge
        · exact hfx _ dd hMR hrr n' hr'' hlt
        · have heq : n' = (ch ((Place.path π).take n)).length := by omega
          rw [heq, List.take_length]
          exact hch.one _ _ dd hO

/-- **A canonical place is its own canonical place**, when the roots met are of `M`. -/
theorem canon_idem (E : Env w A L) (hch : ClassChoice w ch) {M : Key → Prop}
    (hfx : RepsFixed w ch M) {ρ c : Place} (h : Canon w ch 0 ρ c)
    (hM : ∀ R, Meets w ch 0 ρ R → M R) : Canon w ch 0 c c :=
  canon_self _ 0 c (le_refl _) (canon_fixed E hch hfx h hM fun n hr hle => by
    have := hr.1
    omega)

/-! ## The steps of `ensure` -/

/-- One request of `ensure`, run from the entry `π₀`, for a place under way: its canonical place,
when it is not its own; a place on the walk to a root that canonicalizing it meets; or, for its own
canonical place, a place its record demands. Only a place that `query` asks for is canonicalized
(`advance`, `canonicalize`): the canonical place of another has its canonical place set to itself
(`self.canon[c] = Some(c)`). -/
inductive EnsureStep (w : World) (ch : Key → Key) (π₀ : Place) : Place → Place → Prop where
  | canon {ρ c : Place} (hρ : DemRaw w ch π₀ ρ) (h : Canon w ch 0 ρ c) (hne : c ≠ ρ) :
      EnsureStep w ch π₀ ρ c
  | walk {ρ σ : Place} {R : Key} (hρ : DemRaw w ch π₀ ρ) (h : Meets w ch 0 ρ R)
      (hw : WalkDem w (ToRoot R) σ) : EnsureStep w ch π₀ ρ σ
  | demand {ρ σ : Place} (h : Canon w ch 0 ρ ρ) (hd : Demands w ρ σ) : EnsureStep w ch π₀ ρ σ

theorem ν_eq {π π' : Place} (hl : LeafW w π' ↔ LeafW w π) (hμ : μ w A π' = μ w A π)
    (hr : Key.rows (Place.path π') = Key.rows (Place.path π)) : ν w A π' = ν w A π := by
  unfold ν
  by_cases h : LeafW w π
  · simp [h, hl.mpr h, hμ, hr]
  · have h' : ¬ LeafW w π' := fun h' => h (hl.mp h')
    simp [h, h', hμ]

/-- A step of `ensure` from a good place goes to a good place lower in `ν`, or to its canonical
place, as high, which is its own canonical place. -/
theorem ensure_step (E : Env w A L) (hch : ClassChoice w ch)
    (hfx : RepsFixed w ch (MetBy w ch π₀)) {ρ σ : Place}
    (hg : GoodP w A ρ) (h : EnsureStep w ch π₀ ρ σ) :
    GoodP w A σ ∧ (ν w A σ < ν w A ρ ∨ (ν w A σ = ν w A ρ ∧ Canon w ch 0 σ σ)) := by
  cases h with
  | canon hρ hc _ =>
    obtain ⟨c1, c2, c3, c4⟩ := canon_props E hch hc
    exact ⟨c1.mpr hg, Or.inr ⟨ν_eq c3 c2 c4, canon_idem E hch hfx hc fun R hm => ⟨ρ, hρ, hm⟩⟩⟩
  | walk _ hm hw =>
    have := step_props E hch hg (Or.inr ⟨_, hm, hw⟩)
    exact ⟨this.1, Or.inl this.2⟩
  | demand hc hd =>
    have := step_props E hch hg (Or.inl ⟨_, hc, hd⟩)
    exact ⟨this.1, Or.inl this.2⟩

/-- From its own canonical place, every step of `ensure` goes lower in `ν`. -/
theorem ensure_step_canonical (E : Env w A L) (hch : ClassChoice w ch)
    (hfx : RepsFixed w ch (MetBy w ch π₀))
    {ρ σ : Place} (hg : GoodP w A ρ) (hc : Canon w ch 0 ρ ρ) (h : EnsureStep w ch π₀ ρ σ) :
    ν w A σ < ν w A ρ := by
  rcases (ensure_step E hch hfx hg h).2 with hlt | ⟨-, -⟩
  · exact hlt
  · cases h with
    | canon _ hc' hne => exact absurd (canon_unique hc hc') hne
    | walk _ hm hw => exact (step_props E hch hg (Or.inr ⟨_, hm, hw⟩)).2
    | demand hc' hd => exact (step_props E hch hg (Or.inl ⟨_, hc', hd⟩)).2

theorem ensure_chain (E : Env w A L) (hch : ClassChoice w ch)
    (hfx : RepsFixed w ch (MetBy w ch π₀))
    {ρ σ : Place} (hg : GoodP w A ρ) (h : Relation.ReflTransGen (EnsureStep w ch π₀) ρ σ) :
    GoodP w A σ ∧ ν w A σ ≤ ν w A ρ := by
  induction h with
  | refl => exact ⟨hg, le_refl _⟩
  | tail _ hs ih =>
    obtain ⟨hg', hle⟩ := ih
    obtain ⟨hg'', hor⟩ := ensure_step E hch hfx hg' hs
    refine ⟨hg'', ?_⟩
    rcases hor with hlt | ⟨heq, -⟩
    · exact le_of_lt (lt_of_lt_of_le hlt hle)
    · exact heq ▸ hle

/-- **G3 for `ensure`: no good place asks for itself through places under way.** The places under
way of `ensure` are a chain of `EnsureStep` from the place asked for, so `push_need` never meets a
place under way. -/
theorem ensure_acyclic (E : Env w A L) (hch : ClassChoice w ch)
    (hfx : RepsFixed w ch (MetBy w ch π₀))
    {ρ : Place} (hg : GoodP w A ρ) : ¬ Relation.TransGen (EnsureStep w ch π₀) ρ ρ := by
  intro h
  obtain ⟨b, h1, h2⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨hgb, hor⟩ := ensure_step E hch hfx hg h1
  have hle := (ensure_chain E hch hfx hgb h2).2
  rcases hor with hlt | ⟨heq, hcb⟩
  · exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
  · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨b', h3, h4⟩
    · exact lt_irrefl _ (ensure_step_canonical E hch hfx hg hcb h1)
    · have hlt := ensure_step_canonical E hch hfx hgb hcb h3
      have hgb' := (ensure_step E hch hfx hgb h3).1
      have hle' := (ensure_chain E hch hfx hgb' h4).2
      exact lt_irrefl _ (lt_of_le_of_lt hle' (heq ▸ hlt))

/-! ## The steps of `must` -/

/-- One request of `must` for a canonical place under way: the canonical place of a place its rules
need (`Musts::get`, `canonical_of`). -/
def MustEdge (w : World) (ch : Key → Key) (c c' : Place) : Prop :=
  ∃ σ, MustNeeds w c σ ∧ Canon w ch 0 σ c'

theorem mustEdge_lt (E : Env w A L) (hch : ClassChoice w ch) {c c' : Place} (hg : GoodP w A c)
    (h : MustEdge w ch c c') : GoodP w A c' ∧ μ w A c' < μ w A c := by
  obtain ⟨σ, hn, hc⟩ := h
  obtain ⟨hgσ, hlt⟩ := mustNeeds_props E hg hn
  obtain ⟨c1, c2, -, -⟩ := canon_props E hch hc
  exact ⟨c1.mpr hgσ, c2 ▸ hlt⟩

theorem must_chain (E : Env w A L) (hch : ClassChoice w ch) {c c' : Place} (hg : GoodP w A c)
    (h : Relation.TransGen (MustEdge w ch) c c') : GoodP w A c' ∧ μ w A c' < μ w A c := by
  induction h with
  | single h => exact mustEdge_lt E hch hg h
  | tail _ hs ih =>
    obtain ⟨hg', hlt⟩ := ih
    obtain ⟨hg'', hlt'⟩ := mustEdge_lt E hch hg' hs
    exact ⟨hg'', lt_trans hlt' hlt⟩

/-- **G3 for `must`: no good place needs itself through places under way.** -/
theorem must_acyclic (E : Env w A L) (hch : ClassChoice w ch) {c : Place} (hg : GoodP w A c) :
    ¬ Relation.TransGen (MustEdge w ch) c c :=
  fun h => lt_irrefl _ (must_chain E hch hg h).2

end Demand

end Lemma.Ir
