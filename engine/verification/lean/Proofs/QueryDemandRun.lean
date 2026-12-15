module
public import Proofs.QueryDemandReached

/-! The representatives that a run chooses (part B3d, item 3): the premises `RepsOK` and
`RepsFixed` on the roots met hold for the first root met of each class (`firstMet`) of a table of
classes that the run keeps (`GoodMet`).

A table of classes that the run keeps holds roots whose roots are roots, and every root shorter than
one of them is the first of the table with its key (`GoodMet`). For a root met whose class is in
the table, its representative is such a root; for one whose class is not, the root met itself can
stand for the class (`Strong`): it is a root, its roots are roots (the check of the regions), and
the roots shorter than it are their own representatives (they were met before it, outermost first,
or are on the key of a representative). So the representative that `firstMet` picks for it can too
(`rep_good`). Every root that canonicalizing a place that `query` or `must` asks for meets is such
a root (`demRaw_metGood`, `mustDem_metGood`), by induction along the demand and along the roots met,
with the check of the regions kept by the swaps (`region_swap`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Tables of classes -/

/-- A table of classes that the run keeps: every root in it is a root whose roots are roots, and
every root shorter than it is the first of the table with its key. -/
def GoodMet (w : World) (T : List Key) : Prop :=
  ∀ x ∈ T, (∃ dd, IsRoot w x dd) ∧ RootsOK w x ∧ ∀ n, RootAt x n → n < x.length →
    T.find? (fun y => decide (SameKey w (x.take n) y)) = some (x.take n)

/-- A root that can be met: a root whose roots are roots, and those shorter than it are their own
representatives. -/
def MetGood (w : World) (ch : Key → Key) (R : Key) : Prop :=
  (∃ dd, IsRoot w R dd) ∧ RootsOK w R ∧ ∀ n, RootAt R n → n < R.length → ch (R.take n) = R.take n

/-- **The representative of a root that can be met has roots that are roots, and its roots shorter
than it are their own representatives.** -/
theorem rep_good {T : List Key} (hG : GoodMet w T) {R : Key} (hR : MetGood w (firstMet w T) R) :
    RootsOK w (firstMet w T R) ∧ ∀ n, RootAt (firstMet w T R) n → n < (firstMet w T R).length →
      firstMet w T ((firstMet w T R).take n) = (firstMet w T R).take n := by
  cases hf : T.find? (fun y => decide (SameKey w R y)) with
  | some x =>
    rw [firstMet_find hf]
    obtain ⟨-, hok, hfx⟩ := hG x (List.mem_of_find?_eq_some hf)
    exact ⟨hok, fun n hn hlt => firstMet_find (hfx n hn hlt)⟩
  | none =>
    obtain ⟨⟨dd, hr⟩, hok, hfx⟩ := hR
    have hs := firstMet_strong hf ⟨⟨dd, hr⟩, sameKey_refl R, hok, hfx⟩
    exact ⟨hs.2.2.1, hs.2.2.2⟩

theorem goodMet_roots {T : List Key} (hG : GoodMet w T) : ∀ R ∈ T, ∃ dd, IsRoot w R dd :=
  fun R hR => (hG R hR).1

theorem repsOK_good {T : List Key} (hG : GoodMet w T) :
    RepsOK w (firstMet w T) (MetGood w (firstMet w T)) :=
  fun _ _ hM _ => (rep_good hG hM).1

theorem repsFixed_good {T : List Key} (hG : GoodMet w T) :
    RepsFixed w (firstMet w T) (MetGood w (firstMet w T)) :=
  fun _ _ hM _ => (rep_good hG hM).2

/-! ## The roots met -/

/-- The roots of a key up to `s` are their own representatives. -/
def FixedTo (ch : Key → Key) (s : Nat) (k : Key) : Prop :=
  ∀ n, RootAt k n → n ≤ s → ch (k.take n) = k.take n

theorem fixedTo_zero (ch : Key → Key) (k : Key) : FixedTo ch 0 k := fun _ hn hle => by
  have := hn.1
  omega

theorem rootAt_take {p : Key} {n n' : Nat} (hn : n ≤ p.length) (h : RootAt (p.take n) n') :
    RootAt p n' ∧ n' ≤ n ∧ (p.take n).take n' = p.take n' := by
  have hle := h.le_length
  rw [List.length_take, min_eq_left hn] at hle
  refine ⟨?_, hle, by rw [List.take_take, min_eq_left hle]⟩
  have e : p = p.take n ++ p.drop n := (List.take_append_drop n p).symm
  rw [e]
  exact (rootAt_append (by rw [List.length_take, min_eq_left hn]; exact hle)).mpr h

/-- **The first root after `s` on the path of a place of a region, whose roots up to `s` are their
own representatives, can be met.** -/
theorem first_good {ch : Key → Key} {s n : Nat} {π : Place} (hF : HoldF (Region w) π.frame)
    (hf : FirstRoot (Place.path π) s n) (hfx : FixedTo ch s (Place.path π)) :
    MetGood w ch ((Place.path π).take n) := by
  have hI := region_inst hF.instance'
  have hn := hf.1.le_length
  refine ⟨hI.2.1 n hf.1, rootsOK_take hI.2.1 hf.1, fun n' hn' hlt => ?_⟩
  obtain ⟨hr, hle, he⟩ := rootAt_take hn hn'
  rw [List.length_take, min_eq_left hn] at hlt
  have hs : n' ≤ s := by
    by_contra hc
    have := hf.2.2 n' hr (by omega)
    omega
  rw [he]
  exact hfx n' hr hs

/-- After meeting a root that can be met, the roots up to the representative are their own
representatives. -/
theorem fixedTo_next {T : List Key} (hG : GoodMet w T) (hch : ClassChoice w (firstMet w T))
    {s n : Nat} {π : Place} (hf : FirstRoot (Place.path π) s n)
    (hfx : FixedTo (firstMet w T) s (Place.path π))
    (hg : MetGood w (firstMet w T) ((Place.path π).take n)) :
    FixedTo (firstMet w T) (firstMet w T ((Place.path π).take n)).length
      (Place.path (next (firstMet w T) ((Place.path π).take n) π)) := by
  have hn := hf.1.le_length
  by_cases he : firstMet w T ((Place.path π).take n) = (Place.path π).take n
  · rw [next_self he, he, List.length_take, min_eq_left hn]
    intro n' hr' hle
    by_cases hle' : n' ≤ s
    · exact hfx n' hr' hle'
    by_cases heq : n' = n
    · subst heq
      exact he
    · exact absurd (hf.2.2 n' hr' (by omega)) (by omega)
  · rw [next_swap he, path_rP, swap_one (List.take_prefix _ _), List.length_take,
      min_eq_left hn]
    intro n' hr' hle
    have hr'' := (rootAt_append hle).mp hr'
    rw [List.take_append_of_le_length hle]
    obtain ⟨dd, hR⟩ := hg.1
    rcases Nat.lt_or_ge n' (firstMet w T ((Place.path π).take n)).length with hlt | hge
    · exact (rep_good hG hg).2 n' hr'' hlt
    · have heq : n' = (firstMet w T ((Place.path π).take n)).length := by omega
      rw [heq, List.take_length]
      exact hch.one _ _ dd (hch.rep _ dd hR)

/-- Meeting a root that can be met keeps the check of the regions. -/
theorem region_next {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {R : Key} {π : Place} (hg : MetGood w (firstMet w T) R)
    (hb : firstMet w T R ≠ R → oP (Below R R) π) (hF : HoldF (Region w) π.frame) :
    HoldF (Region w) (next (firstMet w T) R π).frame := by
  by_cases he : firstMet w T R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hg.1
    exact region_swap E (hch.rep _ dd hR) (rep_good hG hg).1 hF (hb he)

/-- **Every root that canonicalizing a place of a region meets can be met**, when the roots up to
the start are their own representatives. -/
theorem meets_good {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {s : Nat} {π : Place} {R : Key}
    (h : Meets w (firstMet w T) s π R) :
    HoldF (Region w) π.frame → FixedTo (firstMet w T) s (Place.path π) →
      MetGood w (firstMet w T) R := by
  induction h with
  | here hf _ => exact fun hF hfx => first_good hF hf hfx
  | next hf _ _ hb _ ih =>
    intro hF hfx
    have hg := first_good hF hf hfx
    exact ih (region_next E hG hch hg hb hF) (fixedTo_next hG hch hf hfx hg)

/-- **Every place that `query` asks for from a good place of a region is of a region, and every
root that canonicalizing it meets can be met.** -/
theorem demRaw_metGood {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {π₀ : Place} (hg : GoodP w A π₀)
    (hF : HoldF (Region w) π₀.frame) {ρ : Place} (h : DemRaw w (firstMet w T) π₀ ρ) :
    HoldF (Region w) ρ.frame ∧ ∀ R, Meets w (firstMet w T) 0 ρ R → MetGood w (firstMet w T) R := by
  induction h with
  | refl => exact ⟨hF, fun R hm => meets_good E hG hch hm hF (fixedTo_zero _ _)⟩
  | tail hr hs ih =>
    have hFσ := step_holdD E hch (demCheck_region E hch (repsOK_good hG)) (demRaw_good E hch hg hr)
      ih.2 (fun _ _ hFτ R hm => meets_good E hG hch hm hFτ (fixedTo_zero _ _)) ih.1 hs
    exact ⟨hFσ, fun R hm => meets_good E hG hch hm hFσ (fixedTo_zero _ _)⟩

/-- **The premises on the representatives hold for `query`.** -/
theorem reps_metBy {T : List Key} (E : Env w A L) (hG : GoodMet w T) {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame) :
    RepsOK w (firstMet w T) (MetBy w (firstMet w T) π₀) ∧
      RepsFixed w (firstMet w T) (MetBy w (firstMet w T) π₀) := by
  have hch := firstMet_choice E (goodMet_roots hG)
  have key : ∀ R, MetBy w (firstMet w T) π₀ R → MetGood w (firstMet w T) R :=
    fun R ⟨σ, hσ, hm⟩ => (demRaw_metGood E hG hch hg hF hσ).2 R hm
  exact ⟨fun R dd hM hR => repsOK_good hG R dd (key R hM) hR,
    fun R dd hM hR => repsFixed_good hG R dd (key R hM) hR⟩

/-- The places on the way of `must` are good and of a region. -/
theorem mustChain_region {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {π₀ : Place} (hg : GoodP w A π₀)
    (hF : HoldF (Region w) π₀.frame) {ρ : Place}
    (h : Relation.ReflTransGen (MustStep w (firstMet w T)) π₀ ρ) :
    GoodP w A ρ ∧ HoldF (Region w) ρ.frame := by
  induction h with
  | refl => exact ⟨hg, hF⟩
  | tail _ hs ih =>
    obtain ⟨π, hc, hn⟩ := hs
    have hgπ := (canon_props E hch hc).1.mpr ih.1
    have hM := (demRaw_metGood E hG hch ih.1 ih.2 .refl).2
    exact ⟨(mustNeeds_props E hgπ hn).1,
      mustNeeds_region E hgπ (canon_keeps E hch (repsOK_good hG) hc hM ih.2) hn⟩

/-- **The premises on the representatives hold for `must`.** -/
theorem reps_metByMust {T : List Key} (E : Env w A L) (hG : GoodMet w T) {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame) :
    RepsOK w (firstMet w T) (MetByMust w (firstMet w T) π₀) ∧
      RepsFixed w (firstMet w T) (MetByMust w (firstMet w T) π₀) := by
  have hch := firstMet_choice E (goodMet_roots hG)
  have key : ∀ R, MetByMust w (firstMet w T) π₀ R → MetGood w (firstMet w T) R := by
    rintro R ⟨σ, ⟨ρ, hρ, hσ⟩, hm⟩
    obtain ⟨hgρ, hFρ⟩ := mustChain_region E hG hch hg hF hρ
    exact (demRaw_metGood E hG hch hgρ hFρ hσ).2 R hm
  exact ⟨fun R dd hM hR => repsOK_good hG R dd (key R hM) hR,
    fun R dd hM hR => repsFixed_good hG R dd (key R hM) hR⟩

end Demand

end Lemma.Ir
