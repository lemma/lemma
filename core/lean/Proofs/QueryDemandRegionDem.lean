module
public import Proofs.QueryDemandRegionRen

/-! The regions along the demand (part B3c, G5 and the `IsRoot` premise of `Canon.swap`): from a
good place in a frame that satisfies `Region`, every place that `query` asks for is in such a frame
(`region_demRaw`), and so is every place that `must` asks for (`region_mustDem`); canonicalizing such
a place never meets a root that is not a root, at no site, or that the place is not below
(`canon_region`): the panics of `class_root` ("a root is the row of a list at a site") and of
`canonicalize` and `canonical_child` (`all_below`) are unreachable. The representatives are roots
whose own roots are roots (`RepsOK`): the representative of a class is a root that the run met on
the path of a place it canonicalizes. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-- The roots on the key of the representative of every root met (`M`) are roots. -/
def RepsOK (w : World) (ch : Key → Key) (M : Key → Prop) : Prop :=
  ∀ R dd, M R → IsRoot w R dd → RootsOK w (ch R)

/-- A check that the demand keeps: the world keeps it, it is at least the check of the regions, and
meeting a root of `M` that is swapped for its representative keeps it. -/
structure DemCheck (w : World) (A : Annotations) (ch : Key → Key) (C : Check) (M : Key → Prop) :
    Prop where
  world : WorldCheck w A C
  region : ∀ {Φ : Frame}, HoldF C Φ → HoldF (Region w) Φ
  swap : ∀ {R : Key} {dd : Nat} {Φ : Frame}, M R → IsRoot w R dd → ch R ≠ R → HoldF C Φ →
    oF (Below R R) Φ → HoldF C (rF (swapK R (ch R)) Φ)

variable {M : Key → Prop}

/-- Meeting a root of `M` keeps a check that the demand keeps. -/
theorem next_hold {C : Check} (D : DemCheck w A ch C M) {R : Key} {π : Place} (hM : M R)
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF C π.frame) : HoldF C (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact D.swap hM hR he hF (hb he)

/-- **Canonicalizing keeps a check that the demand keeps**, when the roots it meets are of `M`. -/
theorem canon_hold {C : Check} (D : DemCheck w A ch C M) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hM : ∀ R, Meets w ch s π R → M R) (hF : HoldF C π.frame) :
    HoldF C π'.frame := by
  induction h with
  | stop => exact hF
  | swap hf hs hr hb _ ih =>
    exact ih (fun R hm => hM R (Meets.next hf hs hr hb hm))
      (next_hold D (hM _ (Meets.here hf hs)) hr hb hF)

/-- The check of the regions is a check that the demand keeps. -/
theorem demCheck_region (E : Env w A L) (hch : ClassChoice w ch) (hreps : RepsOK w ch M) :
    DemCheck w A ch (Region w) M where
  world := worldCheck_region E
  region h := h
  swap hM hR _ hF ho := region_swap E (hch.rep _ _ hR) (hreps _ _ hM hR) hF ho

/-- Meeting a root of `M` keeps the check of the regions. -/
theorem next_region (E : Env w A L) (hch : ClassChoice w ch) (hreps : RepsOK w ch M) {R : Key}
    {π : Place} (hM : M R) (hr : ch R ≠ R → ∃ dd, IsRoot w R dd)
    (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF (Region w) π.frame) : HoldF (Region w) (next ch R π).frame :=
  next_hold (demCheck_region E hch hreps) hM hr hb hF

/-- **Canonicalizing keeps the check of the regions**, when the roots it meets are of `M`. -/
theorem canon_keeps (E : Env w A L) (hch : ClassChoice w ch) (hreps : RepsOK w ch M) {s : Nat}
    {π π' : Place} (h : Canon w ch s π π') (hM : ∀ R, Meets w ch s π R → M R)
    (hF : HoldF (Region w) π.frame) : HoldF (Region w) π'.frame :=
  canon_hold (demCheck_region E hch hreps) h hM hF

/-- **A place in a frame that satisfies the check has a canonical place**, when the roots that
canonicalizing it meets are of `M`: every one is a root at a site, and the place is below it when
it is swapped. -/
theorem canon_region (E : Env w A L) (hch : ClassChoice w ch) (hreps : RepsOK w ch M) (m : Nat) :
    ∀ (s : Nat) (π : Place), (Place.path π).length - s ≤ m → (∀ R, Meets w ch s π R → M R) →
      HoldF (Region w) π.frame → ∃ c, Canon w ch s π c := by
  induction m with
  | zero =>
    intro s π hm _ _
    exact ⟨π, Canon.stop fun n hr => by have := hr.le_length; omega⟩
  | succ m ih =>
    intro s π hm hM hF
    by_cases hex : ∃ n, RootAt (Place.path π) n ∧ s < n
    · have hn : RootAt (Place.path π) (Nat.find hex) ∧ s < Nat.find hex := Nat.find_spec hex
      have hf : FirstRoot (Place.path π) s (Nat.find hex) :=
        ⟨hn.1, hn.2, fun n' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
      obtain ⟨dd, hR⟩ := (region_inst hF.instance').2.1 _ hn.1
      have hs : Sited w ((Place.path π).take (Nat.find hex)) := sited_iff.mpr ⟨dd, isRoot_site E hR⟩
      have hr : ch ((Place.path π).take (Nat.find hex)) ≠ (Place.path π).take (Nat.find hex) →
          ∃ dd, IsRoot w ((Place.path π).take (Nat.find hex)) dd := fun _ => ⟨dd, hR⟩
      have hb : ch ((Place.path π).take (Nat.find hex)) ≠ (Place.path π).take (Nat.find hex) →
          oP (Below ((Place.path π).take (Nat.find hex)) ((Place.path π).take (Nat.find hex))) π :=
        fun _ => region_frame hF hn.1
      have hlen := hn.1.le_length
      have hF' := next_region E hch hreps (hM _ (Meets.here hf hs)) hr hb hF
      have hpath : (Place.path (next ch ((Place.path π).take (Nat.find hex)) π)).length -
          (ch ((Place.path π).take (Nat.find hex))).length ≤ m := by
        by_cases he : ch ((Place.path π).take (Nat.find hex)) = (Place.path π).take (Nat.find hex)
        · rw [next_self he, he, List.length_take, min_eq_left hlen]
          omega
        · rw [next_swap he, path_rP, swap_one (List.take_prefix _ _), List.length_append,
            List.length_drop, List.length_take, min_eq_left hlen]
          omega
      obtain ⟨c, hc⟩ := ih _ _ hpath (fun R hm => hM R (Meets.next hf hs hr hb hm)) hF'
      exact ⟨c, Canon.swap hf hs hr hb hc⟩
    · exact ⟨π, Canon.stop fun n hr => by
        by_contra hlt
        exact hex ⟨n, hr, by omega⟩⟩

/-- **The instances that a walk reaches at sited keys satisfy a check that the world keeps**, and
so does every place it reads. -/
theorem aInst_hold {C : Check} (E : Env w A L) (H : WorldCheck w A C) {κ : Key} {i : Instance}
    {rs : List Place} (hi : AInstanceAt w κ i rs) (hs : Sited w κ) :
    HoldI C i ∧ ∀ r ∈ rs, HoldF C r.frame :=
  hold_aInst H E.ranked hi (fun r hr => ((chain_good E hi hs).2.2.2 r hr).1)

/-- **The instances that a walk reaches at sited keys satisfy the check**, and so does every place
it reads. -/
theorem aInst_region (E : Env w A L) {κ : Key} {i : Instance} {rs : List Place}
    (hi : AInstanceAt w κ i rs) (hs : Sited w κ) :
    HoldI (Region w) i ∧ ∀ r ∈ rs, HoldF (Region w) r.frame :=
  aInst_hold E (worldCheck_region E) hi hs

/-- **What a walk over sited keys demands is in a frame that satisfies a check that the world
keeps.** -/
theorem walk_hold {C : Check} (E : Env w A L) (H : WorldCheck w A C) {K : Key → Prop}
    (hK : WalkKeys w K) {σ : Place} (h : WalkDem w K σ) : HoldF C σ.frame := by
  cases h with
  | @app κ i rs n l e hi hk he =>
    exact (aInst_hold E H hi (sited_app (hK _ hk (boundary_app κ n)))).1.frameOf _
  | @list κ i rs l j D m hi hk hD hm hr =>
    exact (aInst_hold E H hi (sited_row (hK _ hk (boundary_row κ l j)))).1.frame _
  | elem hi _ hD hm hr ht => exact (walk_elem_ready E hi hD hm hr ht).elim

/-- **What a walk over sited keys demands is in a frame that satisfies the check.** -/
theorem walk_region (E : Env w A L) {K : Key → Prop} (hK : WalkKeys w K) {σ : Place}
    (h : WalkDem w K σ) : HoldF (Region w) σ.frame :=
  walk_hold E (worldCheck_region E) hK h

/-- What a good place in a frame that satisfies a check that the world keeps demands is in such a
frame. -/
theorem demands_hold {C : Check} (E : Env w A L) (H : WorldCheck w A C) {π σ : Place}
    (hg : GoodP w A π) (hF : HoldF C π.frame) (h : Demands w π σ) : HoldF C σ.frame := by
  cases h with
  | read h => exact hold_mayRead H E.ranked h hg hF
  | unit hf hw =>
    obtain ⟨dd, hs⟩ := unitKey_site hf
    exact walk_hold E H (toUnit_keys hs) hw

/-- What a good place in a frame that satisfies the check demands is in such a frame. -/
theorem demands_region (E : Env w A L) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF (Region w) π.frame) (h : Demands w π σ) : HoldF (Region w) σ.frame :=
  demands_hold E (worldCheck_region E) hg hF h

/-- A step keeps a check that the demand keeps, when the roots that canonicalizing the place, and
a place one step from it in a frame of the check, meet are of `M`. -/
theorem step_holdD {C : Check} (E : Env w A L) (hch : ClassChoice w ch)
    (D : DemCheck w A ch C M) {ρ σ : Place} (hg : GoodP w A ρ)
    (hM : ∀ R, Meets w ch 0 ρ R → M R)
    (hMs : ∀ τ, Step w ch ρ τ → HoldF C τ.frame → ∀ R, Meets w ch 0 τ R → M R)
    (hF : HoldF C ρ.frame) (h : Step w ch ρ σ) : HoldF C σ.frame := by
  rcases h with ⟨π, hc, hd⟩ | ⟨R, hm, hw⟩ | ⟨π, τ, hc, hq, hc'⟩
  · exact demands_hold E D.world ((canon_props E hch hc).1.mpr hg) (canon_hold D hc hM hF) hd
  · exact walk_hold E D.world (toRoot_keys (meets_props E hch hm).1) hw
  · have hs : Step w ch ρ τ := Or.inl ⟨π, hc, .read (Ren.openRead_mayRead hq)⟩
    have hFτ : HoldF C τ.frame :=
      demands_hold E D.world ((canon_props E hch hc).1.mpr hg) (canon_hold D hc hM hF)
        (.read (Ren.openRead_mayRead hq))
    exact canon_hold D hc' (hMs τ hs hFτ) hFτ

theorem step_region (E : Env w A L) (hch : ClassChoice w ch) (hreps : RepsOK w ch M)
    {ρ σ : Place} (hg : GoodP w A ρ) (hM : ∀ R, Meets w ch 0 ρ R → M R)
    (hMs : ∀ τ, Step w ch ρ τ → HoldF (Region w) τ.frame → ∀ R, Meets w ch 0 τ R → M R)
    (hF : HoldF (Region w) ρ.frame) (h : Step w ch ρ σ) : HoldF (Region w) σ.frame :=
  step_holdD E hch (demCheck_region E hch hreps) hg hM hMs hF h

/-- **Every place that `query` asks for from a good place in a frame that satisfies a check that the
demand keeps is in such a frame**, when the roots that canonicalizing them meets are of `M`. -/
theorem hold_demRaw {C : Check} (E : Env w A L) (hch : ClassChoice w ch)
    (D : DemCheck w A ch C M) {π₀ σ : Place} (hg : GoodP w A π₀)
    (hM : ∀ ρ R, DemRaw w ch π₀ ρ → Meets w ch 0 ρ R → M R) (hF : HoldF C π₀.frame)
    (h : DemRaw w ch π₀ σ) : HoldF C σ.frame := by
  induction h with
  | refl => exact hF
  | tail hr hs ih =>
    exact step_holdD E hch D (demRaw_good E hch hg hr) (fun R hm => hM _ R hr hm)
      (fun τ hτ _ R hm => hM τ R (.tail hr hτ) hm) ih hs

/-- The roots met from the places that `query` asks for are of `MetBy`. -/
theorem metBy_of {π₀ ρ : Place} {R : Key} (h : DemRaw w ch π₀ ρ) (hm : Meets w ch 0 ρ R) :
    MetBy w ch π₀ R :=
  ⟨ρ, h, hm⟩

/-- **Every place that `query` asks for from a good place in a frame that satisfies the check is in
such a frame.** -/
theorem region_demRaw (E : Env w A L) (hch : ClassChoice w ch) {π₀ σ : Place}
    (hreps : RepsOK w ch (MetBy w ch π₀)) (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame)
    (h : DemRaw w ch π₀ σ) : HoldF (Region w) σ.frame :=
  hold_demRaw E hch (demCheck_region E hch hreps) hg (fun _ _ => metBy_of) hF h

/-- **G5 and the `IsRoot` premise for `query`: every place that `query` asks for from a good place
in a frame that satisfies the check has a canonical place**, so `canonicalize` neither meets a root
at no site nor a root that the place is not below. -/
theorem canon_demRaw (E : Env w A L) (hch : ClassChoice w ch) {π₀ σ : Place}
    (hreps : RepsOK w ch (MetBy w ch π₀)) (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame)
    (h : DemRaw w ch π₀ σ) : ∃ c, Canon w ch 0 σ c :=
  canon_region E hch hreps _ 0 σ (le_refl _) (fun _ hm => metBy_of h hm)
    (region_demRaw E hch hreps hg hF h)

theorem mustNeeds_region (E : Env w A L) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF (Region w) π.frame) (h : MustNeeds w π σ) : HoldF (Region w) σ.frame := by
  have H := worldCheck_region E
  cases h with
  | bound hb => exact pending_frame (hF.instance'.argument hb)
  | «name» hD hm => exact hF.instance'.frame _
  | binder ht _ => exact pending_frame (hF.binder ht)
  | and _ => exact hF
  | or _ => exact hF
  | choose _ => exact hF
  | strict _ => exact hF
  | operand => exact hF
  | member hj hD hm =>
    exact (HoldV.inst_inv (hold_mayOut H E.ranked hj (E.ranked.project hg).1 hF)).frame _

/-- **Every place that `must` asks for from a good place in a frame that satisfies the check is in
such a frame, and has a canonical place.** -/
theorem region_mustDem (E : Env w A L) (hch : ClassChoice w ch) {π₀ σ : Place}
    (hreps : RepsOK w ch (MetByMust w ch π₀)) (hg : GoodP w A π₀)
    (hF : HoldF (Region w) π₀.frame) (h : MustDem w ch π₀ σ) :
    HoldF (Region w) σ.frame ∧ ∃ c, Canon w ch 0 σ c := by
  obtain ⟨ρ, hρ, hd⟩ := h
  have key : ∀ ρ, Relation.ReflTransGen (MustStep w ch) π₀ ρ →
      GoodP w A ρ ∧ HoldF (Region w) ρ.frame := by
    intro ρ hρ
    induction hρ with
    | refl => exact ⟨hg, hF⟩
    | @tail ρ' _ hρ' hs ih =>
      obtain ⟨π, hc, hn⟩ := hs
      have hgπ := (canon_props E hch hc).1.mpr ih.1
      exact ⟨(mustNeeds_props E hgπ hn).1, mustNeeds_region E hgπ
        (canon_keeps E hch hreps hc (fun R hm => ⟨ρ', ⟨ρ', hρ', .refl⟩, hm⟩) ih.2) hn⟩
  obtain ⟨hgρ, hFρ⟩ := key ρ hρ
  have hM : ∀ σ R, DemRaw w ch ρ σ → Meets w ch 0 σ R → MetByMust w ch π₀ R :=
    fun σ R hσ hm => ⟨σ, ⟨ρ, hρ, hσ⟩, hm⟩
  have hFσ := hold_demRaw E hch (demCheck_region E hch hreps) hgρ hM hFρ hd
  exact ⟨hFσ, canon_region E hch hreps _ 0 σ (le_refl _) (hM σ · hd) hFσ⟩

end Demand

end Lemma.Ir
