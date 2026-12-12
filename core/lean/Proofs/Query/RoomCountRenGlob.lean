module
public import Proofs.Query.RoomCountUnivEns
public import Proofs.Query.RoomCountWithin
public import Proofs.Query.RoomLedgerWalkGlobCover
public import Proofs.Query.RustCloseVisitInputL
public import Proofs.Query.RustWorldGlobalExact

/-! The places of a global walk and its returned reads, at an ensured open given. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Aeneas Aeneas.Std
open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Room
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-- Replay the raw sources of a closure visit using the representatives of its table. -/
theorem visitOrigin_ens_canon (E : Env w A L) {π₀ ρ π : Place} {T : List Key}
    (hG : GoodMet w T) (hg : GoodP w A π₀) (hF : FramesSitedProof.HoldF (Region w) π₀.frame)
    (src : VisitOrigin w π₀ T ρ π) :
    Ens .query w (firstMet w T) π₀ ρ ∧ Canon w (firstMet w T) 0 ρ π := by
  have canon : ∀ {q σ}, VisitOrigin w π₀ T q σ → Canon w (firstMet w T) 0 q σ := by
    intro q σ h
    obtain ⟨ha, hd⟩ := h.asked_done
    exact done_canon E hG (firstMet_choice E (goodMet_roots hG)) (asked_good E hG hg hF ha).2.2 hd
  induction src with
  | entry hd => exact ⟨ens_entry, canon (.entry hd)⟩
  | own prev hr hd ih => exact ⟨ens_of_read ih.1 ih.2 hr, canon (.own prev hr hd)⟩
  | global prev hr hd ih =>
    have hc := canon (.global prev hr hd)
    exact ⟨ens_of_open ih.1 ih.2 hr hc, hc⟩

/-- Every instance of the walk can be used in the place-counting model once the representatives
of the walk's table are fixed by the choice used in that model. -/
theorem walkC_of_rootsFirst {T : List Key} {I : Instance}
    (hch : ∀ R ∈ T, ch R = firstMet w T R) (hI : WalkInst w I) (hF : RootsFirst w T I.path) :
    WalkC w ch I := by
  refine ⟨hI.1, hI.2, fun n hn => ?_⟩
  exact (hch _ (List.mem_of_find?_eq_some (hF n hn))).trans (firstMet_find (hF n hn))

/-- A place the implementation's walk interns is a step of the counting model's global walk. -/
theorem gWalk_of_globPlace {Φ : Frame} {l : Nat} {fb : Option Expr}
    {units : List (Usize × Usize × Usize)}
    (hu : units.map RoomUnit.vals3 =
      if NUGate w.ctx.prog w.ctx.ann Φ.instance.definition l then
        Hnf.nameableUnits w.ctx.prog w.ctx.ann Φ.instance.definition l else [])
    {I : Instance} (hI : WalkC w ch I) {π : Place} (h : GlobPlace w units I π) :
    GWalk w ch ⟨Φ, .given l fb⟩ π := by
  cases h with
  | app he => exact .app hI he
  | rows hD hm hr => exact .list hI hD hm hr
  | size hs ho =>
    obtain ⟨u, hum, hsd, rfl⟩ := ho
    have hu' := List.mem_map_of_mem (f := RoomUnit.vals3) hum
    rw [hu] at hu'
    split at hu'
    · rename_i hgate
      obtain ⟨p, ⟨dd, e, hp, hsz, hrk⟩, hdd⟩ := (mem_nameableUnits w.ctx _ _ _).mp hu'
      rw [hp] at hdd
      simp only [RoomUnit.vals3, Option.some.injEq] at hdd
      have hN : Hnf.Nameable w.ctx Φ.instance.definition l (zeroToOne I.path) u.2.1.val u.2.2.val :=
        ⟨dd, e, by rw [hs, hdd, hsd], hsz, hrk⟩
      have hG := gate_of_units w.ctx _ _ hgate (List.ne_nil_of_mem hu')
      obtain ⟨D, m, rv, hD, hm, hsh, hf⟩ := named_of_nameable hG hN
      exact .size hI hD hm hsh hf (matches_zeroToOne _)
    · exact (List.not_mem_nil hu').elim

/-- The walk's places are in any universe containing the IDs of the run at its actual open given. -/
theorem globPlace_mem_places {k : RunKind} {π₀ ρ : Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rec : Place → ARec → Prop} {U : Univ}
    (hIds : ∀ π, Ids k w ch π₀ rec π → π ∈ U.places)
    (hρ : Ens k w ch π₀ ρ) (hc : Canon w ch 0 ρ ⟨Φ, .given l fb⟩)
    (ho : OpenGiven w ⟨Φ, .given l fb⟩) {T : List Key}
    (hch : ∀ R ∈ T, ch R = firstMet w T R)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map RoomUnit.vals3 =
      if NUGate w.ctx.prog w.ctx.ann Φ.instance.definition l then
        Hnf.nameableUnits w.ctx.prog w.ctx.ann Φ.instance.definition l else [])
    {I : Instance} (hI : WalkInst w I) (hF : RootsFirst w T I.path)
    {π : Place} (h : GlobPlace w units I π) : π ∈ U.places :=
  hIds π (ids_of_ens (ens_of_gwalk hρ hc ho
    (gWalk_of_globPlace hu (walkC_of_rootsFirst hch hI hF) h)))

/-- A read of the actual open given whose innermost root was renamed within its class belongs to
the canonical counting set when all its roots are fixed by the run's table. -/
theorem globRead_mem_kCanon (E : Env w A L) {k : RunKind} {π₀ ρ : Place}
    {Φ : Frame} {l : Nat} {fb : Option Expr} {rec : Place → ARec → Prop}
    (hρ : Ens k w ch π₀ ρ) (hc : Canon w ch 0 ρ ⟨Φ, .given l fb⟩)
    (ho : OpenGiven w ⟨Φ, .given l fb⟩) {T : List Key} (hG : GoodMet w T)
    (hch : ∀ R ∈ T, ch R = firstMet w T R) {π : Place}
    (hf : RootsFirst w T (Place.path π)) {n : Nat} {C : Key}
    (hcls : ((Place.path π).take n = [] ∧ C = []) ∨
      ∃ dd, OneClass w C ((Place.path π).take n) dd)
    (h : GlobalRead w Φ.instance.definition l (rP (swapK ((Place.path π).take n) C) π)) :
    π ∈ KCanon k w ch π₀ rec := by
  have hr : GlobalRead w Φ.instance.definition l π := globalRead_unswap E hcls h
  have hrd := (openRead_iff_global w Φ l fb π).2 ⟨ho, hr⟩
  have hfix : FixedFrom w ch 0 (Place.path π) := by
    intro m hm _
    have hmem := List.mem_of_find?_eq_some (hf m hm)
    obtain ⟨dd, hR⟩ := (hG _ hmem).1
    exact ⟨sited_iff.mpr ⟨dd, isRoot_site E hR⟩,
      (hch _ hmem).trans (firstMet_find (hf m hm))⟩
  have hself := canon_self (Place.path π).length 0 π (Nat.sub_le _ _) hfix
  exact ⟨ids_of_ens (ens_of_open hρ hc hrd hself), hself⟩

/-- The actual open given's class-compatible returned reads lie in a single finite set bounded
by the canonical-place count. -/
theorem globPlaces_at (E : Env w A L) {k : RunKind} {π₀ ρ : Place}
    {Φ : Frame} {l : Nat} {fb : Option Expr} {rec : Place → ARec → Prop}
    (hDc : FinLe (KCanon k w ch π₀ rec) (Dc w.ctx.prog A L.rows))
    (hρ : Ens k w ch π₀ ρ) (hc : Canon w ch 0 ρ ⟨Φ, .given l fb⟩)
    (ho : OpenGiven w ⟨Φ, .given l fb⟩) {T : List Key} (hG : GoodMet w T)
    (hch : ∀ R ∈ T, ch R = firstMet w T R) :
    ∃ s : Finset Place, s.card ≤ Dc w.ctx.prog A L.rows ∧
      ∀ π n C, RootsFirst w T (Place.path π) →
      (((Place.path π).take n = [] ∧ C = []) ∨ ∃ dd, OneClass w C ((Place.path π).take n) dd) →
      GlobalRead w Φ.instance.definition l (rP (swapK ((Place.path π).take n) C) π) → π ∈ s := by
  refine ⟨placesE hDc, placesE_card hDc, ?_⟩
  intro π n C hf hcls h
  exact (mem_placesE hDc).2 (globRead_mem_kCanon E hρ hc ho hG hch hf hcls h)

/-- Every returned id denotes a place in the canonical counting set of the calling open given. -/
theorem globReturnedPlaces_at (E : Env w A L) {k : RunKind} {π₀ ρ : Place}
    {Φ : Frame} {l : Nat} {fb : Option Expr} {rec : Place → ARec → Prop}
    (hDc : FinLe (KCanon k w ch π₀ rec) (Dc w.ctx.prog A L.rows))
    (hρ : Ens k w ch π₀ ρ) (hc : Canon w ch 0 ρ ⟨Φ, .given l fb⟩)
    (ho : OpenGiven w ⟨Φ, .given l fb⟩) {T : List Key} (hG : GoodMet w T)
    (hch : ∀ R ∈ T, ch R = firstMet w T R) {ps : List Place} {P : List Nat}
    {Es : List (Key × Key × Key)} (hE : EdgesOk w Es) (hP : PlacesWf w ps T P Es)
    (hreads : ∀ τ, GlobalsHold ps P Es τ → GlobalRead w Φ.instance.definition l τ) :
    ∃ s : Finset Place, s.card ≤ Dc w.ctx.prog A L.rows ∧
      ∀ x ∈ P, ∃ π ∈ s, ps[x]? = some π := by
  obtain ⟨s, hs, hmem⟩ := globPlaces_at E hDc hρ hc ho hG hch
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨π, n, C, hπ, hf, hn, hSp⟩ := hP x hx
  exact ⟨π, hmem π n C hf (spells_class E hE hSp)
    (hreads _ ⟨x, hx, π, n, C, hπ, hn, hSp, rfl⟩), hπ⟩

end Lemma.Link.RoomCount
