module
public import Proofs.Query.RoomCountWithin
public import Proofs.QueryDemandRun

/-! Layer 9 of the room (route B), CNT for `query`, job 3 of lc-run-6: **the places of `KRead` are
the reads of canonical places that are not canonical.**

`kRead_cases` gives seven cases for a place of `KRead`. With the run's choice of representatives
(`firstMet` of a table the run keeps, `GoodMet`), every case but the reads of a canonical place is a
canonical place, which `KRead` excludes:

- the entry: its path has no position `0` (`entry_path`), so it has no root;
- the canonical place of an ensured place or of a global read: every root that canonicalizing a
  place of a region meets can be met (`meets_good`), the roots on the key of the representative of
  such a root are their own (`repsFixed_good`), so the end of canonicalizing has every root fixed
  (`canon_fixed`); the ensured places are of a region (`ids_reachL`, `reach_region`), and so is a
  global read of a canonical place (`demands_region`);
- a place on the walk to a root met: its path followed by a part is a prefix of the root
  (`walk_props`), and every root of the root met shorter than it is fixed (`MetGood`);
- a place of a global walk: its instance is canonical (`WalkC`, `CanonKey`), at a sited key.

So `KRead ⊆ ⋃ π' ∈ KCanon, {π | MayReadOwn π' π ∧ ¬ Canon π π}` (`kRead_reads`), and the count of
`KRead` against `Cm * rrSum` is the count of the non-canonical reads of the canonical places
(`read_of_weights`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Canonical places from fixed roots -/

/-- A place all of whose roots are sited and their own representatives is canonical. -/
theorem canon_of_fixedFrom {ch : Key → Key} {π : Place}
    (h : FixedFrom w ch 0 (Place.path π)) : Canon w ch 0 π π :=
  canon_self (Place.path π).length 0 π (Nat.sub_le _ _) h

/-- Two places on one path are canonical together. -/
theorem fixedFrom_of_canon {ch : Key → Key} {π : Place} (E : Env w A L)
    (hch : ClassChoice w ch) {M : Key → Prop} (hfx : RepsFixed w ch M)
    (hM : ∀ R, Meets w ch 0 π R → M R) (hc : Canon w ch 0 π π) :
    FixedFrom w ch 0 (Place.path π) :=
  canon_fixed E hch hfx hc hM fun _ hr _ => by
    have := hr.1
    omega

/-- **The end of canonicalizing a place of a region has every root fixed**, for the run's choice. -/
theorem fixed_of_canon (E : Env w A L) {T : List Key} (hG : GoodMet w T) {ρ c : Place}
    (hF : FramesSitedProof.HoldF (Region w) ρ.frame) (h : Canon w (firstMet w T) 0 ρ c) :
    FixedFrom w (firstMet w T) 0 (Place.path c) :=
  canon_fixed E (firstMet_choice E (goodMet_roots hG)) (repsFixed_good hG) h
    (fun _ hm => meets_good E hG (firstMet_choice E (goodMet_roots hG)) hm hF (fixedTo_zero _ _))
    fun _ hr _ => by
      have := hr.1
      omega

/-- **The canonical place of a place of a region is its own canonical place**, for the run's
choice. -/
theorem canonical_of_canon (E : Env w A L) {T : List Key} (hG : GoodMet w T) {ρ c : Place}
    (hF : FramesSitedProof.HoldF (Region w) ρ.frame) (h : Canon w (firstMet w T) 0 ρ c) :
    Canon w (firstMet w T) 0 c c :=
  canon_of_fixedFrom (fixed_of_canon E hG hF h)

/-- A key with no position `0` has no root. -/
theorem canon_of_noZero {ch : Key → Key} {π : Place}
    (h0 : Segment.position 0 ∉ Place.path π) : Canon w ch 0 π π :=
  Canon.stop fun n hr => by
    obtain ⟨-, -, -, hp⟩ := hr
    exact absurd (List.mem_of_getElem? hp) h0

/-- The roots of a key whose extension by a non-empty part is a prefix of a root met are fixed. -/
theorem fixedFrom_of_prefix (E : Env w A L) {ch : Key → Key} {R k x : Key}
    (hMG : MetGood w ch R) (hp : k ++ x <+: R) (hx : x ≠ []) : FixedFrom w ch 0 k := by
  obtain ⟨t, ht⟩ := hp
  intro n hr _
  have hn := hr.le_length
  have hR : R = k ++ (x ++ t) := by rw [← ht, List.append_assoc]
  have hrR : RootAt R n := by
    rw [hR]
    exact (rootAt_append hn).mpr hr
  have htake : R.take n = k.take n := by
    rw [hR, List.take_append_of_le_length hn]
  have hlt : n < R.length := by
    rw [hR, List.length_append, List.length_append]
    have : 0 < x.length := List.length_pos_iff.mpr hx
    omega
  obtain ⟨dd, hdd⟩ := hMG.2.1 n hrR
  refine ⟨?_, ?_⟩
  · rw [← htake]
    exact sited_iff.mpr ⟨dd, isRoot_site E hdd⟩
  · rw [← htake]
    exact hMG.2.2 n hrR hlt

/-- **A place on the walk to a root that canonicalizing a place of a region meets is canonical**,
for the run's choice. -/
theorem walk_root_canonical (E : Env w A L) {T : List Key} (hG : GoodMet w T) {ρ σ : Place}
    {R : Key} (hF : FramesSitedProof.HoldF (Region w) ρ.frame)
    (hm : Meets w (firstMet w T) 0 ρ R) (hw : WalkDem w (ToRoot R) σ) :
    Canon w (firstMet w T) 0 σ σ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  have hMG := meets_good E hG hch hm hF (fixedTo_zero _ _)
  have hs := (meets_props E hch hm).1
  rcases (walk_props E (toRoot_keys hs) hw).2.2 with ⟨n, hn⟩ | ⟨l, j, hn⟩
  · exact canon_of_fixedFrom (fixedFrom_of_prefix E hMG hn (by simp))
  · exact canon_of_fixedFrom (fixedFrom_of_prefix E hMG hn (by simp))

/-- The roots of a canonical key at a site are sited and fixed. -/
theorem fixedFrom_of_canonKey {ch : Key → Key} {k : Key} (hs : Sited w k)
    (hk : CanonKey ch k) : FixedFrom w ch 0 k := by
  intro n hr _
  refine ⟨?_, hk n hr⟩
  exact sited_prefix (a := k.take n) (b := k.drop n) (by rw [List.take_append_drop]; exact hs)
    (boundary_root hr)

/-- **A place of a global walk is canonical.** -/
theorem gWalk_canonical {ch : Key → Key} {π σ : Place} (h : GWalk w ch π σ) :
    Canon w ch 0 σ σ := by
  cases h with
  | app hI _ => exact canon_of_fixedFrom (fixedFrom_of_canonKey hI.2.1 hI.2.2)
  | list hI _ _ _ => exact canon_of_fixedFrom (fixedFrom_of_canonKey hI.2.1 hI.2.2)
  | size hI _ _ _ _ _ => exact canon_of_fixedFrom (fixedFrom_of_canonKey hI.2.1 hI.2.2)

/-! ## The places of the table of `query` are of a region -/

variable {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}

/-- Every place of the table of `query` is in a frame of the regions. -/
theorem ids_region (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ch : Key → Key} (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : Ids .query (c.widening A L) ch e.place rec π) :
    FramesSitedProof.HoldF (Region (c.widening A L)) π.frame :=
  reach_region (reachF (ids_reachL hS hT he hch hrep h))

/-! ## `KRead` is the non-canonical reads of canonical places -/

/-- The reads of `π'` that are not canonical. -/
def NCR (w : World) (ch : Key → Key) (π' : Place) : Set Place :=
  {π | MayReadOwn w π' π ∧ ¬ Canon w ch 0 π π}

/-- **Every place of `KRead` of `query` is a read of a canonical place of the table that is not
canonical**, with the run's choice of representatives (`firstMet` of a table the run keeps). -/
theorem kRead_reads (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : π ∈ KRead .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) :
    ∃ π', π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∧
      π ∈ NCR (c.widening A L) (firstMet (c.widening A L) T) π' := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  have hnc := h.2.1
  have reg : ∀ {σ : Place}, Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec σ →
      FramesSitedProof.HoldF (Region (c.widening A L)) σ.frame :=
    fun hσ => ids_region hS hT he hch hrep hσ
  rcases kRead_cases h with h0 | ⟨ρ, π', hρ, hc, hr⟩ | ⟨ρ, R, hρ, hm, hw⟩ |
    ⟨ρ, π', τ, hρ, hc, ho, hu⟩ | ⟨ρ, π', -, -, -, hw⟩ | ⟨ρ, hρ, hc⟩ | ⟨hk, -⟩
  · subst h0
    exact absurd (canon_of_noZero (entry_path hS hT.1 hT.placedIn he)) hnc
  · exact ⟨π', ⟨ids_of_canon hρ hc, canonical_of_canon E hG (reg (ids_of_ens hρ)) hc⟩, hr, hnc⟩
  · exact absurd (walk_root_canonical E hG (reg (ids_of_ens hρ)) hm hw) hnc
  · have hπ' : Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π' :=
      ids_of_canon hρ hc
    have hFτ := demands_region E (ids_cw_widening hS hT he hch hrep hπ').1 (reg hπ')
      (.read (Ren.openRead_mayRead ho))
    exact absurd (canonical_of_canon E hG hFτ hu) hnc
  · exact absurd (gWalk_canonical hw) hnc
  · exact absurd (canonical_of_canon E hG (reg (ids_of_ens hρ)) hc) hnc
  · cases hk

/-- **`read` from the non-canonical reads of the canonical places**: if the non-canonical reads of
each canonical place of the table are held by `r π'` places, and these weights over every finite set
of canonical places of the table sum to at most `n`, then `KRead` is held by `n` places. -/
theorem read_of_weights (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (r : Place → Nat) (n : Nat)
    (hr : ∀ π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec,
      FinLe (NCR (c.widening A L) (firstMet (c.widening A L) T) π') (r π'))
    (hsum : ∀ s : Finset Place,
      (∀ π' ∈ s, π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) →
        ∑ π' ∈ s, r π' ≤ n) :
    FinLe (KRead .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) n := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨t, ht, -⟩ := canon_widening_exact hS hT he hch hrep
  set K := KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec
  let s : Finset Place := t.filter (· ∈ K)
  have hs : ∀ π' ∈ s, π' ∈ K := fun π' h => (Finset.mem_filter.mp h).2
  let u : Finset Place := s.attach.biUnion fun x => Classical.choose (hr x.1 (hs x.1 x.2))
  refine ⟨u, fun π hπ => ?_, ?_⟩
  · obtain ⟨π', hK, hN⟩ := kRead_reads hS hT he hG hrep hπ
    have hmem : π' ∈ s := Finset.mem_filter.mpr ⟨ht π' hK, hK⟩
    exact Finset.mem_biUnion.mpr ⟨⟨π', hmem⟩, Finset.mem_attach _ _,
      (Classical.choose_spec (hr π' (hs π' hmem))).1 π hN⟩
  · calc u.card ≤ ∑ x ∈ s.attach, (Classical.choose (hr x.1 (hs x.1 x.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ s.attach, r x.1 :=
          Finset.sum_le_sum fun x _ => (Classical.choose_spec (hr x.1 (hs x.1 x.2))).2
      _ = ∑ π' ∈ s, r π' := Finset.sum_attach s r
      _ ≤ n := hsum s hs

end Lemma.Link.RoomCount
