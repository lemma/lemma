module
public import Proofs.Query.RoomCountCntFar

/-! Layer 9 of the room (route B), CNT for `query`: **the places of `KMat` and `KRead` together
are, per canonical place of the table, its far places (`RestOf`)**, and their count reduces to
weights per canonical place (`rest_of_weights`).

Why the two kinds together. `MatOrigin` holds every read and family of the record of an ensured
place, so with the run's records (`rec`) at the ensured canonical places, a non-canonical read of
such a place is of `KMat`, not of `KRead`: `KRead` holds only the reads of places without a record.
The planner's terms are per occurrence, not per kind of the split (`Occ.rr` the reads of the
records, `Occ.mat` the places materialized with their reads and families), so the count is of the
union, against `Cm * (rrSum + matSum)`; `places_fit` needs only the sum.

A non-canonical place of `KMat ∪ KRead` is, for a canonical place `π'` of the table (`rest_cover`):
- a read of `π'` (`MayReadOwn`, `kRead_reads`), or a place an element rule of `π'` recalls outside
  its instance (`ElemFar`, `kMat_cases`);
- a read or a family of the record of such a place (the final images of `materialize`): an ensured
  place that is not canonical is a read or an `ElemFar` place of a canonical place, or on the reads
  of a supplied amount (`ens_far`), whose reads and families are `SupOrigin`.

A family of the record of a canonical place is not one of its far places: `compute` adds to the
families of a record the families of the records of its sources (`FamsRec`, RD's `FamSrc`), so
such a family is a far place of the last canonical place on the way of sources to it (`fam_far`).
Counting it at the first one would count it at every canonical place that passes it on (a `name`
of a projection of many instances has their members as families, which its occurrence does not
count). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {A : Annotations} {L : Limits}

/-- **The far places of a canonical place `π'`** of the run of `query` from `π₀`: the places that are
neither canonical nor on the reads of a supplied amount (`SupOrigin`) and that are a read of `π'`,
a place an element rule of `π'` recalls outside its instance, or a read or a family of the record
of a non-canonical such place. -/
def RestOf (w : World) (ch : Key → Key) (π₀ : Place) (rec : Place → ARec → Prop) (π' : Place) :
    Set Place :=
  {σ | ¬ Canon w ch 0 σ σ ∧ ¬ SupOrigin .query w ch π₀ rec σ ∧
    (MayReadOwn w π' σ ∨ ElemFar w π' σ ∨
      ∃ τ a, (MayReadOwn w π' τ ∨ ElemFar w π' τ) ∧ ¬ Canon w ch 0 τ τ ∧ rec τ a ∧
        σ ∈ a.reads ++ a.families)}

/-- **The families of the records of the run at the canonical places** (RD's `FamSrc` for every
record of a place of a region that is its own canonical place under `ch`, with the records as a
relation): a family of the record of such a `τ` is `τ` or a family of the record of a place whose
families `compute` adds (`FamStep`). `ARec.Rep` alone does not bound them (`rep_add_family`). -/
def FamsRec (w : World) (ch : Key → Key) (rec : Place → ARec → Prop) : Prop :=
  ∀ τ a, rec τ a → FramesSitedProof.HoldF (Region w) τ.frame → Canon w ch 0 τ τ →
    ∀ σ ∈ a.families, σ = τ ∨ ∃ ρ b, FamStep w τ ρ ∧ rec ρ b ∧ σ ∈ b.families

/-- A place an element rule recalls outside the instance is one it recalls. -/
theorem elemFar_src {w : World} {τ ρ : Place} (h : ElemFar w τ ρ) : ElemSrc w τ ρ := by
  cases h with
  | member hj hD hm => exact .member hj hD hm
  | picked hx hl => exact .picked hx hl
  | head hl hv => exact .head hl hv
  | tail hl hv hlt => exact .tail hl hv hlt
  | found hl hv hk => exact .found hl hv hk

/-- **A place whose families `compute` adds to those of a good place of the widening world is good
and below it.** -/
theorem famStep_lt {c : Ctx} (hS : Setup c A L) {τ ρ : Place} (hg : GoodP (c.widening A L) A τ)
    (h : FamStep (c.widening A L) τ ρ) :
    GoodP (c.widening A L) A ρ ∧ μ (c.widening A L) A ρ < μ (c.widening A L) A τ := by
  have H := TS.hyp_widening hS (chOf c A L)
  have hR := ranked_widening hS (chOf c A L)
  cases h with
  | pass h _ => exact hR.read hg (Record.mayReadOwn_mayRead h)
  | far h =>
    cases h with
    | member hj hD hm =>
      have hpe := hR.project hg
      exact RKR.project_lt H hg hj (RKR.goodI_of (hR.out hpe.1 hj _ rfl)) hD hm
    | picked hx hl =>
      have hop := hR.operand hg (Or.inr (Or.inl hx))
      have he := hR.elem hop.1 hl
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
    | head hl hv =>
      have hop := hR.operand hg (Or.inr (Or.inl rfl))
      have he := hR.elem hop.1 (ElemFrom.list hl hv List.mem_cons_self)
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
    | tail hl hv hlt =>
      have hop := hR.operand hg (Or.inr (Or.inl rfl))
      have he := hR.elem hop.1 (ElemFrom.list hl hv (List.mem_of_getLast? hlt))
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
    | found hl hv hk =>
      have hop := hR.operand hg (Or.inr (Or.inl rfl))
      have he := hR.elem hop.1 (ElemFrom.list hl hv (List.mem_of_getElem? hk))
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
  | fallback _ hr => exact RKP.fallback_lt H hg (Family.fallback_not_leaf hr)

variable {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}

/-- **An ensured place of `query` that is not canonical** is on the reads of a supplied amount, or
a read of a canonical place of the table, or a place an element rule of one recalls outside its
instance, with the run's choice of representatives. -/
theorem ens_far (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {τ : Place}
    (hτ : Ens .query (c.widening A L) (firstMet (c.widening A L) T) e.place τ)
    (hnc : ¬ Canon (c.widening A L) (firstMet (c.widening A L) T) 0 τ τ) :
    SupWalk (c.widening A L) τ ∨
      ∃ π', π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∧
        (MayReadOwn (c.widening A L) π' τ ∨ ElemFar (c.widening A L) π' τ) := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  have reg : ∀ {σ : Place}, Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec σ →
      FramesSitedProof.HoldF (Region (c.widening A L)) σ.frame :=
    fun hσ => ids_region hS hT he hch hrep hσ
  rcases Relation.ReflTransGen.cases_tail hτ with h0 | ⟨ρ, hρ', hs⟩
  · subst h0
    exact absurd (canon_of_noZero (entry_path hS hT.1 hT.placedIn he)) hnc
  have hρ : Ens .query (c.widening A L) (firstMet (c.widening A L) T) e.place ρ := hρ'
  rcases hs with (⟨π', hc, hd⟩ | ⟨R, hm, hw⟩ | ⟨π', τ', hc, ho, hu⟩) | ⟨π', hc, hes⟩ |
    ⟨π', -, -, hw⟩
  · have hK : π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec :=
      ⟨ids_of_canon hρ hc, canonical_of_canon E hG (reg (ids_of_ens hρ)) hc⟩
    cases hd with
    | read h => exact Or.inr ⟨π', hK, Or.inl h⟩
    | unit hf hw => exact Or.inl ⟨π', _, hf, Or.inl hw⟩
  · exact absurd (walk_root_canonical E hG (reg (ids_of_ens hρ)) hm hw) hnc
  · have hπ' : Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π' :=
      ids_of_canon hρ hc
    have hFτ := demands_region E (ids_cw_widening hS hT he hch hrep hπ').1 (reg hπ')
      (.read (Ren.openRead_mayRead ho))
    exact absurd (canonical_of_canon E hG hFτ hu) hnc
  · have hπ' : Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π' :=
      ids_of_canon hρ hc
    have hfx := fixed_of_canon E hG (reg (ids_of_ens hρ)) hc
    have hL : HoldF (Legit (c.widening A L)) π'.frame :=
      ReachHold.monoF (C := CW (c.widening A L) A) (C' := Legit (c.widening A L))
        (fun _ _ => trivial) (fun _ _ _ _ h => h.2.1) (ids_cw_widening hS hT he hch hrep hπ').2
    rcases elemSrc_near hL hes with hp | hf
    · exact absurd (canonical_samePath hfx hp) hnc
    · exact Or.inr ⟨π', ⟨hπ', canon_of_fixedFrom hfx⟩, Or.inr hf⟩
  · exact absurd (gWalk_canonical hw) hnc

/-- **A non-canonical family of the record of an ensured canonical place of `query`** that is not on
the reads of a supplied amount is a far place of a canonical place of the table: of the last
canonical place on the way of sources (`FamStep`) to it, by induction on `μ`. -/
theorem fam_far (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec) :
    ∀ τ, Ens .query (c.widening A L) (firstMet (c.widening A L) T) e.place τ →
      Canon (c.widening A L) (firstMet (c.widening A L) T) 0 τ τ → ∀ a, rec τ a →
      ∀ σ ∈ a.families, ¬ Canon (c.widening A L) (firstMet (c.widening A L) T) 0 σ σ →
      ¬ SupOrigin .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec σ →
      ∃ π', π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∧
        σ ∈ RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π' := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  intro τ
  induction τ using (InvImage.wf (μ (c.widening A L) A) wellFounded_lt).induction with
  | _ τ ih =>
    intro hτ hc a ha σ hσ hnc hns
    have hK : τ ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec :=
      ⟨ids_of_ens hτ, hc⟩
    have hg := (ids_cw_widening hS hT he hch hrep hK.1).1
    rcases hfam τ a ha (ids_region hS hT he hch hrep hK.1) hc σ hσ with rfl | ⟨ρ, b, hst, hb, hσb⟩
    · exact absurd hc hnc
    · obtain ⟨-, hlt⟩ := famStep_lt hS hg hst
      have hρ : Ens .query (c.widening A L) (firstMet (c.widening A L) T) e.place ρ := by
        cases hst with
        | pass h _ => exact ens_of_read hτ hc h
        | far h => exact ens_of_elemSrc hτ hc (elemFar_src h)
        | fallback => exact ens_of_elemSrc hτ hc .fallback
      by_cases hρc : Canon (c.widening A L) (firstMet (c.widening A L) T) 0 ρ ρ
      · exact ih ρ hlt hρ hρc b hb σ hσb hnc hns
      · refine ⟨τ, hK, hnc, hns, Or.inr (Or.inr ⟨ρ, b, ?_, hρc, hb, List.mem_append_right _ hσb⟩)⟩
        cases hst with
        | pass h _ => exact Or.inl h
        | far h => exact Or.inr h
        | fallback =>
          exact (hρc (canonical_samePath
            (fixed_of_canon E hG (ids_region hS hT he hch hrep hK.1) hc) rfl)).elim

/-- **Every place of `KMat ∪ KRead` of `query` is a far place of a canonical place of the table**,
with the run's choice of representatives, exact records and the families of the records. -/
theorem rest_cover (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec)
    {π : Place}
    (h : π ∈ KMat .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∪
      KRead .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) :
    ∃ π', π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∧
      π ∈ RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π' := by
  rcases h with hm | hr
  · have hns := hm.2.2.1
    obtain ⟨hnc, hcase⟩ := kMat_cases hS hT he hG hrep hm
    rcases hcase with ⟨π', hK, hf⟩ | ⟨τ, a, hτ, ha, hπ⟩
    · exact ⟨π', hK, hnc, hns, Or.inr (Or.inl hf)⟩
    · by_cases hτc : Canon (c.widening A L) (firstMet (c.widening A L) T) 0 τ τ
      · rcases List.mem_append.mp hπ with hr' | hf'
        · exact ⟨τ, ⟨ids_of_ens hτ, hτc⟩, hnc, hns, Or.inl ((hrep τ a ha).readsOwn π hr')⟩
        · exact fam_far hS hT he hG hrep hfam τ hτ hτc a ha π hf' hnc hns
      · rcases ens_far hS hT he hG hrep hτ hτc with hsw | ⟨π', hK, hrf⟩
        · exact absurd (Or.inr ⟨τ, a, hτ, hsw, ha, hπ⟩) hns
        · exact ⟨π', hK, hnc, hns, Or.inr (Or.inr ⟨τ, a, hrf, hτc, ha, hπ⟩)⟩
  · obtain ⟨π', hK, hN⟩ := kRead_reads hS hT he hG hrep hr
    exact ⟨π', hK, hN.2, hr.2.2.1, Or.inl hN.1⟩

/-- **A set covered by the far places of a finitely held set, from weights**: if every place of `S`
is in `G π'` for some `π' ∈ K`, `K` is held by a finset, each `G π'` by `r π'` places, and the
weights over every finite subset of `K` sum to at most `n`, then `S` is held by `n` places. -/
theorem finLe_of_weights {S K : Set Place} {G : Place → Set Place} {m : Nat} (r : Place → Nat)
    (n : Nat) (hK : FinLe K m) (hcov : ∀ π ∈ S, ∃ π', π' ∈ K ∧ π ∈ G π')
    (hr : ∀ π' ∈ K, FinLe (G π') (r π'))
    (hsum : ∀ s : Finset Place, (∀ π' ∈ s, π' ∈ K) → ∑ π' ∈ s, r π' ≤ n) : FinLe S n := by
  obtain ⟨t, ht, -⟩ := hK
  let s : Finset Place := t.filter (· ∈ K)
  have hs : ∀ π' ∈ s, π' ∈ K := fun π' h => (Finset.mem_filter.mp h).2
  let u : Finset Place := s.attach.biUnion fun x => Classical.choose (hr x.1 (hs x.1 x.2))
  refine ⟨u, fun π hπ => ?_, ?_⟩
  · obtain ⟨π', hK', hG⟩ := hcov π hπ
    have hmem : π' ∈ s := Finset.mem_filter.mpr ⟨ht π' hK', hK'⟩
    exact Finset.mem_biUnion.mpr ⟨⟨π', hmem⟩, Finset.mem_attach _ _,
      (Classical.choose_spec (hr π' (hs π' hmem))).1 π hG⟩
  · calc u.card ≤ ∑ x ∈ s.attach, (Classical.choose (hr x.1 (hs x.1 x.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ s.attach, r x.1 :=
          Finset.sum_le_sum fun x _ => (Classical.choose_spec (hr x.1 (hs x.1 x.2))).2
      _ = ∑ π' ∈ s, r π' := Finset.sum_attach s r
      _ ≤ n := hsum s hs

/-- **`KMat ∪ KRead` of `query` from weights per canonical place**: with the families of the records
(`FamsRec`), if the far places of each canonical place of the table are held by `r π'` places, and these weights over every finite set of
canonical places of the table sum to at most `n`, then `KMat ∪ KRead` is held by `n` places. -/
theorem rest_of_weights (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec)
    (r : Place → Nat) (n : Nat)
    (hr : ∀ π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec,
      FinLe (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π') (r π'))
    (hsum : ∀ s : Finset Place,
      (∀ π' ∈ s, π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) →
        ∑ π' ∈ s, r π' ≤ n) :
    FinLe (KMat .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∪
      KRead .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) n := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  exact finLe_of_weights r n (canon_widening_exact hS hT he hch hrep)
    (fun π hπ => rest_cover hS hT he hG hrep hfam hπ) hr hsum

end Lemma.Link.RoomCount
