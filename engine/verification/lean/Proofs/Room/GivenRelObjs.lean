module
public import Proofs.Room.RouteObjs

/-! rp-run-11: **the keys below the root of a node at its `given`s**, within the third sum of
`Room.Hglob`.

`Machine::visit_given` (machine.rs) runs at a canonical place of a node at a `given` that no
argument binds and interns `rel`, the parts of the path of the instance of the place after the root
of the node (its innermost root), with their prefixes (rd-run-23: no other step interns those keys,
`compute` interns absolute keys only). Those keys are below the root, not on it, so they are not
among the keys of the edges to it (`routeObjs`): the keys of the edges to a root `R` are prefixes of
the parts of `R` after a root on it, those of `rel` extend `R`.

Per root `R` met, the keys `visit_given` may intern below it are those of the places of the table
whose innermost root is `R` (`givenRelObjs`). The count per root is the premise `GivenRelCount`:
the key below the root of an instance of its own region ends with an application and at most
`bmax` positions (`Step.apply`), and its prefixes are those of the instance that the application is
in, so each instance of the own region adds at most `1 + bmax` keys, `(1 + bmax) * Σ_g ownFrames dd
g` per root of `dd`.

- `givenRel_key_mem`: the keys `RelCover` asks for are among `givenRelObjs` of the innermost root of
  the place.
- `givenRelObjs_card_le`: with `GivenRelCount`, the keys below the roots on the way are within the
  third sum of `Hglob`.
- `globRouteGiven_card_le_walk`: the objects of the global walks, the keys of the edges and the keys
  below the roots at the `given`s are within `Hglob` (the form of `globRoute_card_le_walk`). -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.BoundProof Lemma.Ir.OutcomeChain
  Lemma.Link.RoomLedger Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal} {ch : Key → Key}

/-- **The keys below the root `R` at the places `Ps`**: for each place of `Ps` whose path has `R`
as its innermost root, the nonempty prefixes of the rest of its path after `R`. -/
noncomputable def givenRelObjs (Ps : Finset Place) (R : Key) : Finset SObj :=
  (Ps.filter fun σ => R <+: Place.path σ ∧ Innermost (Place.path σ) R.length).biUnion fun σ =>
    (((Place.path σ).drop R.length).inits.tail.map SObj.key).toFinset

/-- The innermost root of a key is at most its length. -/
theorem innermost_le_length {k : Key} {b : Nat} (hb : Innermost k b) : b ≤ k.length := by
  rcases hb with ⟨rfl, -⟩ | ⟨⟨-, l, -, hp⟩, -⟩
  · exact Nat.zero_le _
  · have := (List.getElem?_eq_some_iff.mp hp).1
    omega

/-- **A key `RelCover` asks for is a key below the innermost root of the place**: a nonempty prefix
of the rest of the path of the instance of a place of `Ps` after its innermost root `b` is in
`givenRelObjs Ps` of the first `b` parts of that path. -/
theorem givenRel_key_mem {Ps : Finset Place} {σ : Place} (hσ : σ ∈ Ps) {b : Nat}
    (hb : Innermost (Place.path σ) b) {k : Key} (hk : k <+: σ.frame.instance.path.drop b)
    (hne : k ≠ []) : SObj.key k ∈ givenRelObjs Ps ((Place.path σ).take b) := by
  have hlen : ((Place.path σ).take b).length = b := by
    rw [List.length_take]
    exact Nat.min_eq_left (innermost_le_length hb)
  unfold givenRelObjs
  refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, List.take_prefix _ _, ?_⟩, ?_⟩
  · rw [hlen]
    exact hb
  · rw [hlen]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, mem_inits_tail hk hne, rfl⟩)

/-- The instances of the own region of a root of `dd`, together. -/
noncomputable def ownSum (P : Program) (A : Annotations) (N dd : Nat) : Nat :=
  ((List.range P.definitions.length).map (ownFrames P A N dd)).sum

/-- **Premise (rp-run-11, for LC): the keys below a root met at the `given`s of its node** are at
most `1 + bmax` per instance of the own region of the root: for every root `R` of `X` at the site of
`dd`, `givenRelObjs Ps R` has at most `(1 + bmax) * Σ_g ownFrames dd g` members. -/
def GivenRelCount (w : World) (A : Annotations) (L : Limits) (Ps : Finset Place) (X : Finset Key) :
    Prop :=
  ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
    (givenRelObjs Ps R).card ≤
      (1 + bmax w.ctx.prog A L.rows) * ownSum w.ctx.prog A L.rows dd

/-- The third sum of `Hglob`, with `ownSum`. -/
theorem hglob3_eq (P : Program) (A : Annotations) (N : Nat) :
    ((List.range P.definitions.length).map fun dd =>
        rootsMet P A N dd * ((1 + bmax P A N) * ownSum P A N dd)).sum =
      (1 + bmax P A N) * ((List.range P.definitions.length).map fun dd =>
        rootsMet P A N dd * ((List.range P.definitions.length).map (ownFrames P A N dd)).sum).sum := by
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun dd _ => ?_
  unfold ownSum
  ring

/-- **The keys below the roots on the way at the `given`s are within the third sum of `Hglob`**,
from `GivenRelCount` (`card_biUnion_roots`: the roots of `dd` at most `rootsMet dd`). -/
theorem givenRelObjs_card_le (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (Ps : Finset Place) (hc : GivenRelCount w A L Ps X) :
    (X.biUnion (givenRelObjs Ps)).card ≤
      (1 + bmax w.ctx.prog A L.rows) * ((List.range w.ctx.prog.definitions.length).map fun dd =>
        rootsMet w.ctx.prog A L.rows dd *
          ((List.range w.ctx.prog.definitions.length).map (ownFrames w.ctx.prog A L.rows dd)).sum).sum := by
  rw [← hglob3_eq]
  refine card_biUnion_roots E hch hreq hX (givenRelObjs Ps)
    (fun dd => (1 + bmax w.ctx.prog A L.rows) * ownSum w.ctx.prog A L.rows dd) fun R hR => ?_
  obtain ⟨κ, l, rfl, -⟩ := hX R hR
  obtain ⟨dd, hdd, hlt, -⟩ := sited_root_len E (hs _ hR) ⟨κ, l, rfl⟩ (hrows _ hR)
  exact ⟨dd, hdd, hlt, hc _ hR dd hdd⟩

/-- **The objects of the global walks, the keys of the edges and the keys below the roots at the
`given`s are within `Hglob`** (the form of `globRoute_card_le_walk`, with `GivenRelCount` of the
places `Ps`). -/
theorem globRouteGiven_card_le_walk (E : Env w A L)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) (hreq : ReqRowsIn r L.rows) {T : List Key}
    (hGM : GoodMet w T) {X : Finset Key} (hX : RootsWay w A r (firstMet w T) X)
    (hs : ∀ R ∈ X, Sited w R) (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) (CI : Finset Instance)
    (hCI : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path)
    (pb : Key → Nat) (hpb : ∀ R ∈ X, pb R = 0 ∨ RootAt R (pb R)) (Ps : Finset Place)
    (hc : GivenRelCount w A L Ps X) :
    (globObjs w A CI X pb ∪ X.biUnion routeObjs ∪ X.biUnion (givenRelObjs Ps)).card ≤
      Hglob w.ctx.prog A L.rows := by
  have hch := firstMet_choice E (goodMet_roots hGM)
  have h12 := globRoute_card_le_two E hrq hreq hGM hX hs hrows CI hCI pb hpb
  have h3 := givenRelObjs_card_le E hch hreq hX hs hrows Ps hc
  unfold Hglob
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h12 h3)

end Lemma.Link.RoomCount
