module
public import Proofs.Query.RoomLedgerUniv
public import Proofs.Query.QueryClose

/-! Layer 9 of the room (route B), lc-run-23: **the universe of a run per table** (rd-run-24 job 2).

The roots reached are charged against the table of roots met (`Univ.reached`), so the universe sets
`reached T := Xr T` and `rmax := Sw`; the objects charged against a table are `RObjs` of `Xr T`, the
canonical instances `CI T` and the places of the universe, and the objects of the request are those
of `Sreq` (`UnivRun`).

- `univT`, `univT_run`: the universe and its `UnivRun`, for monotone `Xr` and `CI`.
- `univT_reached_le`: the roots reached charged against a table whose roots are on the way
  (`RootsWay`) and sited are at most `rmax = Sw` (`UnivRun.reached_card`); so
  `univT_runLedger_reached` gives the field `RunLedger.reached`, and `univT_rootCover_card` the card
  of `RootCover` at the table `ins w T R`.
- `univT_counts_reached`: the field `UnivCounts.reached` (`rmax ≤ Sw`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link Lemma.Link.RoomLedger Lemma.Link.QueryWorld
  Lemma.Link.QueryClose
  Lemma.Proofs

section UnivT

variable {w : World} {A : Annotations}

/-- `RObjs` grows with the roots and the canonical instances. -/
theorem rObjs_mono {X X' : Finset Key} {CI CI' : Finset Instance} (pb : Key → Nat)
    (Ps : Finset Place) (hX : X ⊆ X') (hCI : CI ⊆ CI') :
    RObjs w A X CI pb Ps ⊆ RObjs w A X' CI' pb Ps := by
  unfold RObjs globObjs
  refine Finset.union_subset_union (Finset.biUnion_subset_biUnion_of_subset_left _ hX)
    (Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.biUnion_subset_biUnion_of_subset_left _ hCI)
      (Finset.biUnion_subset_biUnion_of_subset_left _ hX))
      (Finset.biUnion_subset_biUnion_of_subset_left _ hX))
      (Finset.biUnion_subset_biUnion_of_subset_left _ hX))

/-- **The universe of a run per table**: the request objects are `S`, the
fixed objects also include the wildcard walks of the units, the
roots reached charged against `T` are `Xr T` with `rmax` their bound, the objects charged against
`T` are `RObjs` of `Xr T`, `CI T` and the places `places`. -/
noncomputable def univT (w : World) (A : Annotations) (S units : Finset SObj) (runs : Finset Place)
    (dr mult : Place → Nat) (memo : Finset (Sym2 Key × SObj)) (places : Finset Place)
    (Xr : List Key → Finset Key) (hXr : ∀ T T', T <+: T' → Xr T ⊆ Xr T')
    (CI : List Key → Finset Instance) (hCI : ∀ T T', T <+: T' → CI T ⊆ CI T') (pb : Key → Nat)
    (rmax : Nat) (raw : Finset SObj := ∅) : Univ where
  obj := S ∪ units
  runs := runs
  dr := dr
  mult := mult
  memo := memo
  places := places
  reached := Xr
  reachedMono := hXr
  rmax := rmax
  req := S
  rawRoutes := raw
  robj := fun T => RObjs w A (Xr T) (CI T) pb places ∪ raw
  robjMono := fun T T' h => Finset.union_subset_union (rObjs_mono pb places (hXr T T' h) (hCI T T' h)) Finset.Subset.rfl

variable {runs : Finset Place} {dr mult : Place → Nat} {memo : Finset (Sym2 Key × SObj)}
  {places : Finset Place} {Xr : List Key → Finset Key} {hXr : ∀ T T', T <+: T' → Xr T ⊆ Xr T'}
  {CI : List Key → Finset Instance} {hCI : ∀ T T', T <+: T' → CI T ⊆ CI T'} {pb : Key → Nat}
  {rmax : Nat}

/-- **`UnivRun` of the universe per table**, with the objects of the request `Sreq`. -/
theorem univT_run (M : Memo) (atOf : Key → ReadAt) (ks : List Key) {N : Nat}
    (units : UnitBudget w A N) (raw : Finset SObj := ∅) :
    UnivRun (univT w A (Sreq w.ctx M atOf ks).toFinset units.choose runs dr mult memo places Xr hXr CI hCI pb
      rmax raw) w A M atOf ks Xr CI pb where
  req := rfl
  obj := fun x => Finset.mem_union.trans (or_congr Iff.rfl (units.choose_spec.1 x))
  robj := fun _ => rfl
  reached := fun _ => rfl

/-- **The roots reached charged against a table are at most `Sw`** when the table's roots are on
the way (`RootsWay`, under the class choice of the table) and sited (`UnivRun.reached_card`). -/
theorem univT_reached_le {L : Limits} (E : Env w A L) {r : Key → Option ReqVal}
    (hreq : ReqRowsIn r L.rows) (S units : Finset SObj) {T : List Key} (hGM : GoodMet w T)
    (hX : RootsWay w A r (firstMet w T) (Xr T)) (hs : ∀ R ∈ Xr T, Sited w R) :
    ((univT w A S units runs dr mult memo places Xr hXr CI hCI pb (Sw w.ctx.prog A L.rows)).reached
      T).card ≤ (univT w A S units runs dr mult memo places Xr hXr CI hCI pb
        (Sw w.ctx.prog A L.rows)).rmax := by
  show (Xr T).card ≤ Sw w.ctx.prog A L.rows
  exact roots_card_le E (firstMet_choice E (goodMet_roots hGM)) hreq hX hs

/-- **The field `RunLedger.reached`** for the universe per table with `rmax = Sw`, from the tables of
the run: good, with their roots on the way and sited. -/
theorem univT_runLedger_reached {L : Limits} (E : Env w A L) {r : Key → Option ReqVal}
    (hreq : ReqRowsIn r L.rows) (S units : Finset SObj) {G : List Key → Prop}
    (hG : ∀ T, G T → GoodMet w T ∧ RootsWay w A r (firstMet w T) (Xr T) ∧ ∀ R ∈ Xr T, Sited w R) :
    ∀ T, G T → ((univT w A S units runs dr mult memo places Xr hXr CI hCI pb
      (Sw w.ctx.prog A L.rows)).reached T).card ≤ (univT w A S units runs dr mult memo places Xr hXr CI
        hCI pb (Sw w.ctx.prog A L.rows)).rmax := by
  intro T hT
  obtain ⟨hGM, hX, hs⟩ := hG T hT
  exact univT_reached_le E hreq S units hGM hX hs

/-- **The card of `RootCover`** at the table `ins w T R` for the universe per table with
`rmax = Sw`, from that table good, with its roots on the way and sited. -/
theorem univT_rootCover_card {L : Limits} (E : Env w A L) {r : Key → Option ReqVal}
    (hreq : ReqRowsIn r L.rows) (S units : Finset SObj) {T : List Key} {R : Key}
    (hGM : GoodMet w (ins w T R)) (hX : RootsWay w A r (firstMet w (ins w T R)) (Xr (ins w T R)))
    (hs : ∀ R' ∈ Xr (ins w T R), Sited w R') :
    ((univT w A S units runs dr mult memo places Xr hXr CI hCI pb (Sw w.ctx.prog A L.rows)).reached
      (ins w T R)).card ≤ (univT w A S units runs dr mult memo places Xr hXr CI hCI pb
        (Sw w.ctx.prog A L.rows)).rmax :=
  univT_reached_le E hreq S units hGM hX hs

/-- **The field `UnivCounts.reached`** for the universe per table with `rmax = Sw`. -/
theorem univT_counts_reached {P : Program} {N : Nat} (S units : Finset SObj) :
    (univT w A S units runs dr mult memo places Xr hXr CI hCI pb (Sw P A N)).rmax ≤ Sw P A N :=
  le_refl _

end UnivT

end Lemma.Link.RoomCount
