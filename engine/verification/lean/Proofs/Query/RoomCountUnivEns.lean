module
public import Proofs.Query.RoomCountPlaces

/-! Layer 9 of the room (route B): **the concrete universe of the ledger** (`RoomLedger.Univ`) on
the places the run ensures (`Ens`, `RoomCountPlaces`), and `UnivFits` from the counts of its sets.

- `ComputedE`: the canonical places of the places the run ensures, the places whose abstract step
  runs (`World::advance` computes only a canonical place) (`runs`). Every one is a place of the
  table (`computedE_ids`: `World::canonicalize` gives it an id).
- `MetE`: the roots that canonicalizing a place the run ensures meets; `MetReachedE`: those reached
  (`reached`).
- The cells charged to one run at a place (`dr`), the runs at a place (`mult`, the planner's
  `Occ.runs = 1 + Occ.rrOne`, rp-run-3), the hash-consed objects (`obj`), the objects of the
  renamer's memo (`memo`) and the places of the table (`places`) are arguments (rd-run-10's `Univ`).
- `runCount_lt`: the premise of `ledger_open` (`count π < U.mult π`) from the run facts of the step
  at `π` (every earlier run at `π` ended at a distinct place it named by `Err`, each read by the
  record at `π`, at most `rrOne` of them).

The sets are finite when `Ens` is (`computedE_finite`, `metE_finite`); `univ` takes that finiteness
as an argument (`hE`), which is not proven here. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link Lemma.Link.RoomLedger Lemma.Proofs

section Sets

variable (k : RunKind) (w : World) (ch : Key → Key) (π₀ : Place)

/-- The canonical places of the places the run ensures: the places whose abstract step runs. -/
def ComputedE (π : Place) : Prop := ∃ ρ, Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π

/-- The roots that canonicalizing a place the run ensures meets. -/
def MetE (R : Key) : Prop := ∃ σ, Ens k w ch π₀ σ ∧ Meets w ch 0 σ R

/-- The roots met that are reached. -/
def MetReachedE (R : Key) : Prop := MetE k w ch π₀ R ∧ ∃ dd, Ren.Reached w R dd

end Sets

section Finite

variable {k : RunKind} {w : World} {ch : Key → Key} {π₀ : Place}

/-- **A place whose step runs is a place of the table** (`World::canonicalize` gives it an id). -/
theorem computedE_ids {rec : Place → ARec → Prop} {π : Place} (h : ComputedE k w ch π₀ π) :
    Ids k w ch π₀ rec π := by
  obtain ⟨ρ, hρ, hc⟩ := h
  exact ids_of_canon hρ hc

theorem computedE_finite (hE : {σ | Ens k w ch π₀ σ}.Finite) :
    {π | ComputedE k w ch π₀ π}.Finite := by
  refine (hE.biUnion fun ρ _ => canon_finite (w := w) (ch := ch) 0 ρ).subset ?_
  rintro π ⟨ρ, hρ, hc⟩
  exact Set.mem_biUnion hρ hc

theorem metE_finite (hE : {σ | Ens k w ch π₀ σ}.Finite) : {R | MetE k w ch π₀ R}.Finite := by
  refine (hE.biUnion fun σ _ =>
    meets_finite (w := w) (ch := ch) (Place.path σ).length 0 σ (by omega)).subset ?_
  rintro R ⟨σ, hσ, hm⟩
  exact Set.mem_biUnion hσ hm

theorem metReachedE_finite (hE : {σ | Ens k w ch π₀ σ}.Finite) :
    {R | MetReachedE k w ch π₀ R}.Finite :=
  (metE_finite hE).subset fun _ h => h.1

end Finite

/-! ## The universe -/

section Univ

variable {k : RunKind} {w : World} {ch : Key → Key} {π₀ : Place}

/-- **The concrete universe of the ledger** for the run `k` from the entry `π₀` in the world `w`
with the class choice `ch`, when the places it ensures are finitely many (`hE`): the runs at the
canonical places of `Ens`, the roots met that are reached; the objects of the runs at a place, the
hash-consed objects, the cells of one run and the runs at a place, the memo objects and the places
of the table are given. -/
noncomputable def univ (hE : {σ | Ens k w ch π₀ σ}.Finite) (obj : Finset SObj)
    (dr mult : Place → Nat) (memo : Finset (Sym2 Key × SObj)) (places : Finset Place) :
    Univ where
  obj := obj
  runs := (computedE_finite hE).toFinset
  dr := dr
  mult := mult
  memo := memo
  places := places
  reached := fun _ => (metReachedE_finite hE).toFinset
  rmax := (metReachedE_finite hE).toFinset.card

theorem mem_univ_runs (hE : {σ | Ens k w ch π₀ σ}.Finite) (obj : Finset SObj)
    (dr mult : Place → Nat) (memo : Finset (Sym2 Key × SObj)) (places : Finset Place)
    {π : Place} : π ∈ (univ hE obj dr mult memo places).runs ↔ ComputedE k w ch π₀ π := by
  simp [univ]

/-- **The open counts of layer 9** for a universe (room_design 4.3: G14W, CNT, REN, WALK): the runs
weighted by their number and `Dr`, the cells of one run at a place, the hash-consed objects, the
memo objects, the places of the table, the roots reached. -/
structure UnivCounts (P : Program) (A : Annotations) (N : Nat) (U : Univ) (Dr : Place → Nat) :
    Prop where
  runs : (∑ π ∈ U.runs, U.mult π * Dr π) + (normObjs U.runs).card ≤ Hq0 P A N
  step : ∀ π ∈ U.runs, U.dr π ≤ Dr π
  obj : U.obj.card ≤ Hsup P + Hureq P A N
  memo : ∀ t, (U.memoAt t).card ≤ Hren P A N
  places : U.places.card ≤ Pid P A N
  reached : U.rmax ≤ Sw P A N

/-- **`UnivFits` of a universe** from the open counts: `base` from the run of `total`
(`total_heap_le_H0`). -/
theorem univFits_of_counts (hSR : StepRefines) (hC : StepCursor)
    (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L' : Limits}
    {memo0 : eval.outcome.Memo} (hr : CtxRep ctx heap c) (hw : WfCtx ctx heap)
    (hi : InitialHeap heap) (hc : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann L')
    (htot : eval.total ctx heap = .ok (memo0, heap1)) {U : Univ} {Dr : Place → Nat}
    (hn : UnivCounts c.prog c.ann L'.rows U Dr) :
    UnivFits c.prog c.ann L'.rows U Dr heap1 where
  base := total_heap_le_H0 hSR hC hdet hr hw hi hc hδ hS htot
  runs := fun T => by
    have sub : U.activeRuns T ⊆ U.runs := Finset.filter_subset _ _
    exact (Nat.add_le_add (Finset.sum_le_sum_of_subset sub)
      (Finset.card_le_card (normObjs_mono sub))).trans hn.runs
  step := hn.step
  obj := hn.obj
  memo := hn.memo
  places := hn.places
  reached := hn.reached

/-- **The places of a set held by a finset of at most `n`, exactly** (lc-run-22): its members are
the places of the set and no other (`placesOf` may hold others, so no count over its members, such
as rp-run-11's `GivenRelCount`, follows from the set). -/
noncomputable def placesE {S : Set Place} {n : Nat} (h : FinLe S n) : Finset Place :=
  (Set.Finite.subset (Classical.choose h).finite_toSet
    (fun _ hπ => (Classical.choose_spec h).1 _ hπ)).toFinset

theorem mem_placesE {S : Set Place} {n : Nat} (h : FinLe S n) {π : Place} :
    π ∈ placesE h ↔ π ∈ S := by
  simp [placesE]

theorem placesE_card {S : Set Place} {n : Nat} (h : FinLe S n) : (placesE h).card ≤ n := by
  refine (Finset.card_le_card fun π hπ => ?_).trans (Classical.choose_spec h).2
  exact (Classical.choose_spec h).1 π ((mem_placesE h).mp hπ)

/-- **The field `places` of `UnivCounts`** for the universe whose places are those of the table,
exactly (`placesE`, `mem_placesE` with the membership lemmas of `RoomCountPlaces`); it has at most
`Pid` places. -/
theorem univ_places_le {rec : Place → ARec → Prop} {P : Program} {A : Annotations} {N : Nat}
    (hE : {σ | Ens k w ch π₀ σ}.Finite) (obj : Finset SObj) (dr mult : Place → Nat)
    (memo : Finset (Sym2 Key × SObj)) (h : PlaceCounts k w ch π₀ rec P A N) :
    (univ hE obj dr mult memo (placesE (places_fit k w ch π₀ rec h))).places.card ≤ Pid P A N :=
  placesE_card (places_fit k w ch π₀ rec h)

end Univ

/-! ## The runs at a place (the premise of `ledger_open`) -/

/-- **A run at `π` may open while the runs at `π` are below `1 + m`**: when every run at `π` so far
ended `Err` at a place that no other run at `π` named (`errs`, no duplicates), each read by the
record at `π` (a finset `R` of at most `m` places, `m = Occ.rrOne` of the occurrence of `π`,
rp-run-3), the runs at `π` so far are at most `m`, so one more keeps them within `1 + m`. -/
theorem runCount_lt (rs : Runs) (π : Place) (errs : List Place) (R : Finset Place) (m : Nat)
    (hrun : (rs.map Prod.fst).count π ≤ errs.length) (hnd : errs.Nodup) (hsub : ∀ x ∈ errs, x ∈ R)
    (hcard : R.card ≤ m) : (rs.map Prod.fst).count π < 1 + m := by
  have : errs.toFinset.card = errs.length := List.toFinset_card_of_nodup hnd
  have h2 : errs.toFinset ⊆ R := fun x hx => hsub x (List.mem_toFinset.mp hx)
  have := Finset.card_le_card h2
  omega

end Lemma.Link.RoomCount
