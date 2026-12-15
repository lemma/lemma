module
public import Proofs.Query.RustWorldElemsAdd
public import Proofs.Query.RustWorldRulesAStep

/-! Part C9c of goal 5, run 1: what the element functions of `world.rs` that recall records share.

- `elems_add_spec`: `Elems::add` of a record adds its elements (`ThunksOf`) and its families
  (`PlacesOf`).
- `ElemsPost`: what an element function of `compute` gives, against `srcs` of QueryRecord.lean: a
  world that keeps the world it got and the records of its finished places (`StpR`), within a
  load, with `CellsSmall` kept; on `Ok`, the places `Fin R` finished and the elements and families
  of the records of the places `Src R` added (`R` the map of the records of the world after it,
  `recOf`); on `Err`, a place not finished of which `Er R` holds. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## `Elems::add` -/

/-- The items of a list related one to one with those of another, by a relation that is a function
of the first. -/
theorem mem_of_forall₂_fun {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hR : ∀ x a b, R x a → R x b → a = b) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | @cons x y0 xs ys hxy _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl hxy
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (hR x _ _ h hxy)
      · exact Or.inr h

theorem forall₂_left_ex {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ x ∈ xs, ∃ y, R x y := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, hxy⟩
    · exact ih z hz

/-- **`Elems::add`** of the record `r` standing for `a`: its elements and its families added. -/
theorem elems_add_spec {heap : eval.heap.Heap} {ps : List Place} {el : eval.query.world.Elems}
    {E0 : Thunk → Prop} {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0)
    (hF : PlacesOf ps el.families F0) {r : eval.query.table.Record} {a : ARec}
    (hr : RecordRep nodes heap ps r a) (hroomC : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    (hroomP : 2 * ps.length + 2 ≤ Usize.max) :
    eval.query.world.Elems.add el r ⦃ e =>
      ThunksOf nodes heap e.elems (fun t => E0 t ∨ t ∈ a.elems) ∧
      PlacesOf ps e.families (fun σ => F0 σ ∨ σ ∈ a.families) ⦄ := by
  obtain ⟨ts, hts, htt, hEi⟩ := hE
  obtain ⟨xs, hxs, hxl, hFi⟩ := hF
  obtain ⟨-, ⟨us, hus, huf⟩, ⟨fs, hfs, hff⟩, -⟩ := hr
  have hut : ∀ i ∈ us, ∃ t, ThunkRep nodes heap i t := forall₂_left_ex huf
  have hfl : ∀ i ∈ fs, i < ps.length := fun i hi => by
    obtain ⟨σ, hσ⟩ := forall₂_left_ex hff i hi
    exact (List.getElem?_eq_some_iff.mp hσ).1
  have hl1 := thunksOf_length hts htt
  have hl2 := thunksOf_length hus hut
  have hl3 := placesOf_length hxs hxl
  have hl4 := placesOf_length hfs hfl
  unfold eval.query.world.Elems.add
  step with idSet_insert_all_spec hts hus (by omega) as ⟨b1, is, hb1, his⟩
  step with idSet_insert_all_spec hxs hfs (by omega) as ⟨b2, is1, hb2, his1⟩
  refine ⟨⟨_, his, fun i hi => ?_, fun t => ?_⟩, ⟨_, his1, fun i hi => ?_, fun σ => ?_⟩⟩
  · rcases mem_idUnion.mp hi with hi | hi
    · exact htt i hi
    · exact hut i hi
  · show E0 t ∨ t ∈ a.elems ↔ _
    rw [hEi t, mem_of_forall₂_fun huf (fun i a b ha hb => thunkRep_fun' i a b ha hb) t]
    simp only [mem_idUnion]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, Or.inl hi, h⟩
      · exact ⟨i, Or.inr hi, h⟩
    · rintro ⟨i, hi | hi, h⟩
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr ⟨i, hi, h⟩
  · rcases mem_idUnion.mp hi with hi | hi
    · exact hxl i hi
    · exact hfl i hi
  · show F0 σ ∨ σ ∈ a.families ↔ _
    rw [hFi σ, mem_of_forall₂_fun hff (fun i a b ha hb => by rw [ha] at hb; cases hb; rfl) σ]
    simp only [mem_idUnion]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, Or.inl hi, h⟩
      · exact ⟨i, Or.inr hi, h⟩
    · rintro ⟨i, hi | hi, h⟩
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr ⟨i, hi, h⟩

/-- The set of families of a list of places of `ps` is a `PlacesOf`, kept when `ps` grows. -/
theorem placesOf_mono' {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    {S : Place → Prop} (h : PlacesOf ps s S) : PlacesOf ps' s S := placesOf_mono hp h

/-! ## The post of an element function -/

/-- **What an element function of `compute` gives** from the world `W0` of the places `ps0`, the
elements standing for `E0` and the families holding the places of `F0`: a world that keeps it and
the records of its finished places (`StpR`) within the load `B`, with `CellsSmall` kept; on `Ok`,
the places `Fin R` finished, and the elements and families of the records of the places `Src R`
added; on `Err`, a place not finished of which `Er R` holds. `R` is the map of the records of the
world after it (`recOf`). -/
def ElemsPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (B : Nat)
    (Fin Src : (Place → ARec) → List Place) (E0 : Thunk → Prop) (F0 : Place → Prop)
    (Er : (Place → ARec) → Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    (CellsSmall heap0 → CellsSmall q.2.2.1) ∧
    (q.1 = .Ok () →
      (∀ σ ∈ Fin (recOf nodes q.2.1 q.2.2.1 ps'), ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => E0 t ∨
        ∃ ρ ∈ Src (recOf nodes q.2.1 q.2.2.1 ps'), t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => F0 σ ∨
        ∃ ρ ∈ Src (recOf nodes q.2.1 q.2.2.1 ps'), σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      Er (recOf nodes q.2.1 q.2.2.1 ps') σ)

/-! ## Bounds -/

/-- The load after one turn of a loop that takes an element (at most four cells and cells held)
and recalls its place. -/
def elsStep (g : Nat → Nat) (n : Nat) : Nat := recF g (n + 4)

theorem grows_elsStep {g : Nat → Nat} (hg : Grows g) : Grows (elsStep g) := by
  have hR := grows_recF hg
  refine ⟨fun a b h => hR.1 (by omega), fun n => ?_⟩
  have := hR.2 (n + 4)
  unfold elsStep
  omega

/-- The bound of a function that recalls a list place, then turns over its lists or its elements
(at most as many as the cells after the recall). -/
def elsF (g : Nat → Nat) (n : Nat) : Nat := (elsStep g)^[recF g n] (recF g n)

theorem grows_elsF {g : Nat → Nat} (hg : Grows g) : Grows (elsF g) := by
  have hS := grows_elsStep hg
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold elsF
    exact (iterate_mono hS _ (hR.1 hab)).trans (iterate_le_iterate hS (hR.1 hab) _)
  · exact (hR.2 n).trans (le_iterate hS _ _)

theorem le_elsF {g : Nat → Nat} (hg : Grows g) {k n : Nat} (hk : k ≤ recF g n) :
    (elsStep g)^[k] (recF g n) ≤ elsF g n :=
  iterate_le_iterate (grows_elsStep hg) hk (recF g n)

end Lemma.Link.QueryWorld
