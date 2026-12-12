module
public import Proofs.Query.RustWorldSwap

/-! Part C9b of goal 5: **the records that the rule functions read.**

Two exact records of one place need not be the same (`ARec.Rep` fixes the elements of a place only
up to the ready elements of its families), so the rule functions of `compute` are stated against
the records the Rust world holds, not against any exact map.

1. A Rust record stands for one Lean record (**`recordRep_unique`**): the ids of its sets are its
   items, and a cell stands for one value and one thunk (`valueRep_fun'`, `thunkRep_fun'`), also
   after the heap grows and the table of places grows.
2. The record of a finished place is kept (**`RecKeep`**): by the padding of `World::id`, the growth
   of `materialize`, and the finishing of a place that was not finished. With `KeepsA` this is
   **`KeepsR`**, closed under `refl`, `trans`.
3. The map of the world (**`recOf`**): the Lean record of the Rust record of each finished place.
   It is the one record of a finished place (`recOf_eq`), exact (`recOf_rep`), and it stays the same
   for a place finished earlier while the world grows (**`recOf_stable`**), so the maps of the
   worlds along the loops of `compute` agree on the places finished when read. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## A Rust record stands for one Lean record -/

theorem forall₂_fun {α β : Type} {R : α → β → Prop} (hR : ∀ a b c, R a b → R a c → b = c) :
    ∀ {xs : List α} {A B : List β}, List.Forall₂ R xs A → List.Forall₂ R xs B → A = B
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hR _ _ _ h1 h2, forall₂_fun hR t1 t2]

theorem idSetRep_fun {s : eval.query.table.IdSet} {xs ys : List Nat} (h1 : IdSetRep s xs)
    (h2 : IdSetRep s ys) : xs = ys :=
  h1.1.symm.trans h2.1

theorem partsRep_fun {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {P Q : AParts} (h1 : PartsRep nodes heap p P)
    (h2 : PartsRep nodes heap p Q) : P = Q := by
  obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := h1
  obtain ⟨⟨ls', hl', hlf'⟩, ⟨is', hi', hif'⟩, ⟨os', ho', hof'⟩⟩ := h2
  cases idSetRep_fun hl hl'
  cases idSetRep_fun hi hi'
  cases idSetRep_fun ho ho'
  have e1 := forall₂_fun valueRep_fun' hlf hlf'
  have e2 := forall₂_fun (fun i a b ha hb => instRep_fun i a b ha hb) hif hif'
  have e3 := forall₂_fun valueRep_fun' hof hof'
  cases P; cases Q
  simp only at e1 e2 e3
  rw [e1, e2, e3]

theorem repRep_fun {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A B : ARep} (h1 : RepRep nodes heap r A)
    (h2 : RepRep nodes heap r B) : A = B := by
  cases r <;> cases A <;> cases B <;> simp only [RepRep] at h1 h2
  · rw [partsRep_fun h1 h2]
  · rw [valueRep_fun' _ _ _ h1 h2]
  · rw [← h1.1, ← h2.1, partsRep_fun h1.2 h2.2]

theorem placeAt_fun' {ps : List Place} : ∀ (i : Nat) (a b : Place), ps[i]? = some a →
    ps[i]? = some b → a = b :=
  placeAt_fun

/-- On one heap and one table of places, a Rust record stands for one Lean record. -/
theorem recordRep_fun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {r : eval.query.table.Record} {a b : ARec} (h1 : RecordRep nodes heap ps r a)
    (h2 : RecordRep nodes heap ps r b) : a = b := by
  obtain ⟨r1, ⟨ts, ht, htf⟩, ⟨fs, hf, hff⟩, ⟨rs, hr, hrf⟩, g1⟩ := h1
  obtain ⟨r2, ⟨ts', ht', htf'⟩, ⟨fs', hf', hff'⟩, ⟨rs', hr', hrf'⟩, g2⟩ := h2
  cases idSetRep_fun ht ht'
  cases idSetRep_fun hf hf'
  cases idSetRep_fun hr hr'
  have e0 := repRep_fun r1 r2
  have e1 := forall₂_fun thunkRep_fun' htf htf'
  have e2 := forall₂_fun placeAt_fun' hff hff'
  have e3 := forall₂_fun placeAt_fun' hrf hrf'
  cases a; cases b
  simp only at e0 e1 e2 e3 g1 g2
  rw [e0, e1, e2, e3, ← g1, ← g2]

theorem recordRep_prefix {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ps ps' : List Place} (hp : ps <+: ps') {r : eval.query.table.Record} {a : ARec}
    (h : RecordRep nodes heap ps r a) : RecordRep nodes heap ps' r a := by
  obtain ⟨qs, rfl⟩ := hp
  exact recordRep_append h

/-- **A Rust record stands for one Lean record**, also after the heap and the table of places
grow. -/
theorem recordRep_unique {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (he : HeapExtends heap heap') (hp : ps <+: ps')
    {r : eval.query.table.Record} {a a' : ARec} (h : RecordRep nodes heap ps r a)
    (h' : RecordRep nodes heap' ps' r a') : a = a' :=
  recordRep_fun (recordRep_prefix hp (recordRep_mono he h)) h'

/-- So two such Lean records are `Same`. -/
theorem recordRep_same {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (he : HeapExtends heap heap') (hp : ps <+: ps')
    {r : eval.query.table.Record} {a a' : ARec} (h : RecordRep nodes heap ps r a)
    (h' : RecordRep nodes heap' ps' r a') : ARec.Same a a' := by
  rw [recordRep_unique he hp h h']
  exact ⟨ARep.Same.refl _, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

/-! ## The record of a finished place is kept -/

theorem keepsR_grown {W W' : eval.query.world.World} (h : Grown W W') : KeepsR W W' := by
  refine ⟨keepsA_grown h, fun i r _ hr => ?_, ?_⟩
  · obtain ⟨t, c, s, f, wt, a, rn, rfl, -, -, -, -, -, p6, -⟩ := h
    exact getElem?_of_prefix p6 hr
  · obtain ⟨t, c, s, f, wt, a, rn, rfl, -⟩ := h
    exact MemoKeep.refl W

/-- Finishing a place that was not finished, with its record set, keeps the others. -/
theorem keepsR_finish {W : eval.query.world.World} {t : eval.query.table.PlaceTable} {i : Usize}
    {r' : eval.query.table.Record} (hf : W.finished.val[i.val]? = some false)
    (ht : t.records.val = W.table.records.val.set i.val r') :
    KeepsR W { W with table := t, finished := W.finished.set i true } := by
  refine ⟨⟨⟨fun j hj => ?_, fun j c hj => hj, ⟨0, by simp⟩, rfl⟩, askedKeep_same rfl _⟩,
    fun j r hj hr => ?_, MemoKeep.refl W⟩
  · show (alloc.vec.Vec.set W.finished i true).val[j]? = some true
    rw [alloc.vec.Vec.set_val_eq]
    by_cases h : i.val = j
    · subst h
      have : i.val < W.finished.val.length := (List.getElem?_eq_some_iff.mp hj).1
      simp [List.getElem?_set_self this]
    · rw [List.getElem?_set_ne h]
      exact hj
  · have hne : i.val ≠ j := by
      rintro rfl
      rw [hf] at hj
      cases hj
    show t.records.val[j]? = some r
    rw [ht, List.getElem?_set_ne hne]
    exact hr

/-! ## The map of the records of a world -/

/-- The empty record (the value of `recOf` at a place that is not finished). -/
def noRec : ARec := ⟨ARep.empty, [], [], [], false⟩

/-- A finished place `ρ` of the world, at the id `i`, with the Rust record `r` that stands for `a`. -/
def FinRec (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (ρ : Place) (a : ARec) : Prop :=
  ∃ (i : Nat) (r : eval.query.table.Record), ps[i]? = some ρ ∧ W.finished.val[i]? = some true ∧ W.table.records.val[i]? = some r ∧
    RecordRep nodes heap ps r a

/-- **The map of the records of a world**: the Lean record of the Rust record of a finished
place. -/
noncomputable def recOf (nodes : List ir.program.Node) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (ρ : Place) : ARec :=
  if h : ∃ a, FinRec nodes W heap ps ρ a then Classical.choose h else noRec

theorem finRec_fun {nodes : List ir.program.Node} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hnd : ps.Nodup) {ρ : Place} {a b : ARec}
    (ha : FinRec nodes W heap ps ρ a) (hb : FinRec nodes W heap ps ρ b) : a = b := by
  obtain ⟨i, r, hi, -, hr, hra⟩ := ha
  obtain ⟨j, s, hj, -, hs, hsb⟩ := hb
  have hl : i < ps.length := (List.getElem?_eq_some_iff.mp hi).1
  have e : i = j := (List.Nodup.getElem?_inj hl hnd).mp (hi.trans hj.symm)
  subst e
  rw [hr] at hs
  cases hs
  exact recordRep_fun hra hsb

/-- The map is the one record of a finished place. -/
theorem recOf_eq {nodes : List ir.program.Node} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hnd : ps.Nodup) {ρ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps ρ a) : recOf nodes W heap ps ρ = a := by
  have h : ∃ a, FinRec nodes W heap ps ρ a := ⟨a, ha⟩
  unfold recOf
  split
  · exact finRec_fun hnd (Classical.choose_spec ‹_›) ha
  · exact absurd h ‹_›

/-- In a world of the model, a finished place has its record, and it is exact. -/
theorem finRec_of {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {i : Nat} {ρ : Place} (hi : ps[i]? = some ρ)
    (hf : W.finished.val[i]? = some true) :
    FinRec nodes W heap ps ρ (recOf nodes W heap ps ρ) ∧ ARec.Rep w ρ (recOf nodes W heap ps ρ) := by
  have hl : i < W.table.records.val.length := by
    rw [h.table.2.2.1]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨r, hr⟩ : ∃ r, W.table.records.val[i]? = some r := ⟨_, List.getElem?_eq_getElem hl⟩
  obtain ⟨a, hra, har⟩ := h.finished i ρ r hi hf hr
  have hF : FinRec nodes W heap ps ρ a := ⟨i, r, hi, hf, hr, hra⟩
  rw [recOf_eq h.table.2.1 hF]
  exact ⟨hF, har⟩

/-- **The map stays the same for a place finished earlier** while the world, its heap and its
table grow (`KeepsR`). -/
theorem recOf_stable {nodes : List ir.program.Node} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place} (hk : KeepsR W W')
    (he : HeapExtends heap heap') (hp : ps <+: ps') (hnd : ps.Nodup) (hnd' : ps'.Nodup)
    {ρ : Place} {a : ARec} (ha : FinRec nodes W heap ps ρ a) :
    FinRec nodes W' heap' ps' ρ a ∧ recOf nodes W' heap' ps' ρ = recOf nodes W heap ps ρ := by
  obtain ⟨i, r, hi, hf, hr, hra⟩ := ha
  have hF' : FinRec nodes W' heap' ps' ρ a :=
    ⟨i, r, getElem?_of_prefix hp hi, hk.1.1.1 i hf, hk.2.1 i r hf hr,
      recordRep_prefix hp (recordRep_mono he hra)⟩
  exact ⟨hF', (recOf_eq hnd' hF').trans (recOf_eq hnd ⟨i, r, hi, hf, hr, hra⟩).symm⟩

/-- A record that stands for the Rust record of a finished place is the map of the world. -/
theorem recOf_of_record {nodes : List ir.program.Node} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hnd : ps.Nodup) {i : Nat} {ρ : Place}
    {r : eval.query.table.Record} {a : ARec} (hi : ps[i]? = some ρ)
    (hf : W.finished.val[i]? = some true) (hr : W.table.records.val[i]? = some r)
    (hra : RecordRep nodes heap ps r a) : recOf nodes W heap ps ρ = a :=
  recOf_eq hnd ⟨i, r, hi, hf, hr, hra⟩

/-! ## The places finished by `materialize` -/

/-- **A place finished on the way was materialized** (rd-run-16): every place finished in `W'` was
finished in `W` or has a canonical place other than itself in `W'`. In the Rust the flag
`finished` is set by `materialize` (from `recall` and `advance`, at a place whose canonical place
is another place) and by `advance` after `compute`; the walk and `canonicalize` call only the
first. -/
def FinMat (W W' : eval.query.world.World) : Prop :=
  ∀ i : Nat, W'.finished.val[i]? = some true →
    W.finished.val[i]? = some true ∨ ∃ c : Usize, W'.canon.val[i]? = some (some c) ∧ c.val ≠ i

/-- **No place is decided on the way** (rd-run-17): a place with a canonical place in `W'` had it
in `W`. The walk and the turns of `canonicalize` decide no place; only its last turn does. -/
def NoDec (W W' : eval.query.world.World) : Prop :=
  ∀ (i : Nat) (c : Usize), W'.canon.val[i]? = some (some c) → W.canon.val[i]? = some (some c)

/-- `KeepsR`, `FinMat` and `NoDec`. -/
def KeepsF (W W' : eval.query.world.World) : Prop := KeepsR W W' ∧ FinMat W W' ∧ NoDec W W'

theorem keepsF_refl (W : eval.query.world.World) : KeepsF W W :=
  ⟨keepsR_refl W, fun _ h => Or.inl h, fun _ _ h => h⟩

theorem keepsF_trans {W W' W'' : eval.query.world.World} (h : KeepsF W W') (h' : KeepsF W' W'') :
    KeepsF W W'' := by
  refine ⟨keepsR_trans h.1 h'.1, fun i hi => ?_, fun i c hc => h.2.2 i c (h'.2.2 i c hc)⟩
  rcases h'.2.1 i hi with h1 | ⟨c, hc, hne⟩
  · rcases h.2.1 i h1 with h2 | ⟨c, hc, hne⟩
    · exact Or.inl h2
    · exact Or.inr ⟨c, h'.1.1.1.2.1 i c hc, hne⟩
  · exact Or.inr ⟨c, hc, hne⟩

theorem keepsF_same {W W' : eval.query.world.World} (h1 : W'.finished = W.finished)
    (h2 : W'.canon = W.canon) (h3 : W'.waiting = W.waiting) (h4 : W'.wanted = W.wanted)
    (h5 : W'.asked = W.asked) (h6 : W'.table.records = W.table.records)
    (h7 : W'.globals = W.globals) (h8 : W'.global_sets = W.global_sets) : KeepsF W W' :=
  ⟨keepsR_same h1 h2 h3 h4 h5 h6 h7 h8, fun _ h => Or.inl (by rw [← h1]; exact h),
    fun _ _ h => by rw [← h2]; exact h⟩

/-- `FinMat` from `NoDec`: a place finished after a step that decides no place had its canonical
place before, so it had a flag; if the flag was `false`, the step finished it (`hnew`). The same
fact as RW's `finMat_of_dec` (RoomLedgerWalkBase), stated here for the compute chain, which comes
before the walk in the imports. -/
theorem finMat_of_noDec {W W' : eval.query.world.World} (hdec : NoDec W W')
    (hfc : ∀ i : Nat, W'.finished.val[i]? = some true → ∃ j : Usize, W'.canon.val[i]? = some (some j))
    (hlen : W.canon.val.length = W.finished.val.length)
    (hnew : ∀ i : Nat, W.finished.val[i]? = some false → W'.finished.val[i]? = some true →
      ∃ c : Usize, W'.canon.val[i]? = some (some c) ∧ c.val ≠ i) : FinMat W W' := by
  intro i hi
  obtain ⟨j, hj⟩ := hfc i hi
  have hj0 := hdec i j hj
  have hil : i < W.finished.val.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj0).1
  obtain ⟨b, hb⟩ : ∃ b, W.finished.val[i]? = some b := ⟨_, List.getElem?_eq_getElem hil⟩
  cases b
  · exact Or.inr (hnew i hb hi)
  · exact Or.inl hb

theorem keepsF_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) :
    KeepsF W W' := by
  refine ⟨keepsR_padded h, fun i hi => Or.inl ?_, fun i c hi => ?_⟩
  · obtain ⟨t, c, s, f, wt, a, rfl, -, -, hf, -⟩ := h
    change f.val[i]? = some true at hi
    rw [hf] at hi
    by_cases hil : i < W.finished.val.length
    · rwa [List.getElem?_append_left hil] at hi
    · rw [List.getElem?_append_right (by omega)] at hi
      simp [List.getElem?_replicate] at hi
  · obtain ⟨t, c', s, f, wt, a, rfl, hc, -⟩ := h
    change c'.val[i]? = some (some c) at hi
    rw [hc] at hi
    by_cases hil : i < W.canon.val.length
    · rwa [List.getElem?_append_left hil] at hi
    · rw [List.getElem?_append_right (by omega)] at hi
      simp [List.getElem?_replicate] at hi

end Lemma.Link.QueryWorld
