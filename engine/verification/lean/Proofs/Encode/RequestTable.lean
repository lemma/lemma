module
public import Proofs.Encode.Paths

/-! The table of the values of a request: the subvalues of the values of a request, once each, a
value after its parts (sorted by size). A value of the Rust holds the positions of its parts; a
value is represented by its position, and a position by its value (`reqValRep_iff`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## The parts of a request value -/

abbrev rparts : ReqVal → List ReqVal := ReqVal.parts

abbrev RSub (y x : ReqVal) : Prop := ReqVal.Sub y x

theorem sizeOf_lt_of_part {x y : ReqVal} (h : y ∈ rparts x) : sizeOf y < sizeOf x := by
  cases x with
  | range a b =>
    simp only [ReqVal.parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp +arith
  | list items =>
    have := List.sizeOf_lt_of_mem (show y ∈ items from h)
    simp only [ReqVal.list.sizeOf_spec]
    omega
  | _ => simp [ReqVal.parts] at h

theorem named_part {x y : ReqVal} (hx : x.Named) (h : y ∈ rparts x) : y.Named := by
  cases hx with
  | range ha hb =>
    simp only [ReqVal.parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  | list hi => exact hi y h
  | _ => simp [ReqVal.parts] at h

theorem named_sub {x y : ReqVal} (hx : x.Named) (h : RSub y x) : y.Named := by
  unfold RSub at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hab _ ih => exact named_part ih hab

theorem rsub_part {x y z : ReqVal} (h : RSub y x) (hz : z ∈ rparts y) : RSub z x :=
  Relation.ReflTransGen.head (r := fun a b => a ∈ rparts b) hz h

theorem rsub_refl (x : ReqVal) : RSub x x := Relation.ReflTransGen.refl (r := fun a b => a ∈ rparts b)

/-! ## The values and the paths of a request -/

abbrev reqVals (c : Ctx) : Set ReqVal := c.reqVals

abbrev reqPaths (c : Ctx) : Set Key := c.reqPaths

/-- The keys and the values that a request names are fewer than a 64th of the indices, and its
numbers that the Rust holds in an index are indices (from the work of the request,
`requestSized_of`). -/
structure RequestSized (c : Ctx) : Prop where
  paths : ∃ ps : List Key, (∀ k ∈ reqPaths c, k ∈ ps) ∧ ps.length < Usize.max
  vals : ∃ vs : List ReqVal, (∀ y ∈ reqVals c, y ∈ vs) ∧ vs.length ≤ Usize.max
  positions : ∀ k ∈ reqPaths c, ∀ j, Segment.position j ∈ k → j ≤ Usize.max
  index : ∀ y ∈ reqVals c, y.index ≤ Usize.max

/-! ## The Rust values -/

/-- A `Vec` of a list, when the list is short enough. -/
noncomputable def reqVecOf {α : Type} (l : List α) : alloc.vec.Vec α :=
  if h : l.length ≤ Usize.max then mkVec l h else mkVec [] (by simp)

theorem reqVecOf_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (reqVecOf l).val = l := by
  unfold reqVecOf
  rw [dite_eq_left h]
  simp

noncomputable def u32of (n : Nat) : U32 :=
  if h : n < 2 ^ 32 then UScalar.ofNatCore n (by scalar_tac) else 0#u32

theorem u32of_val {n : Nat} (h : n < nameLimit) : (u32of n).val = n := by
  have h' : n < 2 ^ 32 := by simpa [nameLimit] using h
  unfold u32of
  rw [dite_eq_left h']
  simp

noncomputable def i64of (z : Int) : I64 :=
  if h : -2 ^ 63 ≤ z ∧ z < 2 ^ 63 then IScalar.ofInt z (by scalar_tac) else 0#i64

theorem i64of_val {z : Int} (h : Exponent z) : (i64of z).val = z := by
  have h1 : -2147483648 < z := by simpa [Exponent, exponentLimit] using h.1
  have h2 : z < 2147483648 := by simpa [Exponent, exponentLimit] using h.2
  have h' : -2 ^ 63 ≤ z ∧ z < 2 ^ 63 := by constructor <;> omega
  unfold i64of
  rw [dite_eq_left h']
  simp

def unitOf : RatioUnit → eval.request.RatioUnit
  | .percent => .Percent
  | .permille => .Permille

theorem ratioUnitIr_unitOf (u : RatioUnit) : ratioUnitIr (unitOf u) = u := by cases u <;> rfl

theorem unitOf_ratioUnitIr (u : eval.request.RatioUnit) : unitOf (ratioUnitIr u) = u := by
  cases u <;> rfl

/-- The factor of an amount. -/
noncomputable def factorOf (T : List Key) (f : Key × Nat × Nat × Int) : eval.request.ReqFactor :=
  ⟨usz (posOf T f.1), usz f.2.1, usz f.2.2.1, i64of f.2.2.2⟩

/-- The value of the Rust that stands for a request value, by the position of its parts. -/
noncomputable def valOf (T : List Key) (V : List ReqVal) : ReqVal → eval.request.ReqVal
  | .bool b => .Bool b
  | .num q => .Num (ratOf q)
  | .text ps => .Text (reqVecOf (ps.map u32of))
  | .amount n fs => .Amount (ratOf n) (reqVecOf (fs.map (factorOf T)))
  | .ratio n u => .Ratio (ratOf n) (unitOf u)
  | .range a b => .Range (usz (posOf V a)) (usz (posOf V b))
  | .list items => .List (reqVecOf (items.map fun y => usz (posOf V y)))
  | .rows n => .Rows (usz n)

/-- The table of values is good: the values once each, named, of numbers that a `usize` holds, after
their parts, with the keys of their amounts in the heap, and few enough. -/
structure GoodVals (T : List Key) (V : List ReqVal) : Prop where
  nodup : V.Nodup
  named : ∀ x ∈ V, x.Named
  index : ∀ x ∈ V, x.index ≤ Usize.max
  parts : ∀ x ∈ V, ∀ y ∈ rparts x, y ∈ V ∧ posOf V y < posOf V x
  paths : ∀ x ∈ V, ∀ n fs, x = .amount n fs → ∀ f ∈ fs, f.1 ∈ T
  small : V.length ≤ Usize.max

/-- The table of the Rust values. -/
noncomputable def valTable (T : List Key) (V : List ReqVal) : List eval.request.ReqVal :=
  V.map (valOf T V)

theorem valTable_getElem? (T : List Key) (V : List ReqVal) (i : Nat) :
    (valTable T V)[i]? = (V[i]?).map (valOf T V) := by
  simp [valTable, List.getElem?_map]

theorem GoodVals.pos_le {T : List Key} {V : List ReqVal} (hg : GoodVals T V) {y : ReqVal}
    (h : y ∈ V) : posOf V y ≤ Usize.max := by
  have := posOf_lt h
  have := hg.small
  omega

theorem GoodVals.usz_pos {T : List Key} {V : List ReqVal} (hg : GoodVals T V) {y : ReqVal}
    (h : y ∈ V) : (usz (posOf V y)).val = posOf V y := usz_val (hg.pos_le h)

/-- The ids of a list of positions. -/
theorem ids_vecOf_pos {T : List Key} {V : List ReqVal} (hg : GoodVals T V) {items : List ReqVal}
    (hm : ∀ y ∈ items, y ∈ V) (hc : items.length ≤ Usize.max) :
    ids (reqVecOf (items.map fun y => usz (posOf V y))) = items.map (posOf V) := by
  unfold ids
  rw [reqVecOf_val (by simpa using hc), List.map_map]
  exact List.map_congr_left fun y hy => hg.usz_pos (hm y hy)

theorem forall₂_eq {α : Type} {R : α → α → Prop} {a b : List α} (h : List.Forall₂ R a b)
    (hh : ∀ y ∈ a, ∀ x ∈ b, R y x → x = y) : a = b := by
  induction h with
  | nil => rfl
  | cons h1 h2 ih =>
    rw [(hh _ List.mem_cons_self _ List.mem_cons_self h1).symm,
      ih fun y hy x hx hr => hh y (List.mem_cons_of_mem _ hy) x (List.mem_cons_of_mem _ hx) hr]

theorem map_u32of_val {ps : List Nat} (h : ∀ p ∈ ps, p < nameLimit) :
    (ps.map u32of).map (fun x => x.val) = ps := by
  rw [List.map_map]
  exact (List.map_congr_left fun p hp => u32of_val (h p hp)).trans (List.map_id ps)

/-! ## A value and its position -/

theorem factorRep {T : List Key} (hT : GoodPaths T) {heap : eval.heap.Heap} (hcells : heap.cells.val = pathCells T)
    {f : Key × Nat × Nat × Int} (hf : f.1 ∈ T)
    (h : f.2.1 < nameLimit ∧ f.2.2.1 < nameLimit ∧ Exponent f.2.2.2) :
    ReqFactorRep heap (factorOf T f) f := by
  refine ⟨?_, (natRep_usz h.1), (natRep_usz h.2.1), ⟨i64of_val h.2.2, h.2.2⟩⟩
  show PathRep heap (usz (posOf T f.1)).val f.1
  rw [usz_val (by have := posOf_lt hf; have := hT.small; omega)]
  exact pathRep_of_mem hT hcells hf

theorem factorEq {T : List Key} (hT : GoodPaths T) {heap : eval.heap.Heap} (hcells : heap.cells.val = pathCells T)
    {f p : Key × Nat × Nat × Int} (hf : f.1 ∈ T)
    (h : f.2.1 < nameLimit ∧ f.2.2.1 < nameLimit ∧ Exponent f.2.2.2)
    (hr : ReqFactorRep heap (factorOf T f) p) : p = f := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hp := (pathRep_iff hT hcells).mp h1
  have hl := posOf_lt hf
  have hs := hT.small
  have : (factorOf T f).path.val = posOf T f.1 := usz_val (by omega)
  rw [this, posOf_spec hf] at hp
  have hpk : p.1 = f.1 := (Option.some.inj hp).symm
  have hm : p.2.1 = f.2.1 := by
    have := h2.1
    simp only [factorOf] at this
    rw [usz_val (name_le_max h.1)] at this
    exact this.symm
  have hu : p.2.2.1 = f.2.2.1 := by
    have := h3.1
    simp only [factorOf] at this
    rw [usz_val (name_le_max h.2.1)] at this
    exact this.symm
  have he : p.2.2.2 = f.2.2.2 := by
    have := h4.1
    simp only [factorOf] at this
    rw [i64of_val h.2.2] at this
    exact this.symm
  exact Prod.ext hpk (Prod.ext hm (Prod.ext hu he))

theorem factors_unique {T : List Key} (hT : GoodPaths T) {heap : eval.heap.Heap} (hcells : heap.cells.val = pathCells T)
    {fs : List (Key × Nat × Nat × Int)}
    {ps : List (Key × Nat × Nat × Int)}
    (hn : ∀ f ∈ fs, f.1 ∈ T ∧ (f.2.1 < nameLimit ∧ f.2.2.1 < nameLimit ∧ Exponent f.2.2.2))
    (h : List.Forall₂ (ReqFactorRep heap) (fs.map (factorOf T)) ps) : fs = ps := by
  induction fs generalizing ps with
  | nil =>
    cases h
    rfl
  | cons f fs ih =>
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rename_i p ps'
      have := factorEq hT hcells (hn f List.mem_cons_self).1 (hn f List.mem_cons_self).2 h1
      rw [← this, ih (fun g hg => hn g (List.mem_cons_of_mem _ hg)) h2]

/-- A value of the table is represented by its position. -/
theorem reqValRep_of_mem {T : List Key} {V : List ReqVal} (hT : GoodPaths T) (hV : GoodVals T V)
    {heap : eval.heap.Heap} (hcells : heap.cells.val = pathCells T) :
    ∀ (m : Nat) (x : ReqVal), sizeOf x = m → x ∈ V →
      ReqValRep (valTable T V) heap (posOf V x) x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hn hx
  have hnamed := hV.named x hx
  have hindex := hV.index x hx
  have hget : (valTable T V)[posOf V x]? = some (valOf T V x) := by
    rw [valTable_getElem?, posOf_spec hx]; rfl
  have hih : ∀ y ∈ rparts x, ReqValRep (valTable T V) heap (posOf V y) y := by
    intro y hy
    exact ih (sizeOf y) (hn ▸ sizeOf_lt_of_part hy) y rfl (hV.parts x hx y hy).1
  cases x with
  | bool b => exact .bool (by simpa [valOf] using hget)
  | num q =>
    cases hnamed with
    | num hf => exact .num (by simpa [valOf] using hget) (ratOf_spec hf).1 (ratOf_spec hf).2
  | text ps =>
    cases hnamed with
    | text h =>
      have hl : (ps.map u32of).length ≤ Usize.max := by simpa [ReqVal.index] using hindex
      refine .text (v := reqVecOf (ps.map u32of)) (by simpa [valOf] using hget) ?_
      rw [reqVecOf_val hl]
      exact map_u32of_val h
  | amount q fs =>
    cases hnamed with
    | amount hn hfs =>
      have hl : (fs.map (factorOf T)).length ≤ Usize.max := by simpa [ReqVal.index] using hindex
      refine .amount (v := reqVecOf (fs.map (factorOf T))) (by simpa [valOf] using hget)
        (ratOf_spec hn).1 (ratOf_spec hn).2 ?_
      rw [reqVecOf_val hl, List.forall₂_map_left_iff]
      exact List.forall₂_same.mpr fun f hf' =>
        factorRep hT hcells (hV.paths _ hx q fs rfl f hf') (hfs f hf').2
  | ratio q u =>
    cases hnamed with
    | ratio hf =>
      have := ReqValRep.ratio (vals := valTable T V) (heap := heap) (u := unitOf u)
        (i := posOf V (.ratio q u)) (r := ratOf q) (n := q) (by simpa [valOf] using hget)
        (ratOf_spec hf).1 (ratOf_spec hf).2
      rwa [ratioUnitIr_unitOf] at this
  | range a b =>
    have ha' : a ∈ rparts (.range a b) := by simp [ReqVal.parts]
    have hb' : b ∈ rparts (.range a b) := by simp [ReqVal.parts]
    refine .range (a := usz (posOf V a)) (b := usz (posOf V b)) (by simpa [valOf] using hget) ?_ ?_
    · rw [hV.usz_pos (hV.parts _ hx a ha').1]
      exact hih a ha'
    · rw [hV.usz_pos (hV.parts _ hx b hb').1]
      exact hih b hb'
  | list items =>
    cases hnamed with
    | list hi =>
      have hm : ∀ y ∈ items, y ∈ V := fun y hy => (hV.parts _ hx y (by simpa [ReqVal.parts] using hy)).1
      refine .list (v := reqVecOf (items.map fun y => usz (posOf V y)))
        (by simpa [valOf] using hget) ?_
      rw [ids_vecOf_pos hV hm hindex, List.forall₂_map_left_iff]
      exact List.forall₂_same.mpr fun y hy => hih y (by simpa [ReqVal.parts] using hy)
  | rows k =>
    exact .rows (by simpa [valOf] using hget) (by
      have h := WordRep.of_val (usz k)
      rwa [usz_val (n := k) hindex] at h)

/-- A position that represents a value is the position of the value. -/
theorem reqVal_of_rep {T : List Key} {V : List ReqVal} (hT : GoodPaths T) (hV : GoodVals T V)
    {heap : eval.heap.Heap} (hcells : heap.cells.val = pathCells T) :
    ∀ (m : Nat) (x : ReqVal) (i : Nat), sizeOf x = m →
      ReqValRep (valTable T V) heap i x → V[i]? = some x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x i hn h
  have hlookup : ∀ {c : eval.request.ReqVal}, (valTable T V)[i]? = some c →
      ∃ y, V[i]? = some y ∧ valOf T V y = c := by
    intro c hc
    rw [valTable_getElem?] at hc
    obtain ⟨y, hy, hyc⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨y, hy, hyc⟩
  cases h with
  | bool h0 =>
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    subst hc
    exact hy
  | num h0 hv hq =>
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i q'
    have hnm := hV.named _ (List.mem_iff_getElem?.mpr ⟨i, hy⟩)
    cases hnm with
    | num hf =>
      have h1 := (ratOf_spec hf).2
      rw [hc] at h1
      have h2 : q' = _ := h1.symm.trans hq
      rw [← h2]
      exact hy
  | text h0 hp =>
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i ps'
    have hnm := hV.named _ (List.mem_iff_getElem?.mpr ⟨i, hy⟩)
    have hc' := hV.index _ (List.mem_iff_getElem?.mpr ⟨i, hy⟩)
    cases hnm with
    | text hp' =>
      subst hc
      rw [reqVecOf_val (by simpa [ReqVal.index] using hc'), map_u32of_val hp'] at hp
      rw [← hp]
      exact hy
  | amount h0 hv hq hf =>
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i n' fs'
    have hmem : ReqVal.amount n' fs' ∈ V := List.mem_iff_getElem?.mpr ⟨i, hy⟩
    have hnm := hV.named _ hmem
    have hc' := hV.index _ hmem
    cases hnm with
    | amount hf' hfs =>
      obtain ⟨hr, hvv⟩ := hc
      subst hvv
      rw [reqVecOf_val (by simpa [ReqVal.index] using hc')] at hf
      have hfe := factors_unique hT hcells
        (fun f hf'' => ⟨hV.paths _ hmem n' fs' rfl f hf'', (hfs f hf'').2⟩) hf
      have h1 := (ratOf_spec hf').2
      rw [hr] at h1
      have h2 : n' = _ := h1.symm.trans hq
      rw [← hfe, ← h2]
      exact hy
  | ratio h0 hv hq =>
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i n' u'
    have hmem : ReqVal.ratio n' u' ∈ V := List.mem_iff_getElem?.mpr ⟨i, hy⟩
    have hnm := hV.named _ hmem
    cases hnm with
    | ratio hf' =>
      obtain ⟨hr, hu⟩ := hc
      subst hu
      have h1 := (ratOf_spec hf').2
      rw [hr] at h1
      have h2 : n' = _ := h1.symm.trans hq
      rw [ratioUnitIr_unitOf, ← h2]
      exact hy
  | range h0 hx hy' =>
    rename_i a b x1 x2
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i y1 y2
    have hmem : ReqVal.range y1 y2 ∈ V := List.mem_iff_getElem?.mpr ⟨i, hy⟩
    have h1m : y1 ∈ V := (hV.parts _ hmem y1 (by simp [ReqVal.parts])).1
    have h2m : y2 ∈ V := (hV.parts _ hmem y2 (by simp [ReqVal.parts])).1
    have ha : a.val = posOf V y1 := by rw [← hc.1]; exact hV.usz_pos h1m
    have hb : b.val = posOf V y2 := by rw [← hc.2]; exact hV.usz_pos h2m
    have e1 := ih (sizeOf x1) (hn ▸ by simp +arith) x1 a.val rfl hx
    have e2 := ih (sizeOf x2) (hn ▸ by simp +arith) x2 b.val rfl hy'
    rw [ha, posOf_spec h1m] at e1
    rw [hb, posOf_spec h2m] at e2
    rw [← Option.some.inj e1, ← Option.some.inj e2]
    exact hy
  | list h0 hi =>
    rename_i v items
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i items'
    have hmem : ReqVal.list items' ∈ V := List.mem_iff_getElem?.mpr ⟨i, hy⟩
    have hnm := hV.named _ hmem
    have hc' := hV.index _ hmem
    cases hnm with
    | list hn' =>
      subst hc
      have hm : ∀ z ∈ items', z ∈ V := fun z hz => (hV.parts _ hmem z (by simpa [ReqVal.parts] using hz)).1
      rw [ids_vecOf_pos hV hm hc', List.forall₂_map_left_iff] at hi
      have : items' = items := by
        refine forall₂_eq hi fun z hz x hx hr => ?_
        have hs : sizeOf x < sizeOf (ReqVal.list items) := by
          simpa [ReqVal.parts] using sizeOf_lt_of_part (x := .list items) (y := x) (by simpa [ReqVal.parts] using hx)
        have e := ih (sizeOf x) (hn ▸ hs) x (posOf V z) rfl hr
        rw [posOf_spec (hm z hz)] at e
        exact (Option.some.inj e).symm
      rw [← this]
      exact hy
  | rows h0 hn' =>
    obtain ⟨y, hy, hc⟩ := hlookup h0
    cases y <;> simp [valOf] at hc
    rename_i k
    have hmem : ReqVal.rows k ∈ V := List.mem_iff_getElem?.mpr ⟨i, hy⟩
    have h1 := hn'.1
    rw [← hc, usz_val (n := k) (hV.index _ hmem)] at h1
    rw [← show k = _ from h1]
    exact hy

/-- The values of the Rust hold ids of earlier values. -/
theorem valTable_wf {T : List Key} {V : List ReqVal} (hV : GoodVals T V) :
    ∀ i v, (valTable T V)[i]? = some v → ∀ j ∈ reqValParts v, j < i := by
  intro i v h j hj
  rw [valTable_getElem?] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem : y ∈ V := List.mem_iff_getElem?.mpr ⟨i, hy⟩
  have hi := posOf_eq hV.nodup hy
  cases y with
  | range a b =>
    have ha := hV.parts _ hmem a (by simp [ReqVal.parts])
    have hb := hV.parts _ hmem b (by simp [ReqVal.parts])
    simp only [valOf, reqValParts, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · rw [hV.usz_pos ha.1]; omega
    · rw [hV.usz_pos hb.1]; omega
  | list items =>
    have hm : ∀ z ∈ items, z ∈ V := fun z hz => (hV.parts _ hmem z (by simpa [ReqVal.parts] using hz)).1
    simp only [valOf, reqValParts] at hj
    rw [ids_vecOf_pos hV hm (hV.index _ hmem)] at hj
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hj
    have := (hV.parts _ hmem z (by simpa [ReqVal.parts] using hz)).2
    omega
  | _ => simp [valOf, reqValParts] at hj

end Lemma.Link.Encode
