module
public import Proofs.Encode.IntakePaths2
public import Proofs.QueryDemandDefs

/-! Part C4 of goal 5, the keys of `engine/src/core/eval/query/canon.rs`: `same_seg`, `starts_with`,
`path_of`, `first_root`, `innermost_root`, `has_zero`, `zero_to_one` and `swap_path` return `ok`
and refine the Lean of the keys (proof plan 2.4): equality of parts, `<+:`, the cell of a key
(`PathRep`), the first root longer than a length (`Demand.FirstRoot`), the innermost root
(`Demand.RootAt`), the position `0`, the key with every position `0` made `1`, and the swap of two
roots (`Ren.swapK`). The room is a bound on the number of cells (`Usize.max`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.Encode Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand

/-! ## Parts of keys -/

/-- Two Rust parts that stand for parts of the Lean are equal exactly when those are. -/
theorem segRep_eq_iff {x y : eval.heap.Seg} {g g' : Segment} (hx : SegRep x g)
    (hy : SegRep y g') : x = y ↔ g = g' := by
  have key : ∀ (u u' : Usize) (l l' : Nat), u.val = l → u'.val = l' → (u = u' ↔ l = l') := by
    intro u u' l l' h h'
    subst h h'
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  cases x <;> cases g <;> cases y <;> cases g' <;> simp only [SegRep, NatRep] at hx hy <;>
    simp <;> exact key _ _ _ _ hx.1 hy.1

/-- `same_seg`: whether two parts are equal. -/
theorem same_seg_spec {x y : eval.heap.Seg} {g g' : Segment} (hx : SegRep x g)
    (hy : SegRep y g') : eval.query.canon.same_seg x y ⦃ b => b = decide (g = g') ⦄ := by
  have e := segRep_eq_iff hx hy
  unfold eval.query.canon.same_seg
  cases x <;> cases y <;> simp only [spec_ok] <;>
    first
      | (simp only [eval.heap.Seg.Label.injEq, eval.heap.Seg.Application.injEq,
          eval.heap.Seg.Position.injEq] at e; simp [e])
      | (simp only [reduceCtorEq, false_iff] at e; simp [e])

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (hi : i < l.length) :
    R (l[i]'hi) (m[i]'(h.length_eq ▸ hi)) :=
  (List.forall₂_iff_get.mp h).2 i hi (h.length_eq ▸ hi)

/-- A prefix by its first parts. -/
theorem prefix_iff_take {p k : Key} :
    p <+: k ↔ p.length ≤ k.length ∧ p.take p.length = k.take p.length := by
  rw [List.take_length]
  constructor
  · intro h
    exact ⟨h.length_le, (List.prefix_iff_eq_take.mp h)⟩
  · rintro ⟨-, h⟩
    rw [h]; exact List.take_prefix _ _

theorem take_succ_eq {p k : Key} {i : Nat} (hp : i < p.length) (hk : i < k.length) :
    p.take (i + 1) = k.take (i + 1) ↔ p.take i = k.take i ∧ p[i] = k[i] := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some]
  constructor
  · intro h
    have hl : (p.take i).length = (k.take i).length := by simp; omega
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- `starts_with`: whether the parts `pre` begin the parts `segs`. -/
theorem starts_with_spec {pre segs : Slice eval.heap.Seg} {p k : Key}
    (hp : List.Forall₂ SegRep pre.val p) (hk : List.Forall₂ SegRep segs.val k) :
    eval.query.canon.starts_with pre segs ⦃ b => b = decide (p <+: k) ⦄ := by
  unfold eval.query.canon.starts_with eval.query.canon.starts_with_loop
  have hpl := hp.length_eq
  have hkl := hk.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => p.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.length ∧
      (q.1 = true ↔ p.length ≤ k.length ∧ p.take q.2.val = k.take q.2.val))
  · rintro ⟨ok1, i⟩ ⟨hi, hok⟩
    simp only at hi hok ⊢
    unfold eval.query.canon.starts_with_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [Bool.false_eq_true, false_iff, not_and] at hok
      rw [eq_comm, decide_eq_false_iff_not]
      intro h
      have := prefix_iff_take.mp h
      exact hok this.1 (by
        have e := congrArg (List.take i) this.2
        rwa [List.take_take, List.take_take, Nat.min_eq_left hi] at e)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hle, htk⟩ := hok.mp rfl
      by_cases hlt : i < Slice.len pre
      · have hlt' : i.val < p.length := by rw [← hpl]; simpa using hlt
        simp only [hlt, ↓reduceIte]
        step as ⟨s, hs⟩
        step as ⟨s1, hs1⟩
        have hik : i.val < k.length := by omega
        have r1 := forall₂_get hp i.val (by omega)
        have r2 := forall₂_get hk i.val (by omega)
        rw [← hs] at r1
        rw [← hs1] at r2
        step with same_seg_spec r1 r2 as ⟨ok2, hok2⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi2, hok2, decide_eq_true_iff, take_succ_eq hlt' hik]
        exact ⟨fun h => ⟨hle, htk, h⟩, fun h => h.2.2⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hi' : i.val = p.length := by
          have : ¬ i.val < pre.val.length := by simpa using hlt
          omega
        rw [hi'] at htk
        exact (decide_eq_true (prefix_iff_take.mpr ⟨hle, htk⟩)).symm
  · refine ⟨by simp, ?_⟩
    simp [hpl, hkl]

/-! ## The cell of a key -/

/-- The cells that `h'` has and `h` has not are cells of keys, each a part after a key: what
`path_of`, `zero_to_one` and `swap_path` add. -/
def NewPaths (h h' : eval.heap.Heap) : Prop :=
  ∀ (q : Nat) (c : eval.heap.Cell), h.cells.val.length ≤ q → h'.cells.val[q]? = some c →
    ∃ (p : Usize) (sg : eval.heap.Seg), c = .PathPush p sg

theorem newPaths_refl (h : eval.heap.Heap) : NewPaths h h := by
  intro q c hq hc
  have := (List.getElem?_eq_some_iff.mp hc).1
  omega

theorem newPaths_trans {h h1 h2 : eval.heap.Heap} (he : h1.cells.val <+: h2.cells.val)
    (a : NewPaths h h1) (b : NewPaths h1 h2) : NewPaths h h2 := by
  intro q c hq hc
  by_cases hl : q < h1.cells.val.length
  · obtain ⟨t, ht⟩ := he
    rw [← ht, List.getElem?_append_left hl] at hc
    exact a q c hq hc
  · exact b q c (by omega) hc

/-- `Heap::intern` of a part after a key adds at most that cell. -/
theorem newPaths_intern {heap heap' : eval.heap.Heap} {id p : Usize} {sg : eval.heap.Seg}
    {c : eval.heap.Cell} (hc : heap'.cells.val[id.val]? = some c)
    (hv : eval.heap.view heap' c = ok (.PathPush p sg))
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) :
    NewPaths heap heap' := by
  intro q c' hq hc'
  rcases hcase with rfl | ⟨c0, hcells, hid⟩
  · have := (List.getElem?_eq_some_iff.mp hc').1
    omega
  · have hq' : q = heap.cells.val.length := by
      have := (List.getElem?_eq_some_iff.mp hc').1
      rw [hcells] at this
      simp at this
      omega
    subst hq'
    rw [← hid, hc, Option.some.injEq] at hc'
    subst hc'
    have hd := (view_eq_ok_iff _ _ _).mp hv
    cases c <;> simp only [CellDraft] at hd
    exact ⟨_, _, rfl⟩

/-- The cells that `h'` has and `h` has not are cells of prefixes of the key `k`: what `path_of`,
`zero_to_one` and `swap_path` add (the cells of a key are hash-consed, so a key made twice adds its
cells once). -/
def NewPrefixes (h h' : eval.heap.Heap) (k : Key) : Prop :=
  ∀ (q : Nat) (c : eval.heap.Cell), h.cells.val.length ≤ q → h'.cells.val[q]? = some c →
    ∃ k', k' <+: k ∧ PathRep h' q k'

theorem newPrefixes_refl (h : eval.heap.Heap) (k : Key) : NewPrefixes h h k := by
  intro q c hq hc
  have := (List.getElem?_eq_some_iff.mp hc).1
  omega

theorem newPrefixes_mono {h h' : eval.heap.Heap} {k k2 : Key} (a : NewPrefixes h h' k)
    (hk : k <+: k2) : NewPrefixes h h' k2 := by
  intro q c hq hc
  obtain ⟨k', hk', hp⟩ := a q c hq hc
  exact ⟨k', hk'.trans hk, hp⟩

/-- `Heap::intern` of a part after a key adds at most the cell of that key, a prefix of `k`. -/
theorem newPrefixes_intern {h h1 h2 : eval.heap.Heap} {k k' : Key} {id : Nat}
    (he : HeapExtends h1 h2) (hl : h.cells.val.length ≤ h1.cells.val.length)
    (a : NewPrefixes h h1 k)
    (hcase : h2 = h1 ∨ ∃ c, h2.cells.val = h1.cells.val ++ [c] ∧ id = h1.cells.val.length)
    (hid : PathRep h2 id k') (hk : k' <+: k) : NewPrefixes h h2 k := by
  intro q c hq hc
  by_cases hq1 : q < h1.cells.val.length
  · obtain ⟨t, ht⟩ := he.1
    rw [← ht, List.getElem?_append_left hq1] at hc
    obtain ⟨k'', hk'', hp⟩ := a q c hq hc
    exact ⟨k'', hk'', heapExtends_path he hp⟩
  · rcases hcase with rfl | ⟨c0, hcells, hid'⟩
    · exact absurd (List.getElem?_eq_some_iff.mp hc).1 hq1
    · have hq' : q = id := by
        have := (List.getElem?_eq_some_iff.mp hc).1
        rw [hcells] at this
        simp at this
        omega
      subst hq'
      exact ⟨k', hk, hid⟩

/-- `path_of`: the cell of the key of some parts, interned part by part; the cells it adds are
cells of keys, each a prefix of the key (`NewPrefixes`). -/
theorem path_of_new_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) :
    eval.query.canon.path_of heap segs ⦃ r => HeapExtends heap r.2 ∧
      WfHeap nodes r.2 ∧ PathRep r.2 r.1.val k ∧
      r.2.cells.val.length ≤ heap.cells.val.length + segs.val.length ∧ NewPaths heap r.2 ∧
      NewPrefixes heap r.2 k ⦄ := by
  unfold eval.query.canon.path_of eval.query.canon.path_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => segs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ segs.val.length ∧ HeapExtends heap q.1 ∧ WfHeap nodes q.1 ∧
      PathRep q.1 q.2.1.val (k.take q.2.2.val) ∧
      q.1.cells.val.length ≤ heap.cells.val.length + q.2.2.val ∧ NewPaths heap q.1 ∧
      NewPrefixes heap q.1 k)
  · rintro ⟨h1, p1, i⟩ ⟨hi, hext, hw1, hp1, hl1, hn1, hq1⟩
    simp only at hi hext hw1 hp1 hl1 hn1 hq1 ⊢
    unfold eval.query.canon.path_of_loop.body
    by_cases hlt : i < Slice.len segs
    · have hlt' : i.val < segs.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨sg, hsg⟩
      have hik : i.val < k.length := by have := hs.length_eq; omega
      have hseg := forall₂_get hs i.val hlt'
      rw [← hsg] at hseg
      have hplt := hp1.lt
      obtain ⟨id, heap', hint, hext', hwf', hlen, ⟨c, hc, hv⟩, -, hcase⟩ := heap_intern_spec h1
        (eval.heap.Draft.PathPush p1 sg) hw1 (fun h => nomatch h) (by omega) trivial
        (by simpa [draftParts] using hplt) trivial trivial
      rw [hint, bind_ok]
      step as ⟨i1, hi1⟩
      have hnew : PathRep heap' id.val (k.take (i.val + 1)) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hik]
        exact (pathRep_iff_view hc hv).mpr ⟨_, _, rfl, heapExtends_path hext' hp1, hseg⟩
      refine ⟨by omega, heapExtends_trans hext hext', hwf', ?_, by omega,
        newPaths_trans hext'.1 hn1 (newPaths_intern hc hv hcase),
        newPrefixes_intern hext' hext.1.length_le hq1 hcase hnew (List.take_prefix _ _), by omega⟩
      rw [hi1]
      exact hnew
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = segs.val.length := by
        have : ¬ i.val < segs.val.length := by simpa using hlt
        omega
      rw [this] at hp1 hl1
      rw [hs.length_eq, List.take_length] at hp1
      exact ⟨hext, hw1, hp1, hl1, hn1, hq1⟩
  · exact ⟨by simp, heapExtends_refl heap, hw, by simpa using PathRep.nil hw.1, by simp,
      newPaths_refl heap, newPrefixes_refl heap k⟩

/-- `path_of`: the cell of the key of some parts, interned part by part; the cells it adds are
cells of keys. -/
theorem path_of_kids_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) :
    eval.query.canon.path_of heap segs ⦃ r => HeapExtends heap r.2 ∧
      WfHeap nodes r.2 ∧ PathRep r.2 r.1.val k ∧
      r.2.cells.val.length ≤ heap.cells.val.length + segs.val.length ∧ NewPaths heap r.2 ⦄ :=
  spec_mono (path_of_new_spec heap hw segs k hs hroom) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- `path_of`: the cell of the key of some parts, interned part by part. -/
theorem path_of_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) :
    eval.query.canon.path_of heap segs ⦃ r => HeapExtends heap r.2 ∧
      WfHeap nodes r.2 ∧ PathRep r.2 r.1.val k ∧
      r.2.cells.val.length ≤ heap.cells.val.length + segs.val.length ⦄ :=
  spec_mono (path_of_kids_spec heap hw segs k hs hroom) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- A key is no longer than the id of its cell in a well formed heap. -/
theorem pathRep_length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {k : Key} (h : PathRep heap i k) : k.length ≤ i := by
  induction h with
  | nil => simp
  | @push i p s k g hc hp hs ih =>
    have := hw.2.1 _ _ hc p.val (by simp [cellParts])
    simp only [List.length_append, List.length_singleton]
    omega

/-! ## Roots on the parts of a key -/

theorem is_label_spec {s : eval.heap.Seg} {g : Segment} (hs : SegRep s g) :
    eval.query.canon.is_label s ⦃ b => (b = true ↔ ∃ l, g = .label l) ⦄ := by
  unfold eval.query.canon.is_label
  cases s <;> cases g <;> simp_all [SegRep]

theorem is_position_zero_spec {s : eval.heap.Seg} {g : Segment} (hs : SegRep s g) :
    eval.query.canon.is_position_zero s ⦃ b => (b = true ↔ g = .position 0) ⦄ := by
  unfold eval.query.canon.is_position_zero
  cases s <;> cases g <;> simp_all [SegRep, NatRep]
  rename_i u j
  exact ⟨fun h => by rw [← hs.1, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hs.1, h]; rfl)⟩

theorem rootAt_iff {k : Key} {j : Nat} :
    RootAt k (j + 2) ↔ (∃ l, k[j]? = some (.label l)) ∧ k[j + 1]? = some (.position 0) := by
  simp [RootAt]

/-- `first_root`: the length of the first root of the key at least `start` long, if there is one
(`first_root(segs, s + 1)` is `Demand.FirstRoot k s`). -/
theorem first_root_spec {segs : Slice eval.heap.Seg} {k : Key}
    (hs : List.Forall₂ SegRep segs.val k) (start : Usize) :
    eval.query.canon.first_root segs start ⦃ r =>
      (∀ n : Usize, r = some n → RootAt k n.val ∧ start.val ≤ n.val ∧
        ∀ n', RootAt k n' → start.val ≤ n' → n.val ≤ n') ∧
      (r = none → ∀ n', RootAt k n' → n' < start.val) ⦄ := by
  unfold eval.query.canon.first_root eval.query.canon.first_root_loop
  have hkl := hs.length_eq
  have hmax : segs.val.length ≤ Usize.max := segs.property
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Option Usize) =>
      if q.2 = none then segs.val.length + 1 - q.1.val else 0)
    (inv := fun q => (q.1.val = 0 ∨ q.1.val < segs.val.length) ∧
      (q.2 = none → ∀ n, RootAt k n → start.val ≤ n → q.1.val + 2 ≤ n) ∧
      (∀ n : Usize, q.2 = some n → RootAt k n.val ∧ start.val ≤ n.val ∧
        ∀ n', RootAt k n' → start.val ≤ n' → n.val ≤ n'))
  · rintro ⟨i, found⟩ ⟨hi, hnone, hsome⟩
    simp only at hi hnone hsome ⊢
    unfold eval.query.canon.first_root_loop.body
    cases found with
    | some n =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨fun m hm => ?_, fun h => by cases h⟩
      cases hm
      exact hsome n rfl
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      step as ⟨i1, hi1⟩
      by_cases hlt : i1 < Slice.len segs
      · have hlt' : i1.val < segs.val.length := by simpa using hlt
        simp only [hlt, ↓reduceIte]
        step as ⟨i3, hi3⟩
        -- the root that ends at `i + 2`, if any
        have hjk : i.val + 1 < k.length := by omega
        have r0 := forall₂_get hs i.val (by omega)
        have hk0 : k[i.val]? = some (k[i.val]'(by omega)) := List.getElem?_eq_getElem _
        have hk1 : k[i.val + 1]? = some (k[i.val + 1]'hjk) := List.getElem?_eq_getElem _
        have key : ∀ found1 : Option Usize,
            (found1 = some i3 ↔ i3.val ≥ start.val ∧ RootAt k (i.val + 2)) →
            (found1 = none ∨ found1 = some i3) →
            (i1.val = 0 ∨ i1.val < segs.val.length) ∧
              (found1 = none → ∀ n, RootAt k n → start.val ≤ n → i1.val + 2 ≤ n) ∧
              (∀ n : Usize, found1 = some n → RootAt k n.val ∧ start.val ≤ n.val ∧
                ∀ n', RootAt k n' → start.val ≤ n' → n.val ≤ n') ∧
            (if found1 = none then segs.val.length + 1 - i1.val else 0) <
              segs.val.length + 1 - i.val := by
          intro found1 hf hcases
          refine ⟨Or.inr hlt', ?_, ?_, ?_⟩
          · intro hn n hr hsn
            have h2 := hnone rfl n hr hsn
            by_contra hc
            have he : n = i.val + 2 := by omega
            subst he
            rw [hn] at hf
            simp only [reduceCtorEq, false_iff, not_and] at hf
            exact hf (by omega) hr
          · intro n hn
            rcases hcases with h | h
            · rw [h] at hn; cases hn
            · rw [h] at hn
              cases hn
              obtain ⟨hst, hr⟩ := hf.mp h
              refine ⟨by rw [hi3]; exact hr, hst, fun n' hr' hs' => ?_⟩
              have := hnone rfl n' hr' hs'
              omega
          · rcases hcases with h | h <;> simp [h] <;> omega
        split
        · rename_i hge
          step as ⟨s0, hs0⟩
          rw [← hs0] at r0
          step with is_label_spec r0 as ⟨b1, hb1⟩
          split
          · rename_i hb1t
            step as ⟨s1, hs1⟩
            have r1' : SegRep s1 (k[i.val + 1]'hjk) := by
              rw [hs1]; simp only [hi1]; exact forall₂_get hs (i.val + 1) (by omega)
            step with is_position_zero_spec r1' as ⟨b2, hb2⟩
            split
            · rename_i hb2t
              rw [bind_ok, spec_ok]
              refine key (some i3) ?_ (Or.inr rfl)
              simp only [true_iff]
              refine ⟨by simpa using hge, rootAt_iff.mpr ⟨?_, ?_⟩⟩
              · obtain ⟨l, hl⟩ := hb1.mp hb1t
                exact ⟨l, by rw [hk0, hl]⟩
              · rw [hk1, hb2.mp hb2t]
            · rename_i hb2f
              rw [bind_ok, spec_ok]
              refine key none ⟨fun h => (by cases h), fun ⟨_, hr⟩ => ?_⟩ (Or.inl rfl)
              exfalso
              apply hb2f
              apply hb2.mpr
              have := (rootAt_iff.mp hr).2
              rw [hk1] at this
              exact Option.some.inj this
          · rename_i hb1f
            rw [bind_ok, spec_ok]
            refine key none ⟨fun h => (by cases h), fun ⟨_, hr⟩ => ?_⟩ (Or.inl rfl)
            exfalso
            apply hb1f
            apply hb1.mpr
            obtain ⟨l, hl⟩ := (rootAt_iff.mp hr).1
            rw [hk0] at hl
            exact ⟨l, Option.some.inj hl⟩
        · rename_i hge
          rw [bind_ok, spec_ok]
          refine key none ⟨fun h => (by cases h), fun ⟨h, _⟩ => ?_⟩ (Or.inl rfl)
          exfalso
          apply hge
          scalar_tac
      · simp only [hlt, ↓reduceIte, spec_ok]
        refine ⟨fun n h => (by cases h), fun _ n hr => ?_⟩
        by_contra hc
        have := hnone rfl n hr (by omega)
        have h1 : ¬ i1.val < segs.val.length := by simpa using hlt
        obtain ⟨_, _, -, h2⟩ := hr
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
  · exact ⟨Or.inl (by simp), fun _ n hr _ => hr.1, fun n h => by cases h⟩

/-- `innermost_root`: the length of the innermost root of the key, `0` when it has none. -/
theorem innermost_root_spec {segs : Slice eval.heap.Seg} {k : Key}
    (hs : List.Forall₂ SegRep segs.val k) (hlen : segs.val.length < Usize.max) :
    eval.query.canon.innermost_root segs ⦃ n => (n.val = 0 → ∀ n', ¬ RootAt k n') ∧
      (n.val ≠ 0 → RootAt k n.val) ∧ ∀ n', RootAt k n' → n' ≤ n.val ⦄ := by
  unfold eval.query.canon.innermost_root eval.query.canon.innermost_root_loop
  have hkl := hs.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Bool) => if q.2 then segs.val.length + 2 - q.1.val else 0)
    (inv := fun q => q.1.val ≤ segs.val.length ∧ (q.1.val ≠ 0 → RootAt k q.1.val) ∧
      (q.2 = false → ∀ n, RootAt k n → n ≤ q.1.val))
  · rintro ⟨len, more⟩ ⟨hl, hr, hm⟩
    simp only at hl hr hm ⊢
    unfold eval.query.canon.innermost_root_loop.body
    cases more with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hm' := hm rfl
      refine ⟨fun h0 n' hn' => ?_, hr, hm'⟩
      have := hm' n' hn'
      have := hn'.1
      omega
    | true =>
      simp only [↓reduceIte]
      step as ⟨i, hi⟩
      step with first_root_spec hs i as ⟨o, hsome, hnone⟩
      cases o with
      | none =>
        simp only [spec_ok, Bool.false_eq_true, ↓reduceIte, forall_const]
        refine ⟨hl, hr, fun n hn => ?_, by omega⟩
        have := hnone rfl n hn
        omega
      | some n =>
        simp only [spec_ok, ↓reduceIte, reduceCtorEq, false_implies]
        obtain ⟨hrn, hsn, -⟩ := hsome n rfl
        have hnl : n.val ≤ segs.val.length := by
          obtain ⟨_, _, -, h2⟩ := hrn
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega
        refine ⟨hnl, fun _ => hrn, trivial, ?_⟩
        omega
  · exact ⟨by simp, fun h => absurd rfl h, fun h => by cases h⟩

/-! ## The position `0` -/

/-- `has_zero`: whether a key holds the position `0`. -/
theorem has_zero_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k) :
    eval.query.canon.has_zero heap path ⦃ b => b = decide (Segment.position 0 ∈ k) ⦄ := by
  unfold eval.query.canon.has_zero
  refine spec_bind (path_segments_spec heap hw path k hp) ?_
  rintro segs ⟨hs, -⟩
  unfold eval.query.canon.has_zero_loop
  have hkl := hs.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => if q.1 then 0 else segs.val.length + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ segs.val.length ∧
      (q.1 = true ↔ Segment.position 0 ∈ k.take q.2.val))
  · rintro ⟨found, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold eval.query.canon.has_zero_loop.body
    cases found with
    | true =>
      simp only [↓reduceIte, spec_ok]
      have := hf.mp rfl
      exact (decide_eq_true ((List.take_sublist _ _).subset this)).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < alloc.vec.Vec.len segs
      · have hlt' : i.val < segs.val.length := by simpa using hlt
        simp only [hlt, ↓reduceIte]
        step as ⟨s, hsv⟩
        have r0 := forall₂_get hs i.val hlt'
        rw [← hsv] at r0
        have hik : i.val < k.length := by omega
        have htk : k.take (i.val + 1) = k.take i.val ++ [k[i.val]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hik]; rfl
        have hz : Segment.position 0 ∈ k.take (i.val + 1) ↔ k[i.val] = .position 0 := by
          rw [htk, List.mem_append, List.mem_singleton]
          have : Segment.position 0 ∉ k.take i.val := fun h => by simpa using hf.mpr h
          constructor
          · rintro (h | h)
            · exact absurd h this
            · exact h.symm
          · exact fun h => Or.inr h.symm
        generalize k[i.val] = g at r0 hz
        split <;> (try split) <;> simp only [bind_ok] <;> step as ⟨i2, hi2⟩ <;>
          refine ⟨by omega, ?_, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ <;>
          rw [hi2, hz] <;>
          cases g <;> simp_all [SegRep, NatRep]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : i.val = segs.val.length := by
          have : ¬ i.val < segs.val.length := by simpa using hlt
          omega
        rw [this, hkl, List.take_length] at hf
        rw [eq_comm, decide_eq_false_iff_not]
        exact fun h => by simpa using hf.mpr h
  · exact ⟨by simp, by simp⟩

/-- A part with the position `0` made `1`. -/
def zeroToOne : Segment → Segment
  | .position 0 => .position 1
  | g => g

/-- The segment loop replaces every zero position before the path is interned. -/
theorem zero_to_one_segments (segs : alloc.vec.Vec eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k) :
    eval.query.canon.zero_to_one_loop segs 0#usize ⦃ r =>
      List.Forall₂ SegRep r.val (k.map zeroToOne) ⦄ := by
  have hkl := hs.length_eq
  unfold eval.query.canon.zero_to_one_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Seg × Usize) => k.length - q.2.val)
    (inv := fun q => q.2.val ≤ k.length ∧ q.1.val.length = k.length ∧
      ∀ (j : Nat) (hj : j < k.length) (hj' : j < q.1.val.length),
        SegRep (q.1.val[j]'hj') (if j < q.2.val then zeroToOne (k[j]'hj) else k[j]'hj))
  · rintro ⟨sg, i⟩ ⟨hi, hl, hr⟩
    simp only at hi hl hr ⊢
    unfold eval.query.canon.zero_to_one_loop.body
    by_cases hlt : i < alloc.vec.Vec.len sg
    · have hlt' : i.val < sg.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have r0 := hr i.val (by omega) hlt'
      simp only [lt_irrefl, ↓reduceIte] at r0
      rw [← hx] at r0
      have keep : ∀ (sg' : alloc.vec.Vec eval.heap.Seg), sg'.val.length = k.length →
          (∀ (j : Nat) (hj : j < k.length) (hj' : j < sg'.val.length),
            SegRep (sg'.val[j]'hj')
              (if j < i.val + 1 then zeroToOne (k[j]'hj) else k[j]'hj)) →
          ∀ (i2 : Usize), i2.val = i.val + 1 →
          (i2.val ≤ k.length ∧ sg'.val.length = k.length ∧
            (∀ (j : Nat) (hj : j < k.length) (hj' : j < sg'.val.length),
              SegRep (sg'.val[j]'hj') (if j < i2.val then zeroToOne (k[j]'hj) else k[j]'hj)) ∧
            k.length - i2.val < k.length - i.val) := by
        intro sg' hl' hr' i2 hi2
        rw [hi2]
        exact ⟨by omega, hl', hr', by omega⟩
      generalize hg : k[i.val]'(by omega) = g at r0
      cases x with
      | Label u =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i2, hi2⟩
        refine keep sg hl (fun j hj hj' => ?_) i2 hi2
        have := hr j hj hj'
        by_cases hji : j = i.val
        · subst hji
          simp only [lt_irrefl, ↓reduceIte, Nat.lt_add_one] at this ⊢
          rw [hg] at this ⊢
          cases g <;> simp_all [SegRep, zeroToOne]
        · by_cases hj2 : j < i.val
          · simpa [hj2, show j < i.val + 1 by omega] using this
          · simpa [hj2, show ¬ j < i.val + 1 by omega] using this
      | Application u =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i2, hi2⟩
        refine keep sg hl (fun j hj hj' => ?_) i2 hi2
        have := hr j hj hj'
        by_cases hji : j = i.val
        · subst hji
          simp only [lt_irrefl, ↓reduceIte, Nat.lt_add_one] at this ⊢
          rw [hg] at this ⊢
          cases g <;> simp_all [SegRep, zeroToOne]
        · by_cases hj2 : j < i.val
          · simpa [hj2, show j < i.val + 1 by omega] using this
          · simpa [hj2, show ¬ j < i.val + 1 by omega] using this
      | Position u =>
        cases g with
        | label _ => simp [SegRep] at r0
        | application _ => simp [SegRep] at r0
        | position jj =>
        simp only [SegRep, NatRep] at r0
        by_cases hu : u.val = 0
        · have hjj : jj = 0 := by omega
          subst hjj
          simp only [hu, bind_ok, ↓reduceIte]
          step as ⟨yb, hy, hback⟩
          obtain ⟨y, back⟩ := yb
          simp only at hback
          subst hback
          step as ⟨i2, hi2⟩
          refine keep _ (by simp [hl]) (fun j hj hj' => ?_) i2 hi2
          simp only [alloc.vec.Vec.set_val_eq]
          by_cases hji : j = i.val
          · subst hji
            simp only [List.getElem_set_self, Nat.lt_add_one, ↓reduceIte, hg, zeroToOne]
            exact ⟨rfl, by simp [nameLimit]⟩
          · rw [List.getElem_set_ne (Ne.symm hji)]
            have := hr j hj (by simpa using hj')
            by_cases hj2 : j < i.val
            · simpa [hj2, show j < i.val + 1 by omega] using this
            · simpa [hj2, show ¬ j < i.val + 1 by omega] using this
        · have hne : ∀ n, u.val = n + 1 → True := fun _ _ => trivial
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hu
          simp only [hn, bind_ok, Bool.false_eq_true, ↓reduceIte]
          step as ⟨i2, hi2⟩
          refine keep sg hl (fun j hj hj' => ?_) i2 hi2
          have := hr j hj hj'
          by_cases hji : j = i.val
          · subst hji
            simp only [lt_irrefl, ↓reduceIte, Nat.lt_add_one] at this ⊢
            rw [hg] at this ⊢
            simp only [zeroToOne]
            split
            · rename_i h0; cases h0; omega
            · exact this
          · by_cases hj2 : j < i.val
            · simpa [hj2, show j < i.val + 1 by omega] using this
            · simpa [hj2, show ¬ j < i.val + 1 by omega] using this
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hik : i.val = k.length := by
        have : ¬ i.val < sg.val.length := by simpa using hlt
        omega
      refine List.forall₂_iff_get.mpr ⟨by simp [hl], fun j h1 h2 => ?_⟩
      have hjk : j < k.length := by omega
      have := hr j hjk h1
      simp only [hik, hjk, ↓reduceIte] at this
      simpa using this
  · refine ⟨by simp, by omega, fun j hj hj' => ?_⟩
    simp only [show (0#usize).val = 0 from rfl, Nat.not_lt_zero, ↓reduceIte]
    exact forall₂_get hs j hj'

/-- `zero_to_one`: the key with every position `0` made `1`; the cells it adds are cells of
keys, each a prefix of the key made (`NewPrefixes`). -/
theorem zero_to_one_new_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length < Usize.max) :
    eval.query.canon.zero_to_one heap path ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (k.map zeroToOne) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + k.length ∧ NewPaths heap r.2 ∧
      NewPrefixes heap r.2 (k.map zeroToOne) ⦄ := by
  unfold eval.query.canon.zero_to_one
  refine spec_bind (path_segments_spec heap hw path k hp) ?_
  rintro segs ⟨hs, -⟩
  refine spec_bind (zero_to_one_segments segs k hs) ?_
  intro segs1 hs1
  have hl1 : segs1.val.length = k.length := by simpa using hs1.length_eq
  refine spec_mono (path_of_new_spec heap hw (alloc.vec.Vec.deref segs1) (k.map zeroToOne)
    (by simpa [alloc.vec.Vec.deref] using hs1)
    (by simpa [alloc.vec.Vec.deref, hl1] using hroom)) ?_
  rintro r ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, by simpa [hl1] using h4, h5, h6⟩

/-- `zero_to_one`: the key with every position `0` made `1`; the cells it adds are cells of
keys. -/
theorem zero_to_one_kids_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length < Usize.max) :
    eval.query.canon.zero_to_one heap path ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (k.map zeroToOne) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + k.length ∧ NewPaths heap r.2 ⦄ :=
  spec_mono (zero_to_one_new_spec heap hw path k hp hroom) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- `zero_to_one`: the key with every position `0` made `1`. -/
theorem zero_to_one_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length < Usize.max) :
    eval.query.canon.zero_to_one heap path ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (k.map zeroToOne) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + k.length ⦄ :=
  spec_mono (zero_to_one_kids_spec heap hw path k hp hroom) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## The swap of two roots -/

/-- The loops of `swap_path`: the parts of `segs` from `i` on, after `out`. -/
theorem swap_path_loop0_spec (segs out : alloc.vec.Vec eval.heap.Seg) (i : Usize)
    (hi : i.val ≤ segs.val.length)
    (hroom : out.val.length + segs.val.length ≤ Usize.max) :
    eval.query.canon.swap_path_loop0 segs out i ⦃ r => r.val = out.val ++ segs.val.drop i.val ⦄ := by
  unfold eval.query.canon.swap_path_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Seg × Usize) => segs.val.length - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ segs.val.length ∧
      q.1.val = out.val ++ (segs.val.drop i.val).take (q.2.val - i.val))
  · rintro ⟨o, j⟩ ⟨hij, hj, ho⟩
    simp only at hij hj ho ⊢
    unfold eval.query.canon.swap_path_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len segs
    · have hlt' : j.val < segs.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hol : o.val.length < Usize.max := by
        rw [ho]; simp; omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, show j.val + 1 - i.val = (j.val - i.val) + 1 by omega, List.take_add_one]
      simp only [List.append_assoc, List.getElem?_drop]
      rw [show i.val + (j.val - i.val) = j.val by omega, List.getElem?_eq_getElem hlt', hx]
      rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjs : j.val = segs.val.length := by
        have : ¬ j.val < segs.val.length := by simpa using hlt
        omega
      rw [ho, hjs]
      simp
  · exact ⟨le_refl _, hi, by simp⟩

theorem swap_path_loop1_eq : eval.query.canon.swap_path_loop1 = eval.query.canon.swap_path_loop0 := by
  funext segs out i
  unfold eval.query.canon.swap_path_loop1 eval.query.canon.swap_path_loop0
  rfl

/-- `swap_path`: the cell of the key with the prefix of one root swapped for the other
(`Ren.swapK`); the cells it adds are cells of keys, each a prefix of the key made
(`NewPrefixes`). -/
theorem swap_path_new_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (s : eval.query.canon.Swap) (path : Usize) {Ra Rb k : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length + max Ra.length Rb.length < Usize.max) :
    eval.query.canon.swap_path heap s path ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (swapK Ra Rb k) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + k.length + max Ra.length Rb.length ∧
      NewPaths heap r.2 ∧ NewPrefixes heap r.2 (swapK Ra Rb k) ⦄ := by
  unfold eval.query.canon.swap_path
  refine spec_bind (path_segments_spec heap hw path k hp) ?_
  rintro segs ⟨hs, -⟩
  refine spec_bind (path_segments_spec heap hw s.a Ra ha) ?_
  rintro a ⟨has, -⟩
  refine spec_bind (path_segments_spec heap hw s.b Rb hb) ?_
  rintro b ⟨hbs, -⟩
  have hsl := hs.length_eq
  have hal := has.length_eq
  have hbl := hbs.length_eq
  -- the key after the prefix of one root, after the other root
  have swap_out : ∀ (fr tt : alloc.vec.Vec eval.heap.Seg) (Rf Rt : Key),
      List.Forall₂ SegRep fr.val Rf → List.Forall₂ SegRep tt.val Rt → Rf <+: k →
      heap.cells.val.length + k.length + Rt.length < Usize.max →
      (eval.query.canon.swap_path_loop0 segs tt (alloc.vec.Vec.len fr) >>= fun out =>
        eval.query.canon.path_of heap (alloc.vec.Vec.deref out)) ⦃ r =>
        HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧ PathRep r.2 r.1.val (Rt ++ k.drop Rf.length) ∧
        r.2.cells.val.length ≤ heap.cells.val.length + k.length + Rt.length ∧
        NewPaths heap r.2 ∧ NewPrefixes heap r.2 (Rt ++ k.drop Rf.length) ⦄ := by
    intro fr tt Rf Rt hf ht hpre hrt
    have hfl := hf.length_eq
    have htl := ht.length_eq
    have hle := hpre.length_le
    have hfr : (alloc.vec.Vec.len fr).val = Rf.length := by
      rw [alloc.vec.Vec.len_val, ← hfl]
    refine spec_bind (swap_path_loop0_spec segs tt _ (by omega) (by omega)) ?_
    intro out hout
    have hos : List.Forall₂ SegRep out.val (Rt ++ k.drop Rf.length) := by
      rw [hout, hfr]
      exact List.rel_append ht (List.forall₂_drop _ hs)
    have hol : out.val.length ≤ k.length + Rt.length := by
      rw [hout, hfr]; simp; omega
    refine spec_mono (path_of_new_spec heap hw (alloc.vec.Vec.deref out) (Rt ++ k.drop Rf.length)
      (by simpa [alloc.vec.Vec.deref] using hos)
      (by
        have : heap.cells.val.length + out.val.length < Usize.max := by omega
        simpa [alloc.vec.Vec.deref] using this)) ?_
    rintro r ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, by simp at h4; omega, h5, h6⟩
  refine spec_bind (starts_with_spec (pre := alloc.vec.Vec.deref a)
    (segs := alloc.vec.Vec.deref segs) (by simpa [alloc.vec.Vec.deref] using has)
    (by simpa [alloc.vec.Vec.deref] using hs)) ?_
  intro b1 hb1
  by_cases h1 : Ra <+: k
  · simp only [hb1, h1, decide_true, ↓reduceIte]
    refine spec_mono (swap_out a b Ra Rb has hbs h1 (by omega)) ?_
    rintro r ⟨e1, e2, e3, e4, e5, e6⟩
    exact ⟨e1, e2, by rw [swap_one h1]; exact e3, by omega, e5, by rw [swap_one h1]; exact e6⟩
  · simp only [hb1, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (starts_with_spec (pre := alloc.vec.Vec.deref b)
      (segs := alloc.vec.Vec.deref segs) (by simpa [alloc.vec.Vec.deref] using hbs)
      (by simpa [alloc.vec.Vec.deref] using hs)) ?_
    intro b2 hb2
    by_cases h2 : Rb <+: k
    · simp only [hb2, h2, decide_true, ↓reduceIte]
      rw [swap_path_loop1_eq]
      refine spec_mono (swap_out b a Rb Ra hbs has h2 (by omega)) ?_
      rintro r ⟨e1, e2, e3, e4, e5, e6⟩
      exact ⟨e1, e2, by rw [swap_two h1 h2]; exact e3, by omega, e5,
        by rw [swap_two h1 h2]; exact e6⟩
    · simp only [hb2, h2, decide_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨heapExtends_refl heap, hw, by rw [swap_none h1 h2]; exact hp, by omega,
        newPaths_refl heap, newPrefixes_refl heap _⟩

/-- `swap_path`: the cell of the key with the prefix of one root swapped for the other
(`Ren.swapK`). -/
theorem swap_path_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (s : eval.query.canon.Swap) (path : Usize) {Ra Rb k : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length + max Ra.length Rb.length < Usize.max) :
    eval.query.canon.swap_path heap s path ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (swapK Ra Rb k) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + k.length + max Ra.length Rb.length ∧
      NewPaths heap r.2 ⦄ :=
  spec_mono (swap_path_new_spec heap hw s path ha hb hp hroom) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Lemma.Link.QueryCanon
