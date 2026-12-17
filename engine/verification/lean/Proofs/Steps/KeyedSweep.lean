module
public import Proofs.Steps.KeyedHash
public import Proofs.Steps.KeyedLoops

/-! The sweep of `sweep_group` (`engine/src/core/eval/keyed.rs`): parts of one kind, in the order of their
starts; a part conflicts with an earlier one exactly when the earlier one does not end before its
start (`kd_sweep_conflict`), and one that ends before a start ends before every later start
(`kd_endsBefore_mono`). Of two parts, the one that ends later ends before only the starts that the
other ends before (`kd_covers_of_end`), so the latest end is that of one part. A member is marked
(`KdSet`) when its part conflicts with the part of another member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-! ## Scalars -/

theorem kd_sc_gt_of_lt {a b : Sc} (h : Sc.cmp b a = some .lt) : Sc.cmp a b = some .gt := by
  cases a <;> cases b <;> simp only [Sc.cmp, Option.some.injEq, reduceCtorEq] at h ⊢
  all_goals exact Std.OrientedCmp.gt_of_lt h

theorem kd_sc_lt_of_gt {a b : Sc} (h : Sc.cmp a b = some .gt) : Sc.cmp b a = some .lt := by
  cases a <;> cases b <;> simp only [Sc.cmp, Option.some.injEq, reduceCtorEq] at h ⊢
  all_goals exact Std.OrientedCmp.lt_of_gt h

theorem kd_sc_le_of_not_gt {a b : Sc} (hk : scKind a = scKind b) (h : Sc.cmp a b ≠ some .gt) :
    ScLE a b :=
  (kd_sc_le_or_gt hk).resolve_right fun h' => h (kd_sc_gt_of_lt h')

theorem kd_scLE_not_gt {a b : Sc} (h : ScLE a b) : Sc.cmp a b ≠ some .gt := by
  rcases h with h | h <;> rw [h] <;> simp

theorem kd_scLE_kind {a b : Sc} (h : ScLE a b) : scKind a = scKind b :=
  kd_sc_cmp_isSome.mp (by rcases h with h | h <;> simp [h])

theorem kd_sc_lt_kind {a b : Sc} (h : Sc.cmp a b = some .lt) : scKind a = scKind b :=
  kd_sc_cmp_isSome.mp (by simp [h])

theorem kd_sc_lt_not_eq {a b : Sc} (h : Sc.cmp a b = some .lt) : a ≠ b := by
  rintro rfl; rw [kd_sc_cmp_self] at h; cases h

/-! ## The sweep -/

/-- A part that starts at `a`, of the kind of `a`. -/
def KdKindOf (sh : KdShape) (k : Nat) : Prop :=
  ∃ a, kdStart sh = some a ∧ scKind a = k

/-- A part that starts at `a` conflicts with one that starts at `b`, not before `a`, exactly when
it does not end before `b`. -/
theorem kd_sweep_conflict {x y : Value} {a b : Sc} (hx : kdStart (kdShapeOf x) = some a)
    (hy : kdStart (kdShapeOf y) = some b) (hk : scKind a = scKind b)
    (hab : Sc.cmp a b ≠ some .gt) :
    PartsConflict x y ↔ ¬ kdEndsBefore (kdShapeOf x) b := by
  have hle : ScLE a b := kd_sc_le_of_not_gt hk hab
  unfold PartsConflict
  simp only [kd_partMatches_shape]
  cases hsx : kdShapeOf x with
  | never => rw [hsx] at hx; cases hx
  | point s =>
    rw [hsx] at hx
    simp only [kdStart, Option.some.injEq] at hx
    subst hx
    simp only [kdEndsBefore]
    cases hsy : kdShapeOf y with
    | never => rw [hsy] at hy; cases hy
    | point t =>
      rw [hsy] at hy
      simp only [kdStart, Option.some.injEq] at hy
      subst hy
      constructor
      · rintro ⟨u, hs, ht⟩ h
        have eq := kd_sc_cmp_eq.mpr ((kd_sc_cmp_eq.mp hs).trans (kd_sc_cmp_eq.mp ht).symm)
        rw [eq] at h
        contradiction
      · intro h
        rcases hle with hl | hl
        · exact absurd hl h
        · exact ⟨t, hl, kd_sc_cmp_self t⟩
    | span l h =>
      rw [hsy] at hy
      simp only [kdStart, Option.some.injEq] at hy
      subst hy
      have hlh := (kd_shape_span hsy).1
      constructor
      · rintro ⟨u, hs, hu1, -⟩ hlt
        have back := kd_sc_cmp_eq.mpr (kd_sc_cmp_eq.mp hs).symm
        exact kd_sc_not_le_of_lt hlt (kd_sc_le_trans hu1 (.inr back))
      · intro hn
        rcases hle with hl | hl
        · exact absurd hl hn
        · exact ⟨l, hl, Or.inr (kd_sc_cmp_self l), hlh⟩
  | span l h =>
    rw [hsx] at hx
    simp only [kdStart, Option.some.injEq] at hx
    subst hx
    simp only [kdEndsBefore, not_not]
    have hlh := (kd_shape_span hsx).1
    cases hsy : kdShapeOf y with
    | never => rw [hsy] at hy; cases hy
    | point t =>
      rw [hsy] at hy
      simp only [kdStart, Option.some.injEq] at hy
      subst hy
      constructor
      · rintro ⟨u, ⟨-, hu⟩, ht⟩; exact kd_sc_gt_of_lt (kd_sc_le_lt (.inr ht) hu)
      · intro hg; exact ⟨t, ⟨hle, kd_sc_lt_of_gt hg⟩, kd_sc_cmp_self t⟩
    | span l' h' =>
      rw [hsy] at hy
      simp only [kdStart, Option.some.injEq] at hy
      subst hy
      have hlh' := (kd_shape_span hsy).1
      constructor
      · rintro ⟨u, ⟨-, hu⟩, hu', -⟩; exact kd_sc_gt_of_lt (kd_sc_le_lt hu' hu)
      · intro hg
        exact ⟨l', ⟨hle, kd_sc_lt_of_gt hg⟩, Or.inr (kd_sc_cmp_self l'), hlh'⟩

/-- A part that ends before a start ends before every later start of its kind. -/
theorem kd_endsBefore_mono {x : Value} {a b c : Sc} (hx : kdStart (kdShapeOf x) = some a)
    (hk : scKind a = scKind b) (h : kdEndsBefore (kdShapeOf x) b) (hbc : ScLE b c) :
    kdEndsBefore (kdShapeOf x) c := by
  cases hsx : kdShapeOf x with
  | never => rw [hsx] at hx; cases hx
  | point s =>
    rw [hsx] at h
    exact kd_sc_lt_le h hbc
  | span l hh =>
    rw [hsx] at h hx
    simp only [kdStart, Option.some.injEq] at hx
    subst hx
    simp only [kdEndsBefore] at h ⊢
    have hkh : scKind hh = scKind b := by
      rw [← hk]; exact (kd_sc_lt_kind (kd_shape_span hsx).1).symm
    exact kd_scLE_not_gt (kd_sc_le_trans (kd_sc_le_of_not_gt hkh h) hbc)

/-! ## The keys of rows -/

/-- The key of the row `m` of a table. -/
def kdKeyOf (rl : List (Instance × List Value)) (m : Nat) : List Value :=
  (rl[m]?.map (·.2)).getD []

/-- The part at the place `p` of the key of the row `m`. -/
def kdPart (rl : List (Instance × List Value)) (p m : Nat) : Value :=
  (kdKeyOf rl m).getD p (.bool false)

theorem kd_key_of_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (m : Nat)
    (hm : m < rows.val.length) :
    eval.keyed.key_of vs rows.val[m] ⦃ s =>
      List.Forall₂ (ValueRep nodes heap) (s.val.map (·.val)) (kdKeyOf rl m) ⦄ := by
  obtain ⟨I, ks, hrl, -, hs, hks⟩ := kd_rowsRep_get hrows m hm
  apply spec_mono (kd_key_of_spec vs rows.val[m] (by simpa using hs))
  intro s hsv
  rw [hsv]
  simp only [kdKeyOf, hrl, Option.map_some, Option.getD_some]
  exact hks

/-- The part at `p` of the key of a row, as the Rust reads it. -/
theorem kd_part_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {s : Slice Usize}
    {rl : List (Instance × List Value)} {m : Nat}
    (hs : List.Forall₂ (ValueRep nodes heap) (s.val.map (·.val)) (kdKeyOf rl m)) (p : Usize)
    (hp : p.val < (kdKeyOf rl m).length) :
    Slice.index_usize s p ⦃ c => ValueRep nodes heap c.val (kdPart rl p.val m) ⦄ := by
  have hl : s.val.length = (kdKeyOf rl m).length := by simpa using hs.length_eq
  step as ⟨c, hc⟩
  obtain ⟨hj, hv⟩ := kd_forall₂_getElem hs (j := p.val) (by simp; omega)
  rw [hc]
  simp only [kdPart, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  simpa using hv

/-- A row whose part at `p` the Rust reads, and which matches some scalar. -/
def KdRowAt (rows : Slice eval.heap.Row) (rl : List (Instance × List Value)) (p : Nat) (m : Nat) :
    Prop :=
  m < rows.val.length ∧ p < (kdKeyOf rl m).length ∧ kdShapeOf (kdPart rl p m) ≠ .never

theorem kd_filter_take_succ {α : Type} (f : α → Bool) (l : List α) (a : Nat) (h : a < l.length) :
    (l.take (a + 1)).filter f = (l.take a).filter f ++ (if f l[a] then [l[a]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.filter_append]
  cases hf : f l[a] <;> simp [hf]

/-- The starts of the parts of the members. -/
theorem kd_sweep_starts_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (p : Usize) (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val) :
    eval.keyed.sweep_group_loop0 heap rows vs members p (alloc.vec.Vec.new Usize) 0#usize
      ⦃ starts => ∃ xs, List.Forall₂ (ValueRep nodes heap) (starts.val.map (·.val)) xs ∧
        xs.length = members.val.length ∧ ∀ (j : Nat) (hj : j < xs.length)
          (hj' : j < members.val.length),
          scOf xs[j] = kdStart (kdShapeOf (kdPart rl p.val members.val[j].val)) ⦄ := by
  unfold eval.keyed.sweep_group_loop0
  have hmax := members.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Usize) => members.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ members.val.length ∧ s.1.val.length = s.2.val ∧
      ∃ xs, List.Forall₂ (ValueRep nodes heap) (s.1.val.map (·.val)) xs ∧
        xs.length = s.2.val ∧ ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
          scOf xs[j] = kdStart (kdShapeOf (kdPart rl p.val members.val[j].val)))
  · rintro ⟨starts, i⟩ ⟨hi, hl, xs, hxs, hxl, hxv⟩
    unfold eval.keyed.sweep_group_loop0.body
    simp only at hi hl hxl hxv hxs ⊢
    by_cases hlt : i < Slice.len members
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < members.val.length := by scalar_tac
      obtain ⟨hm1, hm2, hm3⟩ := hms _ (List.getElem_mem hlt')
      step as ⟨m, hm⟩
      rw [hm]
      step as ⟨row, hrow⟩
      rw [hrow]
      step with kd_key_of_rep rows vs rl hrows members.val[i.val].val hm1 as ⟨s, hs⟩
      step with kd_part_rep hs p hm2 as ⟨c, hc⟩
      step with kd_kind_and_start_spec heap c _ nodes hc hm3 as ⟨kk, i4, wv, sc, hw, hsc, hst, hkk⟩
      step as ⟨starts1, hstarts1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by omega, by simp [hstarts1]; omega, ⟨xs ++ [wv], ?_, by simp; omega, ?_⟩, by omega⟩
      · rw [hstarts1]
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append hxs (.cons hw .nil)
      · intro j hj hj'
        simp only [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · rw [List.getElem_append_left hj]; exact hxv j hj hj'
        · subst hj
          rw [List.getElem_append_right (by omega)]
          simp only [hxl, Nat.sub_self, List.getElem_cons_zero, hsc, hst]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = members.val.length := by scalar_tac
      exact ⟨xs, hxs, by omega, hxv⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], [], by simp [alloc.vec.Vec.new], rfl,
      fun j hj => absurd hj (by simp)⟩

/-- The start of the part at `p` of a row. -/
noncomputable def kdSt (rl : List (Instance × List Value)) (p : Nat) (m : Nat) : Sc :=
  (kdStart (kdShapeOf (kdPart rl p m))).getD (.bool false)

theorem kd_start_some {v : Value} (h : kdShapeOf v ≠ .never) :
    ∃ s, kdStart (kdShapeOf v) = some s := by
  cases hs : kdShapeOf v with
  | point s => exact ⟨s, rfl⟩
  | span l _ => exact ⟨l, rfl⟩
  | never => exact absurd hs h

theorem kd_start_st {rl : List (Instance × List Value)} {p m : Nat}
    (h : kdShapeOf (kdPart rl p m) ≠ .never) :
    kdStart (kdShapeOf (kdPart rl p m)) = some (kdSt rl p m) := by
  obtain ⟨s, hs⟩ := kd_start_some h
  simp [kdSt, hs]


/-- A list of distinct positions below `n`, `n` of them, has every position below `n`. -/
theorem kd_mem_of_nodup_lt {l : List Nat} {n : Nat} (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < n)
    (hl : l.length = n) : ∀ j < n, j ∈ l := by
  classical
  have hsub : l.toFinset ⊆ Finset.range n := fun i hi => by
    rw [List.mem_toFinset] at hi; simpa using hlt i hi
  have hc : (Finset.range n).card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hl, Finset.card_range]
  have he := Finset.eq_of_subset_of_card_le hsub hc
  intro j hj
  have : j ∈ l.toFinset := by rw [he]; simpa using hj
  simpa using this

/-! ## The order of the sweep -/

/-- The row at the position `x` of the order. -/
def kdRow (ms ord : List Nat) (x : Nat) : Nat := ms.getD (ord.getD x 0) 0

/-- What the sweep starts from: the order is the positions of the members, distinct, in the
order of the starts of their parts, which are of one kind `K`. -/
structure SweepHyp (ms ord : List Nat) (g : Nat → Value) (st : Nat → Sc) (K : Nat) : Prop where
  ord_nodup : ord.Nodup
  ord_lt : ∀ i ∈ ord, i < ms.length
  ms_nodup : ms.Nodup
  sorted : ∀ x y, x < y → y < ord.length →
    Sc.cmp (st (kdRow ms ord x)) (st (kdRow ms ord y)) ≠ some .gt
  start : ∀ m ∈ ms, kdStart (kdShapeOf (g m)) = some (st m) ∧ scKind (st m) = K

section Sweep

variable {ms ord : List Nat} {g : Nat → Value} {st : Nat → Sc} {K : Nat}

theorem kd_row_mem (H : SweepHyp ms ord g st K) {x : Nat} (hx : x < ord.length) :
    kdRow ms ord x ∈ ms := by
  unfold kdRow
  have h1 : ord.getD x 0 = ord[x] := by simp [List.getD_eq_getElem?_getD, hx]
  have h2 := H.ord_lt _ (List.getElem_mem hx)
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  exact List.getElem_mem h2

theorem kd_row_inj (H : SweepHyp ms ord g st K) {x y : Nat} (hx : x < ord.length)
    (hy : y < ord.length) (h : kdRow ms ord x = kdRow ms ord y) : x = y := by
  unfold kdRow at h
  have h1 : ord.getD x 0 = ord[x] := by simp [List.getD_eq_getElem?_getD, hx]
  have h1' : ord.getD y 0 = ord[y] := by simp [List.getD_eq_getElem?_getD, hy]
  have h2 := H.ord_lt _ (List.getElem_mem hx)
  have h2' := H.ord_lt _ (List.getElem_mem hy)
  rw [h1, h1', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some] at h
  have := (List.Nodup.getElem_inj_iff H.ms_nodup).mp h
  exact (List.Nodup.getElem_inj_iff H.ord_nodup).mp this

/-- Every member is the row of a position of the order. -/
theorem kd_row_onto (H : SweepHyp ms ord g st K) (hl : ord.length = ms.length) {m : Nat}
    (hm : m ∈ ms) : ∃ x < ord.length, kdRow ms ord x = m := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hjo : j ∈ ord := kd_mem_of_nodup_lt H.ord_nodup H.ord_lt hl j hj
  obtain ⟨x, hx, hxe⟩ := List.getElem_of_mem hjo
  refine ⟨x, hx, ?_⟩
  simp [kdRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, hxe,
    List.getElem?_eq_getElem hj]

/-- The start of a row is not after that of a later row. -/
theorem kd_sweep_le (H : SweepHyp ms ord g st K) {x y : Nat} (hxy : x ≤ y)
    (hy : y < ord.length) : ScLE (st (kdRow ms ord x)) (st (kdRow ms ord y)) := by
  rcases Nat.lt_or_eq_of_le hxy with h | rfl
  · apply kd_sc_le_of_not_gt _ (H.sorted x y h hy)
    rw [(H.start _ (kd_row_mem H (by omega))).2, (H.start _ (kd_row_mem H hy)).2]
  · exact Or.inr (kd_sc_cmp_self _)

/-- A row conflicts with the later row `y` exactly when it does not end before its start. -/
theorem kd_sweep_conf (H : SweepHyp ms ord g st K) {x y : Nat} (hxy : x ≤ y)
    (hy : y < ord.length) :
    PartsConflict (g (kdRow ms ord x)) (g (kdRow ms ord y)) ↔
      ¬ kdEndsBefore (kdShapeOf (g (kdRow ms ord x))) (st (kdRow ms ord y)) := by
  have hx' := H.start _ (kd_row_mem H (x := x) (by omega))
  have hy' := H.start _ (kd_row_mem H hy)
  exact kd_sweep_conflict hx'.1 hy'.1 (by rw [hx'.2, hy'.2])
    (kd_scLE_not_gt (kd_sweep_le H hxy hy))

end Sweep

theorem kd_pc_symm {x y : Value} (h : PartsConflict x y) : PartsConflict y x := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, h2, h1⟩

/-! ## The latest end -/

/-- The scalar at which a part that matches some scalar ends. -/
def kdEnd : KdShape → Option Sc
  | .point s => some s
  | .span _ h => some h
  | .never => none

/-- Every scalar of the kind `K` that the part `a` ends before, the part `b` ends before. -/
def KdCovers (K : Nat) (a b : KdShape) : Prop :=
  ∀ t, scKind t = K → kdEndsBefore a t → kdEndsBefore b t

theorem kd_covers_refl (K : Nat) (a : KdShape) : KdCovers K a a := fun _ _ h => h

theorem kd_covers_trans {K : Nat} {a b c : KdShape} (h1 : KdCovers K a b)
    (h2 : KdCovers K b c) : KdCovers K a c :=
  fun t ht h => h2 t ht (h1 t ht h)

/-- Of two parts of the kind `K`, the first ends before the end of the second exactly when the
second ends no earlier: then every start the second ends before, the first ends before;
otherwise the other way round. -/
theorem kd_covers_of_end {x y : Value} {a b e : Sc} {K : Nat}
    (hx : kdStart (kdShapeOf x) = some a) (hka : scKind a = K)
    (hy : kdStart (kdShapeOf y) = some b) (hkb : scKind b = K)
    (he : kdEnd (kdShapeOf y) = some e) :
    (kdEndsBefore (kdShapeOf x) e → KdCovers K (kdShapeOf y) (kdShapeOf x)) ∧
      (¬ kdEndsBefore (kdShapeOf x) e → KdCovers K (kdShapeOf x) (kdShapeOf y)) := by
  cases hsx : kdShapeOf x with
  | never => rw [hsx] at hx; cases hx
  | point s =>
    rw [hsx] at hx
    simp only [kdStart, Option.some.injEq] at hx
    obtain rfl := hx
    cases hsy : kdShapeOf y with
    | never => rw [hsy] at hy; cases hy
    | point u =>
      rw [hsy] at hy he
      simp only [kdStart, kdEnd, Option.some.injEq] at hy he
      obtain rfl := hy
      obtain rfl := he
      simp only [KdCovers, kdEndsBefore]
      constructor
      · intro h t _ h2; exact kd_sc_lt_le h (Or.inl h2)
      · intro h t _ h2
        exact kd_sc_le_lt (Or.resolve_right (kd_sc_le_or_gt (by omega)) h) h2
    | span l h =>
      have hkh := kd_sc_lt_kind (kd_shape_span hsy).1
      rw [hsy] at hy he
      simp only [kdStart, kdEnd, Option.some.injEq] at hy he
      obtain rfl := hy
      obtain rfl := he
      simp only [KdCovers, kdEndsBefore]
      constructor
      · intro h1 t ht h2; exact kd_sc_lt_le h1 (kd_sc_le_of_not_gt (by omega) h2)
      · intro h1 t _ h2
        rw [kd_sc_le_lt (Or.resolve_right (kd_sc_le_or_gt (by omega)) h1) h2]
        simp
  | span l h =>
    rw [hsx] at hx
    simp only [kdStart, Option.some.injEq] at hx
    have hkh := kd_sc_lt_kind (kd_shape_span hsx).1
    obtain rfl := hx
    cases hsy : kdShapeOf y with
    | never => rw [hsy] at hy; cases hy
    | point u =>
      rw [hsy] at hy he
      simp only [kdStart, kdEnd, Option.some.injEq] at hy he
      obtain rfl := hy
      obtain rfl := he
      simp only [KdCovers, kdEndsBefore]
      constructor
      · intro h1 t _ h2
        rw [kd_sc_le_lt (kd_sc_le_of_not_gt (by omega) h1) h2]
        simp
      · intro h1 t ht h2
        have hg := (by simpa using h1 : Sc.cmp _ _ = some .gt)
        exact kd_sc_lt_le (kd_sc_lt_of_gt hg) (kd_sc_le_of_not_gt (by omega) h2)
    | span l' h' =>
      have hkh' := kd_sc_lt_kind (kd_shape_span hsy).1
      rw [hsy] at hy he
      simp only [kdStart, kdEnd, Option.some.injEq] at hy he
      obtain rfl := hy
      obtain rfl := he
      simp only [KdCovers, kdEndsBefore]
      constructor
      · intro h1 t ht h2
        exact kd_scLE_not_gt (kd_sc_le_trans (kd_sc_le_of_not_gt (by omega) h1)
          (kd_sc_le_of_not_gt (by omega) h2))
      · intro h1 t ht h2
        have hg := (by simpa using h1 : Sc.cmp _ _ = some .gt)
        rw [kd_sc_lt_le (kd_sc_lt_of_gt hg) (kd_sc_le_of_not_gt (by omega) h2)]
        simp

theorem kd_end_of_spec (heap : eval.heap.Heap) (part : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap part.val v)
    (hn : kdShapeOf v ≠ .never) :
    eval.keyed.end_of heap part ⦃ r => ∃ w e, ValueRep nodes heap r.val w ∧ scOf w = some e ∧
      kdEnd (kdShapeOf v) = some e ⦄ := by
  unfold eval.keyed.end_of
  step with kd_shape_of_spec heap part v nodes hv as ⟨sh, hsh⟩
  cases sh with
  | Point a k =>
    obtain ⟨ha, s, hs, -⟩ := hsh
    simp only [spec_ok]
    exact ⟨v, s, by rw [ha]; exact hv, kd_shape_point hs, by simp [hs, kdEnd]⟩
  | Span lo hi k =>
    obtain ⟨x, y, l, h, -, -, hy, hs, -, hh, -⟩ := hsh
    simp only [spec_ok]
    exact ⟨y, h, hy, hh, by simp [hs, kdEnd]⟩
  | Never => exact absurd hsh hn

/-! ## Marks -/

/-- The marks `M'` are the marks `M` with the rows `S` marked too. -/
def KdSet (M M' : List Bool) (S : Nat → Prop) : Prop :=
  M'.length = M.length ∧ ∀ i, (M'[i]? = some true ↔ M[i]? = some true ∨ S i)

theorem kd_set_refl (M : List Bool) {S : Nat → Prop} (h : ∀ i, ¬ S i) : KdSet M M S :=
  ⟨rfl, fun i => by simp [h i]⟩

theorem kd_set_trans {M M' M'' : List Bool} {S S' : Nat → Prop} (h1 : KdSet M M' S)
    (h2 : KdSet M' M'' S') : KdSet M M'' (fun i => S i ∨ S' i) :=
  ⟨h2.1.trans h1.1, fun i => by rw [h2.2 i, h1.2 i, or_assoc]⟩

theorem kd_set_congr {M M' : List Bool} {S S' : Nat → Prop} (h : KdSet M M' S)
    (hS : ∀ i, S i ↔ S' i) : KdSet M M' S' :=
  ⟨h.1, fun i => by rw [h.2 i, hS i]⟩

theorem kd_set_mark {M : List Bool} {r : Nat} (hr : r < M.length) :
    KdSet M (M.set r true) (fun i => i = r) := by
  refine ⟨by simp, fun i => ?_⟩
  rw [List.getElem?_set]
  by_cases h : r = i
  · subst h; simp [hr]
  · simp [h, Ne.symm h]

/-! ## `sweep_group` -/

/-- The rows of a sweep marked so far: those at the positions below `k` whose part conflicts with
the part of the row at another position. -/
def kdSwept (ms ord : List Nat) (g : Nat → Value) (k : Nat) (i : Nat) : Prop :=
  ∃ x < k, kdRow ms ord x = i ∧ ∃ y < ord.length, y ≠ x ∧
    PartsConflict (g (kdRow ms ord x)) (g (kdRow ms ord y))

/-- The latest end of a sweep at the position `k`: none before the first row, and then the part
of a row done that every row done ends no later than. -/
def KdLatest (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ms ord : List Nat)
    (g : Nat → Value) (K : Nat) (k : Nat) (latest : Option Usize) : Prop :=
  (k = 0 ∧ latest = none) ∨ ∃ l x, latest = some l ∧ x < k ∧
    ValueRep nodes heap l.val (g (kdRow ms ord x)) ∧
    ∀ y < k, KdCovers K (kdShapeOf (g (kdRow ms ord x))) (kdShapeOf (g (kdRow ms ord y)))

/-- The loop of `sweep_group` over the rows in the order of their starts: it marks each member
whose part conflicts with the part of another member. -/
theorem kd_sweep_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (p : Usize) (starts order : alloc.vec.Vec Usize) (xs : List Value) (K : Nat)
    (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val)
    (hxs : List.Forall₂ (ValueRep nodes heap) (starts.val.map (·.val)) xs)
    (hxl : xs.length = members.val.length)
    (hxv : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
      scOf xs[j] = some (kdSt rl p.val members.val[j].val))
    (H : SweepHyp (members.val.map (·.val)) (order.val.map (·.val)) (kdPart rl p.val)
      (kdSt rl p.val) K)
    (hon : order.val.length = members.val.length)
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length) :
    eval.keyed.sweep_group_loop1 heap rows vs members p marked starts order none 0#usize ⦃ r =>
      KdSet marked.val r.val (fun i => i ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ i ∧
          PartsConflict (kdPart rl p.val i) (kdPart rl p.val j)) ⦄ := by
  set ms := members.val.map (·.val) with hmsd
  set ord := order.val.map (·.val) with hordd
  set g := kdPart rl p.val with hgd
  have hordl : ord.length = members.val.length := by simp [hordd, hon]
  have hmsl : ms.length = members.val.length := by simp [hmsd]
  have hmax := order.property
  have hrow : ∀ x (hx : x < ord.length), ∃ (h1 : order.val[x].val < members.val.length),
      kdRow ms ord x = members.val[order.val[x].val].val := by
    intro x hx
    have hx' : x < order.val.length := by simpa [hordd] using hx
    have h1 : order.val[x].val < members.val.length := by
      have := H.ord_lt (order.val[x].val)
        (by rw [hordd]; exact List.mem_map.mpr ⟨_, List.getElem_mem hx', rfl⟩)
      simpa [hmsl] using this
    refine ⟨h1, ?_⟩
    simp [kdRow, hordd, hmsd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx',
      List.getElem?_eq_getElem h1]
  have hrowAt : ∀ x < ord.length, KdRowAt rows rl p.val (kdRow ms ord x) := by
    intro x hx
    obtain ⟨u, hu, hue⟩ := List.mem_map.mp (kd_row_mem H hx)
    rw [← hue]
    exact hms u hu
  have hsl : starts.val.length = xs.length := by simpa using hxs.length_eq
  -- the start of the row at a position, as the Rust reads it
  have hstart : ∀ x (hx : x < ord.length), ∃ (h1 : order.val[x].val < xs.length),
      ValueRep nodes heap (starts.val[order.val[x].val]'(by omega)).val xs[order.val[x].val] ∧
      scOf xs[order.val[x].val] = some (kdSt rl p.val (kdRow ms ord x)) := by
    intro x hx
    obtain ⟨hi1, hre⟩ := hrow x hx
    have h1 : order.val[x].val < xs.length := by omega
    refine ⟨h1, ?_, ?_⟩
    · obtain ⟨hj2, hv⟩ := kd_forall₂_getElem hxs (j := order.val[x].val) (by simp; omega)
      simpa using hv
    · rw [hre]; exact hxv _ h1 hi1
  have hkind : ∀ x < ord.length, scKind (kdSt rl p.val (kdRow ms ord x)) = K :=
    fun x hx => (H.start _ (kd_row_mem H hx)).2
  have hst : ∀ x < ord.length, kdStart (kdShapeOf (g (kdRow ms ord x))) =
      some (kdSt rl p.val (kdRow ms ord x)) :=
    fun x hx => (H.start _ (kd_row_mem H hx)).1
  unfold eval.keyed.sweep_group_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × Option Usize × Usize) => ord.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ ord.length ∧ KdSet marked.val s.1.val (kdSwept ms ord g s.2.2.val) ∧
      KdLatest nodes heap ms ord g K s.2.2.val s.2.1)
  · rintro ⟨mk, latest, k⟩ ⟨hkn, hset, hlat⟩
    simp only at hkn hset hlat ⊢
    unfold eval.keyed.sweep_group_loop1.body
    by_cases hk : k < alloc.vec.Vec.len order
    · simp only [hk, ↓reduceIte]
      have hk' : k.val < ord.length := by simp [hordd]; scalar_tac
      obtain ⟨hi1, hre⟩ := hrow k.val hk'
      obtain ⟨hm1, hm2, hm3⟩ := hrowAt k.val hk'
      rw [hre] at hm1 hm2 hm3
      step as ⟨i1, hi1e⟩
      rw [hi1e]
      step as ⟨r, hr⟩
      rw [hr]
      step as ⟨row, hrow1⟩
      rw [hrow1]
      step with kd_key_of_rep rows vs rl hrows members.val[order.val[k.val].val].val hm1 as ⟨s, hs⟩
      step with kd_part_rep hs p hm2 as ⟨part, hpart⟩
      have hpart' : ValueRep nodes heap part.val (g (kdRow ms ord k.val)) := by
        rw [hre]; exact hpart
      have hn_k : kdShapeOf (g (kdRow ms ord k.val)) ≠ .never := by rw [hre]; exact hm3
      -- whether the row conflicts with a row before it
      refine spec_bind (Pₘ := fun b => (b = true ↔ ∃ y < k.val,
        PartsConflict (g (kdRow ms ord y)) (g (kdRow ms ord k.val)))) ?_ ?_
      · rcases hlat with ⟨hk0, rfl⟩ | ⟨l, x, rfl, hx, hl, hcov⟩
        · simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro y hy; omega
        · simp only
          obtain ⟨h1, hsv, hsc⟩ := hstart k.val hk'
          step as ⟨i2, hi2⟩
          rw [hi2]
          step with kd_ends_before_spec heap l _ (g (kdRow ms ord x)) xs[order.val[k.val].val]
            (kdSt rl p.val (kdRow ms ord k.val)) nodes hl hsv hsc
            (hrowAt x (by omega)).2.2 as ⟨b, hb⟩
          simp only [decide_eq_true_eq]
          rw [hb]
          constructor
          · intro hn
            exact ⟨x, hx, (kd_sweep_conf H (by omega) hk').mpr hn⟩
          · rintro ⟨y, hy, hc⟩ he
            have := (kd_sweep_conf H (by omega) hk').mp hc
            exact this (hcov y hy _ (hkind k.val hk') he)
      intro before hbefore
      step as ⟨i2, hi2⟩
      -- whether the row conflicts with a row after it
      refine spec_bind (Pₘ := fun b => (b = true ↔ ∃ y, k.val < y ∧ y < ord.length ∧
        PartsConflict (g (kdRow ms ord k.val)) (g (kdRow ms ord y)))) ?_ ?_
      · by_cases hk2 : i2 < alloc.vec.Vec.len order
        · simp only [hk2, ↓reduceIte]
          have hk2' : k.val + 1 < ord.length := by simp [hordd]; scalar_tac
          obtain ⟨h1, hsv, hsc⟩ := hstart (k.val + 1) hk2'
          step as ⟨i4, hi4⟩
          rw [hi4]
          step as ⟨i5, hi5⟩
          have hi2v : i2.val = k.val + 1 := by scalar_tac
          simp only [hi2v] at hi5
          rw [hi5]
          step with kd_ends_before_spec heap part _ (g (kdRow ms ord k.val))
            xs[order.val[k.val + 1].val] (kdSt rl p.val (kdRow ms ord (k.val + 1))) nodes hpart'
            hsv hsc hn_k as ⟨b, hb⟩
          simp only [decide_eq_true_eq]
          rw [hb]
          constructor
          · intro hn
            exact ⟨k.val + 1, by omega, hk2', (kd_sweep_conf H (by omega) hk2').mpr hn⟩
          · rintro ⟨y, hy, hyl, hc⟩ he
            have hn := (kd_sweep_conf H (by omega) hyl).mp hc
            exact hn (kd_endsBefore_mono (hst k.val hk') (by rw [hkind k.val hk', hkind _ hk2'])
              he (kd_sweep_le H (by omega) hyl))
        · simp only [hk2, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff, not_exists,
            not_and]
          intro y hy hyl
          have : ¬ k.val + 1 < ord.length := by simp [hordd]; scalar_tac
          omega
      intro after hafter
      -- the row is marked when it conflicts with a row before or after it
      have hmkl : mk.val.length = rows.val.length := by rw [hset.1, hml]
      have hboth : (before = true ∨ after = true) ↔ ∃ y < ord.length, y ≠ k.val ∧
          PartsConflict (g (kdRow ms ord k.val)) (g (kdRow ms ord y)) := by
        rw [hbefore, hafter]
        constructor
        · rintro (⟨y, hy, hc⟩ | ⟨y, hy, hyl, hc⟩)
          · exact ⟨y, by omega, by omega, kd_pc_symm hc⟩
          · exact ⟨y, hyl, by omega, hc⟩
        · rintro ⟨y, hyl, hne, hc⟩
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨y, h, kd_pc_symm hc⟩
          · exact Or.inr ⟨y, h, hyl, hc⟩
      refine spec_bind (Pₘ := fun mk1 => KdSet mk.val mk1.val (fun i =>
        i = kdRow ms ord k.val ∧ (before = true ∨ after = true))) ?_ ?_
      · have hR : (members.val[order.val[k.val].val]).val < mk.val.length := by omega
        cases before <;> cases after <;>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, or_self, and_false]
        · exact kd_set_refl _ (fun _ h => h)
        all_goals
          step with Slice.update_spec mk _ true hR as ⟨mk1, hmk1⟩
          rw [hmk1, Slice.set_val_eq]
          refine kd_set_congr (kd_set_mark hR) (fun i => ⟨fun h => by
            first | exact h.trans hre.symm | exact ⟨h.trans hre.symm, by simp⟩,
            fun h => by first | exact h.trans hre | exact h.1.trans hre⟩)
      intro mk1 hmk1
      -- the latest end
      refine spec_bind (Pₘ := fun nl => ∃ x' < k.val + 1,
        ValueRep nodes heap nl.val (g (kdRow ms ord x')) ∧
        ∀ y < k.val + 1, KdCovers K (kdShapeOf (g (kdRow ms ord x')))
          (kdShapeOf (g (kdRow ms ord y)))) ?_ ?_
      · rcases hlat with ⟨hk0, rfl⟩ | ⟨l, x, rfl, hx, hl, hcov⟩
        · simp only [spec_ok]
          refine ⟨k.val, by omega, hpart', fun y hy => ?_⟩
          obtain rfl : y = k.val := by omega
          exact kd_covers_refl _ _
        · simp only
          step with kd_end_of_spec heap part _ nodes hpart' hn_k as ⟨i5, w, e, hw, hwe, hee⟩
          step with kd_ends_before_spec heap l i5 (g (kdRow ms ord x)) w e nodes hl hw hwe
            (hrowAt x (by omega)).2.2 as ⟨b, hb⟩
          have hcv := kd_covers_of_end (hst x (by omega)) (hkind x (by omega)) (hst k.val hk')
            (hkind k.val hk') hee
          by_cases hbt : b = true
          · simp only [hbt, ↓reduceIte, spec_ok]
            have hc := hcv.1 (hb.mp hbt)
            refine ⟨k.val, by omega, hpart', fun y hy => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
            · exact kd_covers_trans hc (hcov y hy)
            · exact kd_covers_refl _ _
          · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
            have hc := hcv.2 (fun h => hbt (hb.mpr h))
            refine ⟨x, by omega, hl, fun y hy => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
            · exact hcov y hy
            · exact hc
      intro nl ⟨x', hx', hnl, hcov'⟩
      simp only [spec_ok]
      have hi2v : i2.val = k.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, Or.inr ⟨nl, x', rfl, by omega, hnl, by rw [hi2v]; exact hcov'⟩,
        by omega⟩
      rw [hi2v]
      refine kd_set_congr (kd_set_trans hset hmk1) (fun i => ?_)
      unfold kdSwept
      constructor
      · rintro (⟨x, hx, rfl, hy⟩ | ⟨rfl, hc⟩)
        · exact ⟨x, by omega, rfl, hy⟩
        · obtain ⟨y, hyl, hne, hc⟩ := hboth.mp hc
          exact ⟨k.val, by omega, rfl, y, hyl, hne, hc⟩
      · rintro ⟨x, hx, rfl, hy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
        · exact Or.inl ⟨x, hx, rfl, hy⟩
        · exact Or.inr ⟨rfl, hboth.mpr hy⟩
    · simp only [hk, ↓reduceIte, spec_ok]
      have hkn' : k.val = ord.length := by
        have : ¬ k.val < order.val.length := by simpa using hk
        simp [hordd] at hkn ⊢; omega
      refine kd_set_congr hset (fun i => ?_)
      rw [hkn']
      unfold kdSwept
      constructor
      · rintro ⟨x, hx, rfl, y, hy, hne, hc⟩
        exact ⟨kd_row_mem H hx, _, kd_row_mem H hy, fun he => hne (kd_row_inj H hy hx he), hc⟩
      · rintro ⟨hi, j, hj, hne, hc⟩
        obtain ⟨x, hx, rfl⟩ := kd_row_onto H (by omega) hi
        obtain ⟨y, hy, rfl⟩ := kd_row_onto H (by omega) hj
        exact ⟨x, hx, rfl, y, hy, fun he => hne (by rw [he]), hc⟩
  · refine ⟨by simp, kd_set_refl _ (fun i => ?_), Or.inl ⟨rfl, rfl⟩⟩
    rintro ⟨x, hx, -⟩
    simp at hx

/-- `sweep_group`: each member whose part at `p` conflicts with the part of another member is
marked; the parts are of one kind. -/
theorem kd_sweep_group_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (p : Usize) (K : Nat)
    (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val)
    (hkind : ∀ m ∈ members.val, scKind (kdSt rl p.val m.val) = K)
    (hnd : (members.val.map (·.val)).Nodup)
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length) :
    eval.keyed.sweep_group heap rows vs members p marked ⦃ r =>
      KdSet marked.val r.val (fun i => i ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ i ∧
          PartsConflict (kdPart rl p.val i) (kdPart rl p.val j)) ⦄ := by
  unfold eval.keyed.sweep_group
  step with kd_sweep_starts_spec heap rows vs rl hrows members p hms as ⟨starts, xs, hxs, hxl, hxv⟩
  have hxv' : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
      scOf xs[j] = some (kdSt rl p.val members.val[j].val) := by
    intro j hj hj'
    rw [hxv j hj hj', kd_start_st (hms _ (List.getElem_mem hj')).2.2]
  have hone : Merge.OneKind xs := by
    refine ⟨K, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [kd_kindOf_eq, hxv' j hj (by omega)]
    simp [hkind _ (List.getElem_mem (by omega : j < members.val.length))]
  have hvs : ValuesRep nodes heap (alloc.vec.Vec.deref starts) xs := by
    unfold ValuesRep; simpa [alloc.vec.Vec.deref] using hxs
  step with Merge.sorted_positions_oneKind_spec heap nodes false _ xs hvs hone as
    ⟨order, hperm, hsorted⟩
  have hol : order.val.length = members.val.length := by
    have := hperm.length_eq; simp at this; omega
  have hlen' : (order.val.map (·.val)).length = xs.length := by simp; omega
  apply kd_sweep_loop_spec heap rows vs rl hrows members p starts order xs K hms hxs hxl
    hxv' _ hol marked hml
  refine ⟨hperm.nodup_iff.mpr List.nodup_range, fun i hi => ?_, hnd, fun x y hxy hy => ?_,
    fun m hm => ?_⟩
  · have := List.mem_range.mp (hperm.subset hi)
    simp; omega
  · have hx : x < (order.val.map (·.val)).length := by omega
    have hsb := List.pairwise_iff_getElem.mp hsorted x y hx hy hxy
    have hna := hsb.1
    have hox : (order.val.map (·.val))[x] < xs.length :=
      List.mem_range.mp (hperm.subset (List.getElem_mem hx))
    have hoy : (order.val.map (·.val))[y] < xs.length :=
      List.mem_range.mp (hperm.subset (List.getElem_mem hy))
    simp only [Merge.notAfter, Merge.goesAfter, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      Merge.keyAt_eq hox, Merge.keyAt_eq hoy] at hna
    have h1 := hxv' _ hox (by omega)
    have h2 := hxv' _ hoy (by omega)
    unfold opCmp at hna
    rw [h1, h2] at hna
    have hrx : kdRow (members.val.map (·.val)) (order.val.map (·.val)) x =
        members.val[(order.val.map (·.val))[x]].val := by
      have h3 : (order.val[x]'(by simpa using hx)).val < members.val.length := by
        have := hox; simp at this; omega
      simp [kdRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
        List.getElem?_eq_getElem h3]
    have hry : kdRow (members.val.map (·.val)) (order.val.map (·.val)) y =
        members.val[(order.val.map (·.val))[y]].val := by
      have h3 : (order.val[y]'(by simpa using hy)).val < members.val.length := by
        have := hoy; simp at this; omega
      simp [kdRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        List.getElem?_eq_getElem h3]
    rw [hrx, hry]
    simpa using hna
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact ⟨kd_start_st (hms u hu).2.2, hkind u hu⟩

end Lemma.Proofs
