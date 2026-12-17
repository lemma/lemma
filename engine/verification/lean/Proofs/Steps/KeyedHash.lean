module
public import Proofs.Heap.ExactOrder
public import Proofs.Steps.KeyedShape
public import Proofs.Heap.Same
public import Proofs.Math.LinkExact

/-! The hash of the scalars of a key (`mix_scalar` of `engine/src/core/eval/orders.rs`, `hash_points` of
`engine/src/core/eval/keyed.rs`): values with one scalar mix alike, so keys with equal scalars at the places
that are no range have one hash. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-- The draft of a number of a cell, from its representation. -/
def KdDraftOf (r : math.rationals.Rational) : eval.heap.NumberDraft → Prop
  | .Small s => r = .Small s
  | .Large neg a b => ∃ p : math.rationals.Parts, r = .Large p ∧ neg = p.negative ∧
      a.val = p.numerator.limbs.val ∧ b.val = p.denominator.limbs.val

theorem kd_draftOf_unique {r : math.rationals.Rational} {a b : eval.heap.NumberDraft}
    (ha : KdDraftOf r a) (hb : KdDraftOf r b) : a = b := by
  cases a with
  | Small s =>
    cases b with
    | Small t => simp only [KdDraftOf] at ha hb; rw [ha] at hb; cases hb; rfl
    | Large _ _ _ => obtain ⟨p, hp, -⟩ := hb; rw [ha] at hp; cases hp
  | Large n a1 a2 =>
    cases b with
    | Small t => obtain ⟨p, hp, -⟩ := ha; simp only [KdDraftOf] at hb; rw [hb] at hp; cases hp
    | Large m b1 b2 =>
      obtain ⟨p, hp, h1, h2, h3⟩ := ha
      obtain ⟨p', hp', h1', h2', h3'⟩ := hb
      rw [hp] at hp'
      cases hp'
      rw [h1, h1', Slice.ext a1 b1 (by rw [h2, h2']), Slice.ext a2 b2 (by rw [h3, h3'])]

theorem kd_number_view_spec (heap : eval.heap.Heap) {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) :
    eval.heap.number_view heap x ⦃ nd => KdDraftOf r nd ⦄ := by
  cases x with
  | Small s =>
    simp only [NumberRep] at h
    simp [eval.heap.number_view, KdDraftOf, h]
  | Large neg s n =>
    obtain ⟨p, rfl, hneg, ⟨c, hc, hcl⟩, hn, hnum, hden⟩ := h
    unfold eval.heap.number_view
    have hmax : c.val.length ≤ Usize.max := c.slice.property
    step with range_of_deref_spec heap.words { s with len := n } ⟨c, hc, by simp; omega⟩
      as ⟨s2, hs2⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with range_of_deref_spec heap.words { s with start := i, len := i1 }
      ⟨c, hc, by simp; omega⟩ as ⟨s4, hs4⟩
    refine ⟨p, rfl, hneg.symm, ?_, ?_⟩
    · rw [hs2, hnum]
      simp only [spanOf, hc, List.take_take]
      congr 1
      omega
    · rw [hs4, hden]
      simp only [spanOf, hc, hi, hi1, List.drop_take, List.drop_drop]

theorem kd_numeric_key {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {i : Usize} {v : Value} {x : ℝ} (hv : ValueRep nodes heap i.val v)
    (hk : (scOf v).map scalarKey = some (.number x)) :
    ExactHeap.Numeric nodes heap i x := by
  cases hv with
  | num h rep valid eq =>
    simp [scOf, view, scalarKey] at hk
    rw [← hk, ← eq]
    exact .rational valid rep (.inl h)
  | @amt _ _ _ m _ n h rep valid eq hm =>
    cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> simp [scOf, view, scalarKey] at hk
    rw [← hk, ← eq]
    exact .rational valid rep (.inr ⟨_, h⟩)
  | @radical _ _ _ _ a _ h _ hd c k r =>
    simp [scOf, view, scalarKey] at hk
    rw [← hk]
    exact .single (q := a) h ⟨c,k,r,hd⟩
  | @pair _ _ _ _ _ a _ h _ hd he c k r z t u =>
    simp [scOf, view, scalarKey] at hk
    rw [← hk]
    exact .pair (q := a) h ⟨c,k,r,hd⟩ z t u he
  | _ => simp [scOf, view, scalarKey] at hk

/-- Values with one scalar mix alike. -/
theorem kd_mix_scalar_congr (heap : eval.heap.Heap) (h : Usize) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) (hs : (scOf x).map scalarKey = (scOf y).map scalarKey) (hsome : (scOf x).isSome) :
    eval.orders.mix_scalar heap h a = eval.orders.mix_scalar heap h b := by
  by_cases hn : ∃ q, (scOf x).map scalarKey = some (.number q)
  · obtain ⟨q,hq⟩ := hn
    exact ((kd_numeric_key hx hq).mix h).congr ((kd_numeric_key hy (hs.symm.trans hq)).mix h)
  have hy' : ¬ ∃ q, (scOf y).map scalarKey = some (.number q) := hs ▸ hn
  have hnum : ∀ (xa xb : eval.heap.Number) (ra rb : math.rationals.Rational),
      NumberRep heap xa ra → NumberRep heap xb rb → Rational.Valid ra → Rational.Valid rb →
      Rational.toQ ra = Rational.toQ rb → eval.heap.number_view heap xa = eval.heap.number_view heap xb := by
    intro xa xb ra rb ha hb va vb hq
    have hr := Rational.Valid.unique va vb hq
    subst hr
    obtain ⟨n1, e1, d1⟩ := spec_imp_exists (kd_number_view_spec heap ha)
    obtain ⟨n2, e2, d2⟩ := spec_imp_exists (kd_number_view_spec heap hb)
    rw [e1, e2, kd_draftOf_unique d1 d2]
  unfold eval.orders.mix_scalar
  cases hx with
  | radical | pair => exact (hn ⟨_, rfl⟩).elim
  | bool h1 =>
    cases hy with
    | radical | pair => exact (hy' ⟨_, rfl⟩).elim
    | bool h2 =>
      simp [scOf, view, scalarKey] at hs
      subst hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
    | num _ _ _ _ | text _ _ _ => simp [scOf, view, scalarKey] at hs
    | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
      cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> simp [scOf, view, scalarKey] at hs
    | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view, scalarKey] at hs
  | num h1 r1 v1 q1 =>
    cases hy with
    | radical | pair => exact (hy' ⟨_, rfl⟩).elim
    | num h2 r2 v2 q2 =>
      simp [scOf, view, scalarKey] at hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
      simp only [bind_ok]
      rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
    | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
      cases m <;> cases n <;> simp only [CellMeasRep] at hm <;>
        simp [scOf, view, scalarKey] at hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
      simp only [bind_ok]
      rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
    | bool _ | text _ _ _ => simp [scOf, view, scalarKey] at hs
    | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view, scalarKey] at hs
  | @amt _ x1 rr1 m1 q1' n1 h1 r1 v1 q1 hm1 =>
    cases m1 <;> cases n1 <;> simp only [CellMeasRep] at hm1
    · -- a ratio
      cases hy with
      | radical | pair => exact (hy' ⟨_, rfl⟩).elim
      | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
        cases m <;> cases n <;> simp only [CellMeasRep] at hm <;>
          simp [scOf, view, scalarKey] at hs
        rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
        simp only [bind_ok]
        rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
      | num _ _ _ _ | bool _ | text _ _ _ => simp [scOf, view, scalarKey] at hs
      | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view, scalarKey] at hs
    · -- a dimension
      cases hy with
      | radical | pair => exact (hy' ⟨_, rfl⟩).elim
      | num h2 r2 v2 q2 =>
        simp [scOf, view, scalarKey] at hs
        rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
        simp only [bind_ok]
        rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
      | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
        cases m <;> cases n <;> simp only [CellMeasRep] at hm <;>
          simp [scOf, view, scalarKey] at hs
        rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
        simp only [bind_ok]
        rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
      | bool _ | text _ _ _ => simp [scOf, view, scalarKey] at hs
      | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view, scalarKey] at hs
  | text h1 s1 p1 =>
    cases hy with
    | radical | pair => exact (hy' ⟨_, rfl⟩).elim
    | text h2 s2 p2 =>
      simp [scOf, view, scalarKey] at hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
      simp only [bind_ok]
      obtain ⟨w1, e1, d1⟩ := spec_imp_exists (words_of_spec heap _ s1)
      obtain ⟨w2, e2, d2⟩ := spec_imp_exists (words_of_spec heap _ s2)
      rw [e1, e2]
      have : w1 = w2 := by
        apply Slice.ext
        rw [d1, d2]
        rw [hs, ← p2] at p1
        exact List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) p1
      rw [this]
    | bool _ | num _ _ _ _ => simp [scOf, view, scalarKey] at hs
    | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
      cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> simp [scOf, view, scalarKey] at hs
    | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view, scalarKey] at hs
  | range h1 _ _ | list h1 _ _ | inst h1 _ | keyed h1 _ _ _ => simp [scOf, view] at hsome

/-- `mix_scalar` mixes every value. -/
theorem kd_mix_scalar_spec (heap : eval.heap.Heap) (h a : Usize) (x : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x) :
    eval.orders.mix_scalar heap h a ⦃ _ => True ⦄ := by
  by_cases hn : ∃ q, (scOf x).map scalarKey = some (.number q)
  · obtain ⟨q,hq⟩ := hn
    obtain ⟨k,eq⟩ := ((kd_numeric_key hx hq).mix h).total
    rw [eq]
    simp
  unfold eval.orders.mix_scalar
  cases hx with
  | radical | pair => exact (hn ⟨_, rfl⟩).elim
  | bool h1 => rw [kd_index_cell _ _ h1]; simp only [bind_ok]; step*
  | num h1 r1 v1 q1 =>
    rw [kd_index_cell _ _ h1]; simp only [bind_ok]
    step*
    step with kd_number_view_spec heap r1 as ⟨nd, hnd⟩
    step*
  | @amt _ x1 rr1 m1 q1' n1 h1 r1 v1 q1 hm1 =>
    rw [kd_index_cell _ _ h1]; simp only [bind_ok]
    cases m1 with
    | Ratio =>
      simp only
      step*
      step with kd_number_view_spec heap r1 as ⟨nd, hnd⟩
      step*
    | Dimension _ =>
      simp only
      step*
      step with kd_number_view_spec heap r1 as ⟨nd, hnd⟩
      step*
  | text h1 s1 p1 =>
    rw [kd_index_cell _ _ h1]; simp only [bind_ok]
    step*
    step with words_of_spec heap _ s1 as ⟨w, hw⟩
    step*
  | range h1 _ _ | list h1 _ _ | inst h1 _ | keyed h1 _ _ _ =>
    rw [kd_index_cell _ _ h1]; simp only [bind_ok]; step*

/-! ## The places of the ranges -/

theorem kd_places_succ (P : Nat → Bool) (k : Nat) :
    (List.range (k + 1)).filter P = (List.range k).filter P ++ (if P k then [k] else []) := by
  rw [List.range_succ, List.filter_append]
  cases h : P k <;> simp [h]

/-- The place after the places before `k` is `k` exactly when `k` is a place. -/
theorem kd_places_at (P : Nat → Bool) {n k : Nat} (hk : k < n) :
    ((List.range n).filter P)[((List.range k).filter P).length]? = some k ↔ P k = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = (k + 1) + m := ⟨n - k - 1, by omega⟩
  rw [List.range_add, List.filter_append, kd_places_succ, List.append_assoc,
    List.getElem?_append_right (le_refl _), Nat.sub_self]
  cases hP : P k
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, iff_false]
    intro h
    have hm := List.mem_of_getElem? h
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hm
    omega
  · simp

theorem kd_places_get {rs : List Usize} {P : Nat → Bool} {n : Nat}
    (hr : rs.map (·.val) = (List.range n).filter P) (i : Nat) (hi : i < rs.length) :
    ∃ hi' : i < ((List.range n).filter P).length, rs[i].val = ((List.range n).filter P)[i] := by
  have hl : rs.length = ((List.range n).filter P).length := by rw [← hr, List.length_map]
  refine ⟨by omega, ?_⟩
  have := congrArg (·[i]?) hr
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by omega : i < ((List.range n).filter P).length),
    Option.map_some, Option.some.injEq] at this
  exact this

/-- The step of the places in `hash_points` and `same_points`: with `r` the number of places
before `k`, the place `r` is `k` exactly when `k` is a place. -/
theorem kd_places_step {rs : List Usize} {P : Nat → Bool} {n k : Nat} (hk : k < n)
    (r : Nat) (hrk : r = ((List.range k).filter P).length)
    (hr : rs.map (·.val) = (List.range n).filter P) :
    (∀ hr' : r < rs.length, (rs[r].val = k ↔ P k = true)) ∧ (¬ r < rs.length → P k = false) := by
  have hat := kd_places_at P hk
  have hl : rs.length = ((List.range n).filter P).length := by rw [← hr, List.length_map]
  refine ⟨fun hr' => ?_, fun hr' => ?_⟩
  · obtain ⟨hi', he⟩ := kd_places_get hr r hr'
    subst hrk
    rw [he, ← hat, List.getElem?_eq_getElem hi', Option.some.injEq]
  · cases hp : P k
    · rfl
    · have := hat.mpr hp
      have hl' := (List.getElem?_eq_some_iff.mp this).1
      omega

/-- The ids of a key at the places that are no range places. -/
def kdPts (P : Nat → Bool) (key : List Usize) (n : Nat) : List Usize :=
  ((List.range n).filter (fun k => !P k)).map (fun k => key.getD k 0#usize)

theorem kd_pts_succ (P : Nat → Bool) (key : List Usize) (k : Nat) :
    kdPts P key (k + 1) = kdPts P key k ++ (if P k then [] else [key.getD k 0#usize]) := by
  unfold kdPts
  rw [kd_places_succ]
  cases P k <;> simp

/-- The hash of a key at the places that are no range places, as `hash_points` makes it. -/
def kdHash (heap : eval.heap.Heap) (P : Nat → Bool) (key : Slice Usize) : Result Usize := do
  let h0 ← eval.heap.mix 2166136261#usize (Slice.len key)
  (kdPts P key.val key.val.length).foldlM (eval.orders.mix_scalar heap) h0

theorem hash_points_by (heap : eval.heap.Heap) (key ranges : Slice Usize) (P : Nat → Bool)
    (R : Nat → Value → Prop)
    (mix : ∀ (h i : Usize) (x : Value), R i.val x →
      eval.orders.mix_scalar heap h i ⦃ _ => True ⦄) (xs : List Value)
    (hk : List.Forall₂ R (key.val.map (·.val)) xs)
    (hr : ranges.val.map (·.val) = (List.range key.val.length).filter P) :
    eval.keyed.hash_points heap key ranges ⦃ h => kdHash heap P key = ok h ⦄ := by
  unfold eval.keyed.hash_points eval.keyed.hash_points_loop
  have hmax := key.property
  have hh0 : eval.heap.mix 2166136261#usize (Slice.len key) =
      ok (core.num.Usize.wrapping_mul (2166136261#usize ^^^ Slice.len key) eval.heap.PRIME) := by
    simp [eval.heap.mix, lift]
  simp only
  rw [hh0, bind_ok]
  generalize core.num.Usize.wrapping_mul (2166136261#usize ^^^ Slice.len key) eval.heap.PRIME = h0
    at hh0 ⊢
  apply loop.spec_decr_nat (measure := fun (s : Usize × Usize × Usize) => key.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ key.val.length ∧
      s.2.1.val = ((List.range s.2.2.val).filter P).length ∧
      (kdPts P key.val s.2.2.val).foldlM (eval.orders.mix_scalar heap) h0 = ok s.1)
  · rintro ⟨h, r, k⟩ ⟨hkn, hrk, hfold⟩
    unfold eval.keyed.hash_points_loop.body
    simp only
    by_cases hlt : k < Slice.len key
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < key.val.length := by scalar_tac
      obtain ⟨hin, hout⟩ := kd_places_step hlt' r.val hrk hr
      have hcount := kd_places_succ P k.val
      have hpt : ∀ (hP : P k.val = false) (h2 : Usize), eval.orders.mix_scalar heap h
          (key.val[k.val]) = ok h2 →
          (kdPts P key.val (k.val + 1)).foldlM (eval.orders.mix_scalar heap) h0 = ok h2 := by
        intro hP h2 he
        rw [kd_pts_succ, hP, List.foldlM_append, hfold]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', he]
      have hmx : ∀ hh, eval.orders.mix_scalar heap hh (key.val[k.val]) ⦃ _ => True ⦄ := by
        intro hh
        obtain ⟨hj2, hv⟩ := kd_forall₂_getElem hk (j := k.val) (by simp; omega)
        exact mix hh _ _ (by simpa using hv)
      by_cases hrr : r < Slice.len ranges
      · simp only [hrr, ↓reduceIte]
        have hrr' : r.val < ranges.val.length := by scalar_tac
        have hin' := hin hrr'
        step as ⟨x, hx⟩
        by_cases hxk : x = k
        · simp only [hxk, ↓reduceIte]
          have hP : P k.val = true := hin'.mp (by rw [← hx, hxk])
          step as ⟨r2, hr2⟩
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hk1, hcount, hP]; simp [hr2, hrk]
          · rw [hk1, kd_pts_succ, hP]; simpa using hfold
        · simp only [hxk, ↓reduceIte]
          have hP : P k.val = false := by
            cases hp : P k.val
            · rfl
            · exfalso; apply hxk
              exact UScalar.eq_of_val_eq (by rw [hx]; exact hin'.mpr hp)
          step as ⟨i3, hi3⟩
          obtain ⟨h2, hmix2, -⟩ := spec_imp_exists (hmx h)
          rw [hi3, hmix2, bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hk1, hcount, hP]; simp [hrk]
          · rw [hk1]; exact hpt hP h2 hmix2
      · simp only [hrr, ↓reduceIte]
        have hP : P k.val = false := hout (by scalar_tac)
        step as ⟨i3, hi3⟩
        obtain ⟨h2, hmix2, -⟩ := spec_imp_exists (hmx h)
        rw [hi3, hmix2, bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hk1, hcount, hP]; simp [hrk]
        · rw [hk1]; exact hpt hP h2 hmix2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hk' : k.val = key.val.length := by scalar_tac
      unfold kdHash
      rw [hh0, bind_ok, ← hk']
      exact hfold
  · simp [kdPts]; rfl

theorem kd_hash_points_spec (heap : eval.heap.Heap) (key ranges : Slice Usize) (P : Nat → Bool)
    (nodes : List ir.program.Node) (xs : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) xs)
    (hr : ranges.val.map (·.val) = (List.range key.val.length).filter P) :
    eval.keyed.hash_points heap key ranges ⦃ h => kdHash heap P key = ok h ⦄ := by
  exact hash_points_by heap key ranges P (ValueRep nodes heap)
    (fun h i x => kd_mix_scalar_spec heap h i x nodes) xs hk hr

/-! ## Keys with the same values at the places that are no range places -/

/-- Two keys have one length, and at every place that is no range place both have one scalar. -/
def KdSamePts (P : Nat → Bool) (xa xb : List Value) : Prop :=
  xa.length = xb.length ∧ ∀ (k : Nat) (ha : k < xa.length) (hb : k < xb.length), P k = false →
    ∃ s, (scOf xa[k]).map scalarKey = some s ∧ (scOf xb[k]).map scalarKey = some s

theorem kd_opCmp_eq_iff {x y : Value} :
    opCmp x y = some .eq ↔ ∃ s, (scOf x).map scalarKey = some s ∧ (scOf y).map scalarKey = some s := by
  unfold opCmp
  cases scOf x <;> cases scOf y <;> simp [kd_sc_cmp_eq]
  exact eq_comm

/-- An order is `Equal`. -/
def kdIsEq : Option math.orders.Order → Bool
  | some .Equal => true
  | _ => false

theorem kd_eq_match (o : Option math.orders.Order) :
    (match o with
      | none => ok false
      | some o1 =>
        match o1 with
        | math.orders.Order.Less => ok false
        | math.orders.Order.Equal => ok true
        | math.orders.Order.Greater => ok false : Result Bool) =
      ok (kdIsEq o) := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> rfl

theorem kd_eqb_iff {o : Option math.orders.Order} {o' : Option Ordering} (h : KdOptOrd o o') :
    kdIsEq o = true ↔ o' = some .eq := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> rcases o' with _ | ⟨_ | _ | _⟩ <;>
    simp_all [KdOptOrd, OrderingRep, kdIsEq]

theorem kd_same_close {A B : Prop} {b : Bool} {m n : Nat}
    (h : ((b = true ↔ A) ∧ (b = true → B)) ∧ (if b = true then m else 0) < n) :
    (b = true ↔ A) ∧ (b = true → B) ∧ (if b = true then m else 0) < n :=
  ⟨h.1.1, h.1.2, h.2⟩

theorem same_points_by (heap : eval.heap.Heap) (a b ranges : Slice Usize) (P : Nat → Bool)
    (R : Nat → Value → Prop)
    (cmp : ∀ (a b : Usize) (x y : Value), R a.val x → R b.val y →
      eval.orders.op_cmp heap a b ⦃ o => KdOptOrd o (opCmp x y) ⦄) (xa xb : List Value)
    (ha : List.Forall₂ R (a.val.map (·.val)) xa)
    (hb : List.Forall₂ R (b.val.map (·.val)) xb)
    (hr : ranges.val.map (·.val) = (List.range b.val.length).filter P) :
    eval.keyed.same_points heap a b ranges ⦃ r => (r = true ↔ KdSamePts P xa xb) ⦄ := by
  have hla : xa.length = a.val.length := by simpa using ha.length_eq.symm
  have hlb : xb.length = b.val.length := by simpa using hb.length_eq.symm
  unfold eval.keyed.same_points eval.keyed.same_points_loop
  have hmax := a.property
  -- the places checked so far
  let Upto : Nat → Prop := fun k => ∀ j (hj : j < k) (ha : j < xa.length) (hb : j < xb.length),
    P j = false → ∃ s, (scOf xa[j]).map scalarKey = some s ∧ (scOf xb[j]).map scalarKey = some s
  have hsub : ∀ k, KdSamePts P xa xb → xa.length = xb.length ∧ Upto k := by
    rintro k ⟨hl, hall⟩
    exact ⟨hl, fun j _ ha hb hp => hall j ha hb hp⟩
  apply loop.spec_decr_nat (measure := fun (s : Bool × Usize × Usize) =>
      if s.1 then a.val.length - s.2.2.val else 0)
    (inv := fun s => (s.1 = true ↔ xa.length = xb.length ∧ Upto s.2.2.val) ∧
      (s.1 = true → s.2.2.val ≤ a.val.length ∧
        s.2.1.val = ((List.range s.2.2.val).filter P).length))
  · rintro ⟨same, r, k⟩ ⟨hiff, hst⟩
    unfold eval.keyed.same_points_loop.body
    simp only at hiff hst ⊢
    cases same with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; cases h
      · intro h; exact absurd (hiff.mpr (hsub k.val h)) (by simp)
    | true =>
      obtain ⟨hkn, hrk⟩ := hst rfl
      obtain ⟨hl, hup⟩ := hiff.mp rfl
      simp only [↓reduceIte]
      by_cases hlt : k < Slice.len a
      · simp only [hlt, ↓reduceIte]
        have hlt' : k.val < a.val.length := by scalar_tac
        have hkb : k.val < b.val.length := by omega
        obtain ⟨hin, hout⟩ := kd_places_step hkb r.val hrk hr
        have hcount := kd_places_succ P k.val
        obtain ⟨hja, hva⟩ := kd_forall₂_getElem ha (j := k.val) (by simp; omega)
        obtain ⟨hjb, hvb⟩ := kd_forall₂_getElem hb (j := k.val) (by simp; omega)
        have hva' : R a.val[k.val].val xa[k.val] := by simpa using hva
        have hvb' : R b.val[k.val].val xb[k.val] := by simpa using hvb
        -- the comparison at the place `k`, when it is no range place
        have hcmp : ∀ (b1 : Bool), (b1 = true ↔ opCmp xa[k.val] xb[k.val] = some .eq) →
            P k.val = false → ∀ k1 : Usize, k1.val = k.val + 1 →
            ((b1 = true ↔ xa.length = xb.length ∧ Upto k1.val) ∧
              (b1 = true → k1.val ≤ a.val.length ∧
                r.val = ((List.range k1.val).filter P).length)) ∧
              (if b1 then a.val.length - k1.val else 0) < a.val.length - k.val := by
          intro b1 hb1 hP k1 hk1
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hb1, kd_opCmp_eq_iff]
            constructor
            · intro he
              refine ⟨hl, fun j hj ha' hb' hpj => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1 ▸ hj) with hj | rfl
              · exact hup j hj ha' hb' hpj
              · exact he
            · rintro ⟨-, hall⟩
              exact hall k.val (by omega) (by omega) (by omega) hP
          · intro _
            refine ⟨by omega, ?_⟩
            rw [hk1, hcount, hP, hrk]; simp
          · split <;> omega
        have hcmpStep : ∀ (i3 i4 : Usize), i3 = a.val[k.val] → i4 = b.val[k.val] →
            eval.orders.op_cmp heap i3 i4 ⦃ o => (kdIsEq o = true ↔
              opCmp xa[k.val] xb[k.val] = some .eq) ⦄ := by
          intro i3 i4 hi3 hi4
          apply spec_mono (cmp i3 i4 xa[k.val] xb[k.val]
            (by rw [hi3]; exact hva') (by rw [hi4]; exact hvb'))
          intro o ho
          exact kd_eqb_iff ho
        by_cases hrr : r < Slice.len ranges
        · simp only [hrr, ↓reduceIte]
          have hrr' : r.val < ranges.val.length := by scalar_tac
          have hin' := hin hrr'
          step as ⟨x, hx⟩
          by_cases hxk : x = k
          · simp only [hxk, ↓reduceIte]
            have hP : P k.val = true := hin'.mp (by rw [← hx, hxk])
            step as ⟨r2, hr2⟩
            step as ⟨k1, hk1⟩
            refine ⟨?_, fun _ => ⟨by omega, ?_⟩, by simp; omega⟩
            · simp only [true_iff]
              refine ⟨hl, fun j hj ha' hb' hpj => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1 ▸ hj) with hj | rfl
              · exact hup j hj ha' hb' hpj
              · rw [hP] at hpj; cases hpj
            · rw [hk1, hcount, hP]; simp [hr2, hrk]
          · simp only [hxk, ↓reduceIte]
            have hP : P k.val = false := by
              cases hp : P k.val
              · rfl
              · exfalso; apply hxk
                exact UScalar.eq_of_val_eq (by rw [hx]; exact hin'.mpr hp)
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            step with hcmpStep i3 i4 hi3 hi4 as ⟨o, ho⟩
            rcases o with _ | ⟨_ | _ | _⟩ <;> simp only [bind_ok] <;> step as ⟨k1, hk1⟩ <;>
              first
              | exact kd_same_close (hcmp _ ho hP k1 hk1)
              | simpa [kdIsEq] using hcmp _ ho hP k1 hk1
        · simp only [hrr, ↓reduceIte]
          have hP : P k.val = false := hout (by scalar_tac)
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          step with hcmpStep i3 i4 hi3 hi4 as ⟨o, ho⟩
          rcases o with _ | ⟨_ | _ | _⟩ <;> simp only [bind_ok] <;> step as ⟨k1, hk1⟩ <;>
            first
            | exact kd_same_close (hcmp _ ho hP k1 hk1)
            | simpa [kdIsEq] using hcmp _ ho hP k1 hk1
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hk' : k.val = a.val.length := by scalar_tac
        simp only [true_iff]
        exact ⟨hl, fun j ha' hb' hpj => hup j (by omega) ha' hb' hpj⟩
  · simp only
    refine ⟨⟨fun h => ?_, fun ⟨hl, _⟩ => ?_⟩, fun _ => by simp⟩
    · have : a.val.length = b.val.length := by
        have := congrArg UScalar.val (of_decide_eq_true h); simpa using this
      exact ⟨by omega, fun j hj => absurd hj (by simp)⟩
    · simp only [decide_eq_true_eq]
      scalar_tac

theorem kd_same_points_spec (heap : eval.heap.Heap) (a b ranges : Slice Usize) (P : Nat → Bool)
    (nodes : List ir.program.Node) (xa xb : List Value)
    (ha : List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) xb)
    (hr : ranges.val.map (·.val) = (List.range b.val.length).filter P) :
    eval.keyed.same_points heap a b ranges ⦃ r => (r = true ↔ KdSamePts P xa xb) ⦄ := by
  exact same_points_by heap a b ranges P (ValueRep nodes heap)
    (fun i j x y => s1_op_cmp_spec heap i j x y nodes) xa xb ha hb hr

theorem kd_foldlM_congr {f : Usize → Usize → Result Usize} :
    ∀ {la lb : List Usize}, List.Forall₂ (fun x y => ∀ h, f h x = f h y) la lb →
      ∀ h0, la.foldlM f h0 = lb.foldlM f h0
  | _, _, .nil, _ => rfl
  | _, _, .cons hxy hr, h0 => by
    simp only [List.foldlM_cons]
    rw [hxy h0]
    congr 1
    funext h1
    exact kd_foldlM_congr hr h1

/-- Keys with the same values at the places that are no range places have one hash. -/
theorem hash_congr_by (heap : eval.heap.Heap) (P : Nat → Bool) (a b : Slice Usize)
    (R : Nat → Value → Prop)
    (mix : ∀ (h a b : Usize) (x y : Value), R a.val x → R b.val y →
      (scOf x).map scalarKey = (scOf y).map scalarKey → (scOf x).isSome →
      eval.orders.mix_scalar heap h a = eval.orders.mix_scalar heap h b) (xa xb : List Value)
    (ha : List.Forall₂ R (a.val.map (·.val)) xa)
    (hb : List.Forall₂ R (b.val.map (·.val)) xb)
    (hs : KdSamePts P xa xb) : kdHash heap P a = kdHash heap P b := by
  have hla : xa.length = a.val.length := by simpa using ha.length_eq.symm
  have hlb : xb.length = b.val.length := by simpa using hb.length_eq.symm
  have hl : a.val.length = b.val.length := by rw [← hla, ← hlb]; exact hs.1
  have hlen : Slice.len a = Slice.len b := by
    apply UScalar.eq_of_val_eq; simp [hl]
  unfold kdHash
  rw [hlen]
  congr 1
  funext h0
  apply kd_foldlM_congr
  unfold kdPts
  rw [hl, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro k hk h
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hkn, hP⟩ := hk
  obtain ⟨hja, hva⟩ := kd_forall₂_getElem ha (j := k) (by simp; omega)
  obtain ⟨hjb, hvb⟩ := kd_forall₂_getElem hb (j := k) (by simp; omega)
  obtain ⟨s, h1, h2⟩ := hs.2 k hja hjb hP
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact mix h _ _ xa[k] xb[k] (by simpa using hva) (by simpa using hvb)
    (by rw [h1, h2]) (by cases hx : scOf xa[k] <;> simp_all)

theorem kd_hash_congr (heap : eval.heap.Heap) (P : Nat → Bool) (a b : Slice Usize)
    (nodes : List ir.program.Node) (xa xb : List Value)
    (ha : List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) xb)
    (hs : KdSamePts P xa xb) : kdHash heap P a = kdHash heap P b := by
  exact hash_congr_by heap P a b (ValueRep nodes heap)
    (fun h i j x y => kd_mix_scalar_congr heap h i j x y nodes) xa xb ha hb hs

/-! ## The places that are a range in some kept key of a length -/

/-- The place `k` of keys of length `len` is marked in the table. -/
def kdMarked (marks : eval.table.KeyTable) (len : Nat) (k : Nat) : Bool :=
  (keyGet marks len k 0).isSome

theorem kd_range_places_spec (marks : eval.table.KeyTable) (hw : WfKeyTable marks) (len : Usize) :
    eval.keyed.range_places marks len ⦃ r =>
      r.val.map (·.val) = (List.range len.val).filter (kdMarked marks len.val) ⦄ := by
  unfold eval.keyed.range_places eval.keyed.range_places_loop
  apply loop.spec_decr_nat (measure := fun (s : alloc.vec.Vec Usize × Usize) => len.val - s.2.val)
    (inv := fun s => s.2.val ≤ len.val ∧
      s.1.val.map (·.val) = (List.range s.2.val).filter (kdMarked marks len.val))
  · rintro ⟨places, k⟩ ⟨hk, hp⟩
    unfold eval.keyed.range_places_loop.body
    simp only at hk hp ⊢
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < len.val := hlt
      have hpl : places.val.length ≤ k.val := by
        have := congrArg List.length hp
        rw [List.length_map] at this
        have := List.length_filter_le (kdMarked marks len.val) (List.range k.val)
        simp at this; omega
      step with Lemma.Link.TableSpec.get_spec marks (len, k, 0#usize) hw as ⟨o, ho⟩
      have hm : kdMarked marks len.val k.val = o.isSome := by
        unfold kdMarked
        rw [← ho, Option.isSome_map]
      by_cases ho' : o.isSome = true
      · simp only [ho', ↓reduceIte]
        step as ⟨p1, hp1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hp1, hk1, kd_places_succ, hm, ho', List.map_append, hp]
        simp
      · simp only [ho', Bool.false_eq_true, ↓reduceIte]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1, kd_places_succ, hm, hp]
        simp [ho']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = len.val := by scalar_tac
      rw [hp, this]
  · simp [alloc.vec.Vec.new]

end Lemma.Proofs
