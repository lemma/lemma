module
public import Proofs.Steps.KeyedShape
public import Proofs.Steps.KeyedStorage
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

/-- Values with one scalar mix alike. -/
theorem kd_mix_scalar_congr (heap : eval.heap.Heap) (h : Usize) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) (hs : scOf x = scOf y) (hsome : (scOf x).isSome) :
    eval.orders.mix_scalar heap h a = eval.orders.mix_scalar heap h b := by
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
  | bool h1 =>
    cases hy with
    | bool h2 =>
      simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.bool.injEq] at hs
      subst hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
    | num _ _ _ _ | text _ _ _ => simp [scOf, view] at hs
    | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
      cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> simp [scOf, view] at hs
    | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view] at hs
  | num h1 r1 v1 q1 =>
    cases hy with
    | num h2 r2 v2 q2 =>
      simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.num.injEq] at hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
      simp only [bind_ok]
      rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
    | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
      cases m <;> cases n <;> simp only [CellMeasRep] at hm <;>
        simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.num.injEq,
          reduceCtorEq] at hs
      rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
      simp only [bind_ok]
      rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
    | bool _ | text _ _ _ => simp [scOf, view] at hs
    | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view] at hs
  | @amt _ x1 rr1 m1 q1' n1 h1 r1 v1 q1 hm1 =>
    cases m1 <;> cases n1 <;> simp only [CellMeasRep] at hm1
    · -- a ratio
      cases hy with
      | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
        cases m <;> cases n <;> simp only [CellMeasRep] at hm <;>
          simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.ratio.injEq,
            reduceCtorEq] at hs
        rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
        simp only [bind_ok]
        rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
      | num _ _ _ _ | bool _ | text _ _ _ => simp [scOf, view] at hs
      | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view] at hs
    · -- a dimension
      cases hy with
      | num h2 r2 v2 q2 =>
        simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.num.injEq] at hs
        rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
        simp only [bind_ok]
        rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
      | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
        cases m <;> cases n <;> simp only [CellMeasRep] at hm <;>
          simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.num.injEq,
            reduceCtorEq] at hs
        rw [kd_index_cell _ _ h1, kd_index_cell _ _ h2]
        simp only [bind_ok]
        rw [hnum _ _ _ _ r1 r2 v1 v2 (by rw [q1, q2, hs])]
      | bool _ | text _ _ _ => simp [scOf, view] at hs
      | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view] at hs
  | text h1 s1 p1 =>
    cases hy with
    | text h2 s2 p2 =>
      simp only [scOf, view, Option.map_some, Option.some.injEq, Sc.text.injEq] at hs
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
    | bool _ | num _ _ _ _ => simp [scOf, view] at hs
    | @amt _ x2 rr m q n h2 r2 v2 q2 hm =>
      cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> simp [scOf, view] at hs
    | range h2 _ _ | list h2 _ _ | inst h2 _ | keyed h2 _ _ _ => simp [scOf, view] at hs
  | range h1 _ _ | list h1 _ _ | inst h1 _ | keyed h1 _ _ _ => simp [scOf, view] at hsome

/-- `mix_scalar` mixes every value. -/
theorem kd_mix_scalar_spec (heap : eval.heap.Heap) (h a : Usize) (x : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x) :
    eval.orders.mix_scalar heap h a ⦃ _ => True ⦄ := by
  unfold eval.orders.mix_scalar
  cases hx with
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

theorem kd_hash_points_spec (heap : eval.heap.Heap) (key ranges : Slice Usize) (P : Nat → Bool)
    (nodes : List ir.program.Node) (xs : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) xs)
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
        exact kd_mix_scalar_spec heap hh _ _ nodes (by simpa using hv)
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

/-! ## Keys with the same values at the places that are no range places -/

/-- Two keys have one length, and at every place that is no range place both have one scalar. -/
def KdSamePts (P : Nat → Bool) (xa xb : List Value) : Prop :=
  xa.length = xb.length ∧ ∀ (k : Nat) (ha : k < xa.length) (hb : k < xb.length), P k = false →
    ∃ s, scOf xa[k] = some s ∧ scOf xb[k] = some s

theorem kd_opCmp_eq_iff {x y : Value} :
    opCmp x y = some .eq ↔ ∃ s, scOf x = some s ∧ scOf y = some s := by
  unfold opCmp
  cases scOf x with
  | none => simp
  | some a =>
    cases scOf y with
    | none => simp
    | some b =>
      change Sc.cmp a b = some .eq ↔ ∃ s, some a = some s ∧ some b = some s
      rw [kd_sc_cmp_eq]
      constructor
      · rintro rfl; exact ⟨a, rfl, rfl⟩
      · rintro ⟨s, h1, h2⟩; cases h1; cases h2; rfl

/-- An order is `Equal`. -/
def kdIsEq : Option math.orders.Order → Bool
  | some .Equal => true
  | _ => false

theorem kd_eqb_iff {o : Option math.orders.Order} {o' : Option Ordering} (h : KdOptOrd o o') :
    kdIsEq o = true ↔ o' = some .eq := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> rcases o' with _ | ⟨_ | _ | _⟩ <;>
    simp_all [KdOptOrd, OrderingRep, kdIsEq]

/-- Equality of the scalar fields that the scan has yet to visit. -/
private def SameFrom (P : Nat → Bool) (xa xb : List Value) (k : Nat) : Prop :=
  ∀ (j : Nat), k ≤ j → ∀ (ha : j < xa.length) (hb : j < xb.length), P j = false →
    ∃ s, scOf xa[j] = some s ∧ scOf xb[j] = some s

private theorem sameFrom_next {P : Nat → Bool} {xa xb : List Value} {k : Nat}
    (ha : k < xa.length) (hb : k < xb.length) :
    SameFrom P xa xb k ↔ (P k = false → opCmp xa[k] xb[k] = some .eq) ∧
      SameFrom P xa xb (k + 1) := by
  rw [kd_opCmp_eq_iff]
  constructor
  · intro h
    exact ⟨h k le_rfl ha hb,fun j after => h j (by omega)⟩
  · rintro ⟨first,rest⟩ j next h1 h2
    rcases Nat.eq_or_lt_of_le next with rfl | lt
    · exact first
    · exact rest j lt h1 h2

private theorem same_points_loop {heap : eval.heap.Heap} {a b ranges : Slice Usize}
    {P : Nat → Bool} {nodes : List ir.program.Node} {xa xb : List Value}
    (ha : List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) xb)
    (hr : ranges.val.map (·.val) = (List.range b.val.length).filter P)
    (same : Bool) (r k : Usize)
    (length : same = true → a.val.length = b.val.length)
    (count : r.val = ((List.range k.val).filter P).length) :
    ∃ value events, ArithmeticCall (fun slot s =>
      eval.keyed.try_same_points_loop slot heap a b ranges s same r k) value events ∧
      (value = true ↔ same = true ∧ SameFrom P xa xb k.val) := by
  have hla : xa.length = a.val.length := by simpa using ha.length_eq.symm
  have hlb : xb.length = b.val.length := by simpa using hb.length_eq.symm
  by_cases go : same = true ∧ k < a.len
  case neg =>
    refine ⟨same,[],ArithmeticCall.pure ?_,?_⟩
    · intro M slot state
      rw [eval.keyed.try_same_points_loop,loop.eq_1]
      dsimp only
      rw [eval.keyed.try_same_points_loop.body]
      cases same with
      | false => simp
      | true =>
        have done : ¬ k < a.len := fun lt => go ⟨rfl,lt⟩
        simp only [done,ite_false,ite_true,bind_ok]
    · refine ⟨fun eq => ⟨eq,?_⟩,And.left⟩
      have done : ¬ k < a.len := fun lt => go ⟨eq,lt⟩
      intro j hj bound
      scalar_tac
  obtain ⟨eq,more⟩ := go
  subst same
  have equal := length rfl
  have ka : k.val < a.val.length := by scalar_tac
  have kb : k.val < b.val.length := by omega
  obtain ⟨h1,left⟩ := kd_forall₂_getElem ha (j := k.val) (by simpa using ka)
  obtain ⟨h2,right⟩ := kd_forall₂_getElem hb (j := k.val) (by simpa using kb)
  rw [List.getElem_map] at left right
  have next := sameFrom_next (P := P) h1 h2
  obtain ⟨hit,miss⟩ := kd_places_step kb r.val count hr
  obtain ⟨j,inc,step⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  have hj : j.val = k.val + 1 := by simpa using step
  by_cases span : P k.val = true
  · have lt : r.val < ranges.val.length := by
      simpa [span] using miss
    have inRange : r < ranges.len := by scalar_tac
    have field : ranges.val[r.val] = k := UScalar.eq_of_val_eq ((hit lt).mpr span)
    have fetch := typ_slice_index ranges r k ((List.getElem?_eq_getElem lt).trans (congrArg some field))
    obtain ⟨r',advance,succ⟩ := spec_imp_exists (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
    have hr' : r'.val = ((List.range j.val).filter P).length := by
      simp [hj,kd_places_succ,span,← count,succ]
    obtain ⟨value,events,call,meaning⟩ := same_points_loop ha hb hr true r' j length hr'
    refine ⟨value,events,?_,?_⟩
    · have skip : (fun {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M) =>
          eval.keyed.try_same_points_loop slot heap a b ranges s true r k) =
        (fun {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M) =>
          eval.keyed.try_same_points_loop slot heap a b ranges s true r' j) := by
        funext M slot s
        rw [eval.keyed.try_same_points_loop,loop.eq_1]
        dsimp only
        rw [eval.keyed.try_same_points_loop.body]
        simp only [more,inRange,fetch,advance,inc,ite_true,bind_ok]
        rfl
      rw [skip]
      exact call
    · simpa [next,hj,span] using meaning
  have point : P k.val = false := by simpa using span
  have noField : ∀ lt : r.val < ranges.val.length, ranges.val[r.val] ≠ k := by
    intro lt eq
    exact span ((hit lt).mp (congrArg UScalar.val eq))
  have fetchA := typ_slice_index a k _ (List.getElem?_eq_getElem ka)
  have fetchB := typ_slice_index b k _ (List.getElem?_eq_getElem kb)
  obtain ⟨o,_,cmp,order⟩ := s1_op_cmp_checked heap a.val[k.val] b.val[k.val]
    xa[k.val] xb[k.val] nodes left right
  have hr' : r.val = ((List.range j.val).filter P).length := by
    simp [hj,kd_places_succ,point,count]
  obtain ⟨value,events,call,meaning⟩ :=
    same_points_loop ha hb hr (kdIsEq o) r j (fun _ => equal) hr'
  refine ⟨value,_,cmp.next call ?_ ?_,?_⟩
  · intro M slot state t grant
    rw [eval.keyed.try_same_points_loop,loop.eq_1]
    dsimp only
    rw [eval.keyed.try_same_points_loop.body]
    by_cases inRange : r < ranges.len
    case' pos =>
      have lt : r.val < ranges.val.length := by scalar_tac
      have fetch := typ_slice_index ranges r _ (List.getElem?_eq_getElem lt)
      simp only [more,inRange,fetch,ite_true,bind_ok,noField lt,ite_false]
    case' neg => simp only [more,inRange,ite_true,ite_false]
    all_goals
      rcases o with _ | ⟨_ | _ | _⟩ <;>
        simp only [fetchA,fetchB,grant,inc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] <;> rfl
  · intro M slot state t reason refused
    rw [eval.keyed.try_same_points_loop,loop.eq_1]
    dsimp only
    rw [eval.keyed.try_same_points_loop.body]
    by_cases inRange : r < ranges.len
    case' pos =>
      have lt : r.val < ranges.val.length := by scalar_tac
      have fetch := typ_slice_index ranges r _ (List.getElem?_eq_getElem lt)
      simp only [more,inRange,fetch,ite_true,bind_ok,noField lt,ite_false]
    case' neg => simp only [more,inRange,ite_true,ite_false]
    all_goals simp [fetchA,fetchB,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · simpa [next,hj,point,kd_eqb_iff order] using meaning
termination_by a.val.length - k.val
decreasing_by all_goals omega

theorem kd_same_points_checked (heap : eval.heap.Heap) (a b ranges : Slice Usize) (P : Nat → Bool)
    (nodes : List ir.program.Node) (xa xb : List Value)
    (ha : List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) xb)
    (hr : ranges.val.map (·.val) = (List.range b.val.length).filter P) :
    ∃ value events, ArithmeticCall (fun slot s => eval.keyed.try_same_points slot heap a b ranges s)
      value events ∧ (value = true ↔ KdSamePts P xa xb) := by
  have hla : xa.length = a.val.length := by simpa using ha.length_eq.symm
  have hlb : xb.length = b.val.length := by simpa using hb.length_eq.symm
  obtain ⟨value,events,call,meaning⟩ := same_points_loop ha hb hr (decide (a.len = b.len))
    0#usize 0#usize (by simp; intro h; scalar_tac) (by simp)
  refine ⟨value,events,call,?_⟩
  have eq : a.len = b.len ↔ xa.length = xb.length := by constructor <;> intro h <;> scalar_tac
  simpa [eq,SameFrom,KdSamePts] using meaning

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
theorem kd_hash_congr (heap : eval.heap.Heap) (P : Nat → Bool) (a b : Slice Usize)
    (nodes : List ir.program.Node) (xa xb : List Value)
    (ha : List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) xb)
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
  exact kd_mix_scalar_congr heap h _ _ xa[k] xb[k] nodes (by simpa using hva) (by simpa using hvb)
    (by rw [h1, h2]) (by rw [h1]; rfl)

/-! ## The places that are a range in some kept key of a length -/

/-- The place `k` of keys of length `len` is marked in the table. -/
def kdMarked (marks : eval.table.KeyTable) (len : Nat) (k : Nat) : Bool :=
  (keyGet marks len k 0).isSome

open Merge Lemma.Ir.Execution

theorem kd_range_places_checked {M : Type} {host : KeyHost M} {prior : List Event}
    {state : M} {limit : Nat} (marks : eval.table.KeyTable) (hw : WfKeyTable marks)
    (len : Usize) (room : limit ≤ Usize.max)
    (few : ∀ k < len.val, kdMarked marks len.val k = true →
      ((List.range k).filter (kdMarked marks len.val)).length < limit)
    (here : Active host.sort limit prior state) :
    eval.keyed.try_range_places host.buffer.plantypingSlotSelfUsizeInst marks len state ⦃ r =>
      host.Post limit prior (fun places =>
        places.val.map (·.val) = (List.range len.val).filter (kdMarked marks len.val)) r ⦄ := by
  unfold eval.keyed.try_range_places eval.keyed.try_range_places_loop
  apply loop.spec_decr_nat
    (measure := fun (s : M × alloc.vec.Vec Usize × Usize) => len.val - s.2.2.val)
    (inv := fun s => Active host.sort limit prior s.1 ∧ s.2.2.val ≤ len.val ∧
      s.2.1.val.map (·.val) = (List.range s.2.2.val).filter (kdMarked marks len.val))
  · rintro ⟨current,places,k⟩ ⟨active,hk,hp⟩
    unfold eval.keyed.try_range_places_loop.body
    simp only at active hk hp ⊢
    by_cases done : k ≥ len
    · simp only [done,↓reduceIte,spec_ok]
      refine ⟨active,?_⟩
      have : k.val = len.val := by scalar_tac
      simpa only [this] using hp
    simp only [done,↓reduceIte]
    have hlt : k.val < len.val := by scalar_tac
    step with Lemma.Link.TableSpec.get_spec marks (len,k,0#usize) hw as ⟨o,ho⟩
    have hm : kdMarked marks len.val k.val = o.isSome := by
      unfold kdMarked
      rw [← ho, Option.isSome_map]
    by_cases ho' : o.isSome = true
    · simp only [ho',↓reduceIte]
      have size := few _ hlt (hm.trans ho')
      rw [← hp,List.length_map] at size
      obtain ⟨p1,push,hp1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec places k (by omega))
      obtain ⟨next,⟨call,ready⟩ | ⟨reason,call,stop⟩⟩ := host.store active size room push
      case inr =>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post]
        exact stop
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k1,hk1⟩
      refine ⟨ready,by omega,?_,by omega⟩
      rw [hp1, hk1, kd_places_succ, hm, ho', List.map_append, hp]
      simp
    · simp only [ho',Bool.false_eq_true,↓reduceIte]
      step as ⟨k1,hk1⟩
      refine ⟨active,by omega,?_,by omega⟩
      rw [hk1,kd_places_succ,hm,hp]
      simp [ho']
  · exact ⟨here,by simp [alloc.vec.Vec.new]⟩

end Lemma.Proofs
