module
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.KeyedIndex

/-! `lookup_out` of `engine/src/core/eval/keyed.rs` against `lookupOut`: the row is found through the
index of the table (`KdIdx`), which the heap keeps for every table cell (`LookupsAgree`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_key_matches_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl)
    (ok1 : Bool) (i : Usize) (hi : i.val ≤ key.val.length)
    (hl : ok1 = true → key.val.length = ks.val.length) :
    eval.keyed.key_matches_loop heap key ks ok1 i ⦃ r =>
      (r = true ↔ (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))) ⦄ := by
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  unfold eval.keyed.key_matches_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => if q.1 = true then key.val.length - q.2.val + 1 else 0)
    (inv := fun q => q.2.val ≤ key.val.length ∧ (q.1 = true → key.val.length = ks.val.length) ∧
      ((q.1 = true ∧ List.Forall₂ partMatches (kv.drop q.2.val) (sl.drop q.2.val)) ↔
        (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))))
  · rintro ⟨o, j⟩ ⟨hj, hlo, hiff⟩
    simp only at hj hlo hiff ⊢
    unfold eval.keyed.key_matches_loop.body
    cases o with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [← hiff]
      simp
    | true =>
      simp only [↓reduceIte]
      have hlen := hlo rfl
      split_ifs with hlt
      · have hlt' : j.val < key.val.length := by simpa [Slice.len_val] using hlt
        step as ⟨x, hx⟩
        step as ⟨s, hs⟩
        have hxr : ValueRep nodes heap x.val kv[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hk (j := j.val) (by simpa using hlt')
          simpa [hx] using h
        have hsr : ScRep s sl[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hks (j := j.val) (by omega)
          simpa [hs] using h
        step with kd_part_matches_spec heap x kv[j.val] s sl[j.val] nodes hxr hsr as ⟨b, hb⟩
        step as ⟨j', hj'⟩
        have hd1 : kv.drop j.val = kv[j.val] :: kv.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hd2 : sl.drop j.val = sl[j.val] :: sl.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        refine ⟨by omega, fun _ => hlen, ?_, ?_⟩
        · rw [← hiff, hj', hd1, hd2, List.forall₂_cons]
          simp only [hb, true_and]
        · cases b <;> simp
          omega
      · have hlt' : ¬ j.val < key.val.length := by simpa [Slice.len_val] using hlt
        simp only [spec_ok]
        have h1 : kv.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        have h2 : sl.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [← hiff, h1, h2]
        simp
  · exact ⟨hi, hl, Iff.rfl⟩

theorem kd_key_matches_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl) :
    eval.keyed.key_matches heap key ks ⦃ r => (r = true ↔ List.Forall₂ partMatches kv sl) ⦄ := by
  unfold eval.keyed.key_matches
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  refine spec_mono (kd_key_matches_loop_spec heap key kv hk ks sl hks _ 0#usize (by simp) ?_) ?_
  · intro h
    simp only [Slice.len, decide_eq_true_eq] at h
    have := congrArg Aeneas.Std.UScalar.val h
    simpa using this
  · intro r hr
    rw [hr]
    simp only [Slice.len, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      have := h.length_eq
      apply Aeneas.Std.UScalar.eq_of_val_eq
      rw [Slice.len_val, Slice.len_val]
      simp only [Slice.length]
      omega

theorem kd_scalars_of_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (vs : Slice Usize) (xs : List Value)
    (hvs : List.Forall₂ (ValueRep nodes heap) (vs.val.map (·.val)) xs)
    (scalars : alloc.vec.Vec primitives.Sc) (sl0 : List Sc)
    (hsc : List.Forall₂ ScRep scalars.val sl0) (i : Usize) (hi : i.val ≤ vs.val.length)
    (hb : scalars.val.length + (vs.val.length - i.val) ≤ Usize.max) :
    eval.keyed.scalars_of_loop heap vs scalars i ⦃ r =>
      match r with
      | none => (xs.drop i.val).mapM scOf = none
      | some v => ∃ t, (xs.drop i.val).mapM scOf = some t ∧ List.Forall₂ ScRep v.val (sl0 ++ t) ⦄ := by
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  unfold eval.keyed.scalars_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec primitives.Sc × Usize) => vs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.val.length ∧
      q.1.val.length + (vs.val.length - q.2.val) ≤ Usize.max ∧
      ∃ sl', List.Forall₂ ScRep q.1.val sl' ∧
        ((xs.drop q.2.val).mapM scOf).map (sl' ++ ·) = ((xs.drop i.val).mapM scOf).map (sl0 ++ ·))
  · rintro ⟨c, j⟩ ⟨hj, hcb, sl', hc, hiff⟩
    simp only at hj hcb hc hiff ⊢
    unfold eval.keyed.scalars_of_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < vs.val.length := by simpa [Slice.len_val] using hlt
      step as ⟨x, hx⟩
      have hxr : ValueRep nodes heap x.val xs[j.val] := by
        obtain ⟨_, h⟩ := kd_forall₂_getElem hvs (j := j.val) (by simpa using hlt')
        simpa [hx] using h
      have hdrop : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      step with kd_sc_of_spec heap x xs[j.val] nodes hxr as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        cases hsx : scOf xs[j.val] with
        | none =>
          simp only [hsx] at ho
          have hm : (xs.drop j.val).mapM scOf = none := by
            rw [hdrop, List.mapM_cons]; simp [hsx]
          rw [hm] at hiff
          simp only [Option.map_none] at hiff
          cases hh : (xs.drop i.val).mapM scOf with
          | none => rfl
          | some t => rw [hh] at hiff; simp at hiff
        | some t => simp [hsx, KdOptSc] at ho
      | some y =>
        cases hsx : scOf xs[j.val] with
        | none => simp [hsx, KdOptSc] at ho
        | some y' =>
          simp only [hsx, KdOptSc] at ho
          have hcl : c.val.length < Usize.max := by omega
          step as ⟨c', hc'⟩
          step as ⟨j', hj'⟩
          have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
          refine ⟨by omega, by omega, ?_, by omega⟩
          refine ⟨sl' ++ [y'], ?_, ?_⟩
          · rw [hc']
            exact List.rel_append hc (.cons ho .nil)
          · rw [hj']
            rw [hdrop, List.mapM_cons, hsx] at hiff
            rw [← hiff]
            cases hh : (xs.drop (j.val + 1)).mapM scOf with
            | none => simp
            | some t => simp
    · have hlt' : ¬ j.val < vs.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      have h0 : xs.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hiff
      simp only [List.mapM_nil, Option.pure_def, Option.map_some, List.append_nil] at hiff
      cases hh : (xs.drop i.val).mapM scOf with
      | none => rw [hh] at hiff; simp at hiff
      | some t =>
        rw [hh] at hiff
        simp only [Option.map_some, Option.some.injEq] at hiff
        exact ⟨t, rfl, by rw [← hiff]; exact hc⟩
  · exact ⟨hi, hb, sl0, hsc, rfl⟩



/-! ## Rows that match the scalars of a lookup -/

/-- The key of the row `m` matches the scalars `sl`. -/
def KdMatch (rl : List (Instance × List Value)) (sl : List Sc) (m : Nat) : Prop :=
  List.Forall₂ partMatches (kdKeyOf rl m) sl

theorem kd_forall₂_of_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length)
    (h : ∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length), R l₁[i] l₂[i]) :
    List.Forall₂ R l₁ l₂ :=
  List.forall₂_iff_get.mpr ⟨hl, fun i h1 h2 => h i h1 h2⟩

theorem kd_mapM_scOf : ∀ {xs : List Value} {sl : List Sc}, xs.mapM scOf = some sl →
    List.Forall₂ (fun x s => scOf x = some s) xs sl
  | [], sl, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | x :: xs, sl, h => by
    simp only [List.mapM_cons] at h
    cases hx : scOf x with
    | none => simp [hx] at h
    | some s =>
      cases hr : xs.mapM scOf with
      | none => simp [hx, hr] at h
      | some t =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact .cons hx (kd_mapM_scOf hr)

/-- A part with a scalar matches only that scalar. -/
theorem kd_matches_point {v : Value} {s x : Sc} (h : scOf v = some s) :
    partMatches v x ↔ x = s := by
  cases v with
  | range a b => rw [kd_scOf_range] at h; cases h
  | _ =>
    simp only [Ir.partMatches]
    rw [h]
    exact ⟨fun e => (Option.some.inj e).symm, fun e => by rw [e]⟩

/-- A key with the same scalars as a matching key at the places that are not `P`, and matching at
the places that are `P`, matches. -/
theorem kd_match_of_same {P : Nat → Bool} {a b : List Value} {sl : List Sc}
    (hs : KdSamePts P b a) (hb : List.Forall₂ partMatches b sl)
    (hP : ∀ (k : Nat) (hk : k < a.length) (hk' : k < sl.length), P k = true →
      partMatches a[k] sl[k]) :
    List.Forall₂ partMatches a sl := by
  have hlb : b.length = sl.length := hb.length_eq
  refine kd_forall₂_of_getElem (by rw [← hs.1, hlb]) (fun k h1 h2 => ?_)
  cases hk : P k with
  | true => exact hP k h1 h2 hk
  | false =>
    obtain ⟨s, hbs, has⟩ := hs.2 k (by omega) h1 hk
    obtain ⟨_, hm⟩ := kd_forall₂_getElem hb (j := k) (by omega)
    rw [kd_matches_point hbs] at hm
    rw [kd_matches_point has]
    exact hm

/-- Rows at two places of a table with distinct rows do not conflict. -/
theorem kd_distinct_ne {rl : List (Instance × List Value)} (hD : Distinct rl) {a b : Nat}
    (hab : a ≠ b) (ha : a < rl.length) (hb : b < rl.length) :
    ¬ Conflict (kdKeyOf rl a) (kdKeyOf rl b) := by
  have ea : kdKeyOf rl a = rl[a].2 := by simp [kdKeyOf, List.getElem?_eq_getElem ha]
  have eb : kdKeyOf rl b = rl[b].2 := by simp [kdKeyOf, List.getElem?_eq_getElem hb]
  rw [ea, eb]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact List.pairwise_iff_getElem.mp hD a b ha hb h
  · exact fun hc => List.pairwise_iff_getElem.mp hD b a hb ha h (kd_conflict_symm hc)

/-- A row whose key matches some scalars is kept. -/
theorem kd_kept_of_match {rl : List (Instance × List Value)} {sl : List Sc} {m : Nat}
    (hm : m < rl.length) (h : KdMatch rl sl m) : KdKept rl m := by
  refine ⟨hm, fun v hv => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨hk2, hmk⟩ := kd_forall₂_getElem h hk
  exact (kd_matchesSome_shape _).mp ⟨_, hmk⟩

theorem kd_part_eq {rl : List (Instance × List Value)} {p m : Nat}
    (hp : p < (kdKeyOf rl m).length) : kdPart rl p m = (kdKeyOf rl m)[p] := by
  simp [kdPart, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

/-- The range of a row of a group with the range at `p`. -/
theorem kd_tag_span {rl : List (Instance × List Value)} {m p K : Nat}
    (h : KdTag (kdKeyOf rl m) (p + 1) K) :
    ∃ (hp : p < (kdKeyOf rl m).length) (l hi : Sc),
      kdShapeOf (kdKeyOf rl m)[p] = .span l hi ∧ kdSt rl p m = l ∧ scKind l = K ∧
      ∀ k, kdSpanAt (kdKeyOf rl m) k = true → k = p := by
  rcases h with ⟨hb, -, -⟩ | ⟨p', v, l, hi, hb, hv, hs, hc, hk⟩
  · omega
  · have hpp : p' = p := by omega
    subst hpp
    have hp : p' < (kdKeyOf rl m).length := (List.getElem?_eq_some_iff.mp hv).1
    have hve : (kdKeyOf rl m)[p'] = v := by
      rw [List.getElem?_eq_getElem hp] at hv; exact Option.some.inj hv
    refine ⟨hp, l, hi, by rw [hve]; exact hs, ?_, hc.symm, hk⟩
    simp [kdSt, kd_part_eq hp, hve, hs, kdStart]

/-- Two rows of a group with the range at `p`: when the start of the second is in the range of
the first, which matches some scalars, the two conflict. -/
theorem kd_spans_conflict {a b : List Value} {sl : List Sc} {p : Nat} {la ha lb hb : Sc}
    (hma : List.Forall₂ partMatches a sl) (hpa : p < a.length)
    (hsa : kdShapeOf a[p] = .span la ha) (hpb : p < b.length) (hsb : kdShapeOf b[p] = .span lb hb)
    (hspan : ∀ k, kdSpanAt a k = true → k = p) (hsame : KdSamePts (kdSpanAt a) a b)
    (hle : ScLE la lb) (hlt : Sc.cmp lb ha = some .lt) : Conflict a b := by
  have hla : a.length = sl.length := hma.length_eq
  have hab : a.length = b.length := hsame.1
  refine ⟨sl.set p lb, kd_forall₂_of_getElem (by simp [hla]) (fun k h1 h2 => ?_),
    kd_forall₂_of_getElem (by simp [← hsame.1, hla]) (fun k h1 h2 => ?_)⟩
  · by_cases hkp : k = p
    · subst hkp
      rw [List.getElem_set_self, kd_partMatches_shape, hsa]
      exact ⟨hle, hlt⟩
    · rw [List.getElem_set_ne (Ne.symm hkp)]
      exact (kd_forall₂_getElem hma h1).2
  · by_cases hkp : k = p
    · subst hkp
      rw [List.getElem_set_self, kd_partMatches_shape, hsb]
      exact ⟨Or.inr (kd_sc_cmp_self lb), (kd_shape_span hsb).1⟩
    · rw [List.getElem_set_ne (Ne.symm hkp)]
      have hka : kdSpanAt a k = false := by
        cases h : kdSpanAt a k
        · rfl
        · exact absurd (hspan k h) hkp
      obtain ⟨s, h1s, h2s⟩ := hsame.2 k (by omega) h1 hka
      obtain ⟨_, hm⟩ := kd_forall₂_getElem hma (j := k) (by omega)
      rw [kd_matches_point h1s] at hm
      rw [kd_matches_point h2s]
      exact hm

/-! ## A group with no range -/

/-- `match_in_group`: the first row of a group with no range matches exactly when some row of the
group matches. -/
theorem kd_match_in_group_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (hm : ∀ m ∈ members.val, m.val < rows.val.length)
    (hsame : ∀ m ∈ members.val, ∀ m' ∈ members.val,
      KdSamePts (kdSpanAt (kdKeyOf rl m.val)) (kdKeyOf rl m.val) (kdKeyOf rl m'.val))
    (hnone : ∀ m ∈ members.val, ∀ k, kdSpanAt (kdKeyOf rl m.val) k = false)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl) :
    eval.keyed.match_in_group heap rows vs members ks ⦃ r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val) ⦄ := by
  unfold eval.keyed.match_in_group
  step as ⟨b, hb⟩
  cases b with
  | true =>
    have h0 : members.val = [] := by
      have : members.length = 0 := by simpa using hb
      exact List.length_eq_zero_iff.mp (by simpa using this)
    simp only [↓reduceIte, spec_ok]
    refine ⟨fun m h => (by cases h), fun _ m hm' => ?_⟩
    rw [h0] at hm'; cases hm'
  | false =>
    have h0 : 0 < members.val.length := by
      have hne : members.val ≠ [] := by simpa using hb
      exact List.length_pos_of_ne_nil hne
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨f, hf⟩
    have hfm : f ∈ members.val := by rw [hf]; exact List.getElem_mem h0
    have hfl := hm f hfm
    step as ⟨r, hr⟩
    rw [hr]
    step with kd_key_of_rep rows vs rl hrows f.val hfl as ⟨s, hs⟩
    step with kd_key_matches_spec heap s (kdKeyOf rl f.val) hs ks sl hks as ⟨b1, hb1⟩
    cases b1 with
    | true =>
      simp only [↓reduceIte]
      apply (spec_ok _).mpr
      refine ⟨fun m hm' => ?_, fun h => by cases h⟩
      obtain rfl := Option.some.inj hm'
      exact ⟨hfl, hb1.mp rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply (spec_ok _).mpr
      refine ⟨fun m h => (by cases h), fun _ m hm' hmm => ?_⟩
      have hf' : List.Forall₂ partMatches (kdKeyOf rl f.val) sl :=
        kd_match_of_same (hsame m hm' f hfm) hmm (fun k _ _ hk => by
          rw [hnone m hm' k] at hk; cases hk)
      have := hb1.mpr hf'
      cases this


/-! ## A group with a range: the binary search -/

/-- The loop of `match_in_spans`: the number of rows of the group whose range starts at or below
`v`, which are the first ones, as the group is in the order of the starts. -/
theorem kd_spans_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (hm : ∀ m ∈ members.val, m.val < rows.val.length) (p : Usize) (K : Nat)
    (htag : ∀ m ∈ members.val, KdTag (kdKeyOf rl m.val) (p.val + 1) K)
    (hsort : KdSortedBy rl p.val (members.val.map (·.val)))
    (keys : Slice Usize) (x : Value) (v : Sc) (hp : p.val < keys.val.length)
    (hx : ValueRep nodes heap keys.val[p.val].val x) (hxv : scOf x = some v) (hkind : scKind v = K) :
    eval.keyed.match_in_spans_loop heap rows vs members keys p 0#usize (Slice.len members)
      ⦃ lo => lo.val ≤ members.val.length ∧
        (∀ (j : Nat) (hj : j < members.val.length), j < lo.val →
          ScLE (kdSt rl p.val members.val[j].val) v) ∧
        (∀ (j : Nat) (hj : j < members.val.length), lo.val ≤ j →
          Sc.cmp (kdSt rl p.val members.val[j].val) v = some .gt) ⦄ := by
  have hmax := members.property
  have hkd : ∀ (j : Nat) (hj : j < members.val.length),
      scKind (kdSt rl p.val members.val[j].val) = K := by
    intro j hj
    obtain ⟨-, l, hi, -, hst, hk, -⟩ := kd_tag_span (htag _ (List.getElem_mem hj))
    rw [hst, hk]
  have hsrt : ∀ (a b : Nat) (ha : a < members.val.length) (hb : b < members.val.length), a < b →
      ScLE (kdSt rl p.val members.val[a].val) (kdSt rl p.val members.val[b].val) := by
    intro a b ha hb hab
    have := hsort a b hab (by simpa using hb)
    simp only [List.getElem_map] at this
    exact kd_sc_le_of_not_gt (by rw [hkd a ha, hkd b hb]) this
  unfold eval.keyed.match_in_spans_loop
  apply loop.spec_decr_nat (measure := fun (s : Usize × Usize) => s.2.val - s.1.val)
    (inv := fun s => s.1.val ≤ s.2.val ∧ s.2.val ≤ members.val.length ∧
      (∀ (j : Nat) (hj : j < members.val.length), j < s.1.val →
        ScLE (kdSt rl p.val members.val[j].val) v) ∧
      (∀ (j : Nat) (hj : j < members.val.length), s.2.val ≤ j →
        Sc.cmp (kdSt rl p.val members.val[j].val) v = some .gt))
  · rintro ⟨lo, hi⟩ ⟨hlh, hhn, hlo, hhi⟩
    simp only at hlh hhn hlo hhi ⊢
    unfold eval.keyed.match_in_spans_loop.body
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hlt' : lo.val < hi.val := by scalar_tac
      step as ⟨d, hd⟩
      step as ⟨d2, hd2⟩
      step as ⟨mid, hmid⟩
      have hmh : mid.val < hi.val := by omega
      have hmn : mid.val < members.val.length := by omega
      step as ⟨mm, hmm⟩
      have hmmem : mm ∈ members.val := by rw [hmm]; exact List.getElem_mem hmn
      have hmr := hm mm hmmem
      step as ⟨row, hrow⟩
      rw [hrow]
      step with kd_key_of_rep rows vs rl hrows mm.val hmr as ⟨s, hs⟩
      obtain ⟨hpl, l, hi', hsh, hst, hkl, -⟩ := kd_tag_span (htag mm hmmem)
      step with kd_part_rep hs p hpl as ⟨c, hc⟩
      have hne : kdShapeOf (kdPart rl p.val mm.val) ≠ .never := by
        rw [kd_part_eq hpl, hsh]; simp
      step with kd_kind_and_start_spec heap c _ nodes hc hne as ⟨kk, start, w, st, hw, hsc, hst', hkk⟩
      have hstl : st = l := by
        rw [kd_part_eq hpl, hsh] at hst'
        simp only [kdStart, Option.some.injEq] at hst'
        exact hst'.symm
      subst hstl
      step as ⟨y, hy⟩
      have hy' : ValueRep nodes heap y.val x := by rw [hy]; exact hx
      step with s1_op_cmp_spec heap start y w x nodes hw hy' as ⟨o, ho⟩
      simp only [opCmp, hsc, hxv, Option.bind_eq_bind, Option.bind_some] at ho
      have hmidst : kdSt rl p.val members.val[mid.val].val = st := by
        rw [← hst]; simp [hmm]
      cases o with
      | none =>
        exfalso
        have hsome : (Sc.cmp st v).isSome := kd_sc_cmp_isSome.mpr (by rw [hkl, hkind])
        cases hcv : Sc.cmp st v with
        | none => rw [hcv] at hsome; cases hsome
        | some _ => rw [hcv] at ho; exact ho
      | some o1 =>
        cases hcv : Sc.cmp st v with
        | none => rw [hcv] at ho; exact ho.elim
        | some c' =>
          rw [hcv] at ho
          cases o1 with
          | Greater =>
            have hc' : c' = .gt := by cases c' <;> simp_all [KdOptOrd, OrderingRep]
            subst hc'
            simp only [bind_ok, ↓reduceIte, spec_ok]
            refine ⟨by omega, by omega, hlo, fun j hj hjm => ?_, by omega⟩
            rcases Nat.lt_or_eq_of_le hjm with hjm | hjm
            · have h1 := hsrt mid.val j hmn hj hjm
              rw [hmidst] at h1
              exact kd_sc_gt_of_lt (kd_sc_lt_le (kd_sc_lt_of_gt hcv) h1)
            · subst hjm; rw [hmidst]; exact hcv
          | Less =>
            have hc' : c' = .lt := by cases c' <;> simp_all [KdOptOrd, OrderingRep]
            subst hc'
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            step as ⟨lo1, hlo1⟩
            refine ⟨by omega, hhn, fun j hj hjl => ?_, hhi, by omega⟩
            rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by omega) with hjm | hjm
            · have h1 := hsrt j mid.val hj hmn hjm
              rw [hmidst] at h1
              exact kd_sc_le_trans h1 (Or.inl hcv)
            · subst hjm; rw [hmidst]; exact Or.inl hcv
          | Equal =>
            have hc' : c' = .eq := by cases c' <;> simp_all [KdOptOrd, OrderingRep]
            subst hc'
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            step as ⟨lo1, hlo1⟩
            refine ⟨by omega, hhn, fun j hj hjl => ?_, hhi, by omega⟩
            rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by omega) with hjm | hjm
            · have h1 := hsrt j mid.val hj hmn hjm
              rw [hmidst] at h1
              exact kd_sc_le_trans h1 (Or.inr hcv)
            · subst hjm; rw [hmidst]; exact Or.inr hcv
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : lo.val = hi.val := by scalar_tac
      exact ⟨by omega, hlo, fun j hj hjl => hhi j hj (by omega)⟩
  · exact ⟨by simp, by simp, fun j hj h => absurd h (by simp),
      fun j hj h => absurd hj (by simp at h; omega)⟩

/-- `match_in_spans`: the last row of the group whose range starts at or below the scalar of the
lookup matches exactly when some row of the group matches, as the rows of a table are distinct. -/
theorem kd_match_in_spans_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (hm : ∀ m ∈ members.val, m.val < rows.val.length) (hnd : (members.val.map (·.val)).Nodup)
    (p : Usize) (K : Nat) (htag : ∀ m ∈ members.val, KdTag (kdKeyOf rl m.val) (p.val + 1) K)
    (hsame : ∀ m ∈ members.val, ∀ m' ∈ members.val,
      KdSamePts (kdSpanAt (kdKeyOf rl m.val)) (kdKeyOf rl m.val) (kdKeyOf rl m'.val))
    (hsort : KdSortedBy rl p.val (members.val.map (·.val)))
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hp : p.val < keys.val.length)
    (hkind : ∀ h : p.val < sl.length, scKind sl[p.val] = K) (hD : Distinct rl) :
    eval.keyed.match_in_spans heap rows vs members keys ks p ⦃ r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val) ⦄ := by
  have hlen := kd_rowsRep_length hrows
  have hxl : xs.length = keys.val.length := by simpa using hkeys.length_eq.symm
  have hsl : sl.length = xs.length := hsc.length_eq.symm
  obtain ⟨_, hx⟩ := kd_forall₂_getElem hkeys (j := p.val) (by simpa using hp)
  obtain ⟨_, hxv⟩ := kd_forall₂_getElem hsc (j := p.val) (by omega)
  simp only [List.getElem_map] at hx
  have hpl : p.val < sl.length := by omega
  -- a row of the group that matches starts at or below the scalar and is below the end of its range
  have hmatch : ∀ (j : Nat) (hj : j < members.val.length), KdMatch rl sl members.val[j].val →
      ¬ Sc.cmp (kdSt rl p.val members.val[j].val) sl[p.val] = some .gt := by
    intro j hj hmj hgt
    obtain ⟨hpj, l, hi, hsh, hst, -, -⟩ := kd_tag_span (htag _ (List.getElem_mem hj))
    obtain ⟨_, hpm⟩ := kd_forall₂_getElem hmj hpj
    rw [kd_partMatches_shape, hsh] at hpm
    rw [hst] at hgt
    exact kd_scLE_not_gt hpm.1 hgt
  unfold eval.keyed.match_in_spans
  step with kd_spans_loop_spec heap rows vs rl hrows members hm p K htag hsort keys xs[p.val]
    sl[p.val] hp hx hxv (hkind hpl) as ⟨lo, hlo, hbel, hgt⟩
  have hbelow : ∀ (j : Nat) (hj : j < members.val.length), KdMatch rl sl members.val[j].val →
      j < lo.val := by
    intro j hj hmj
    by_contra hc
    exact hmatch j hj hmj (hgt j hj (by omega))
  by_cases hpos : lo > 0#usize
  · simp only [hpos, ↓reduceIte]
    have hpos' : 0 < lo.val := by scalar_tac
    step as ⟨t, ht⟩
    have htn : t.val < members.val.length := by omega
    step as ⟨mt, hmt⟩
    have hmtm : mt ∈ members.val := by rw [hmt]; exact List.getElem_mem htn
    have hmtr := hm mt hmtm
    step as ⟨row, hrow⟩
    rw [hrow]
    step with kd_key_of_rep rows vs rl hrows mt.val hmtr as ⟨s, hs⟩
    step with kd_key_matches_spec heap s (kdKeyOf rl mt.val) hs ks sl hks as ⟨b, hb⟩
    cases b with
    | true =>
      simp only [↓reduceIte]
      step as ⟨i2, hi2⟩
      refine ⟨fun m hm' => ?_, fun h => by cases h⟩
      obtain rfl := Option.some.inj hm'
      rw [hi2, ← hmt]
      exact ⟨hmtr, hb.mp rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply (spec_ok _).mpr
      refine ⟨fun m h => (by cases h), fun _ m hmem hmj => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      have hjl := hbelow j hj hmj
      have hnt : ¬ KdMatch rl sl mt.val := fun h => by simpa using hb.mpr h
      rcases Nat.lt_or_eq_of_le (show j ≤ t.val by omega) with hjt | hjt
      · -- the row `t` starts in the range of the row `j`: the two conflict
        obtain ⟨hpj, lj, hj', hshj, hstj, hkj, hspj⟩ := kd_tag_span (htag _ (List.getElem_mem hj))
        obtain ⟨hpt, lt, ht', hsht, hstt, hkt, -⟩ := kd_tag_span (htag mt hmtm)
        obtain ⟨_, hpm⟩ := kd_forall₂_getElem hmj hpj
        rw [kd_partMatches_shape, hshj] at hpm
        have hsrt := hsort j t.val hjt (by simpa using htn)
        simp only [List.getElem_map] at hsrt
        rw [← hmt, hstj, hstt] at hsrt
        have hle : ScLE lj lt := kd_sc_le_of_not_gt (by rw [hkj, hkt]) hsrt
        have hlt : Sc.cmp lt hj' = some .lt := by
          have h2 := hbel t.val htn (by omega)
          rw [← hmt, hstt] at h2
          exact kd_sc_le_lt h2 hpm.2
        have hC := kd_spans_conflict hmj hpj hshj hpt hsht hspj
          (hsame _ (List.getElem_mem hj) mt hmtm) hle hlt
        have hne : members.val[j].val ≠ mt.val := by
          intro he
          have hj2 : (members.val.map (·.val))[j]'(by simpa using hj) =
              (members.val.map (·.val))[t.val]'(by simpa using htn) := by
            simp only [List.getElem_map]; rw [he, hmt]
          have := (hnd.getElem_inj_iff).mp hj2
          omega
        exact kd_distinct_ne hD hne (by have := hm _ (List.getElem_mem hj); omega)
          (by omega) hC
      · subst hjt
        exact hnt (by rw [hmt]; exact hmj)
  · simp only [hpos, ↓reduceIte]
    apply (spec_ok _).mpr
    refine ⟨fun m h => (by cases h), fun _ m hmem hmj => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have := hbelow j hj hmj
    have : lo.val = 0 := by scalar_tac
    omega


/-! ## The chain of a key -/

/-- The rows of a group of the index: rows of the table, each once, with the key of the group. -/
theorem kd_group_facts {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {n : Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl (kdKeptUpto rl n) gs ks nx firsts) {g : Nat}
    (hg : g < ks.length) :
    (∀ m ∈ gs.getD g [], m < n) ∧ (gs.getD g []).Nodup ∧
      ∀ m ∈ gs.getD g [], KdTag (kdKeyOf rl m) ks[g].2.1 ks[g].2.2 := by
  refine ⟨fun m hm => ?_, ?_, fun m hm => (H.key g hg m hm).2⟩
  · have := H.perm.subset (kd_mem_flatten_getD hm)
    exact (kd_keptUpto_mem.mp this).1
  · have hnd : gs.flatten.Nodup :=
      H.perm.nodup_iff.mpr ((List.nodup_range).filter _)
    by_cases hgl : g < gs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl, Option.getD_some]
      exact hnd.sublist (List.sublist_flatten_of_mem (List.getElem_mem hgl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact List.nodup_nil

/-- `match_in_chain`: a row of the groups of the chain of the key that matches, when there is
one. -/
theorem kd_match_in_chain_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (index : eval.keyed.KeyedIndex) (ks : List (Nat × Nat × Nat))
    (H : KdIdxInv nodes heap rl (kdKeptUpto rl rows.val.length) (kdGs index.groups.val) ks
      (index.next.val.map (·.map (·.val))) index.firsts)
    (hsort : ∀ (g : Nat) (hg : g < ks.length) (p : Nat), kdSpanOf ks[g] = some p →
      KdSortedBy rl p ((kdGs index.groups.val).getD g []))
    (key : Usize × Usize × Usize) (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (ksl : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ksl.val sl)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl)
    (hspan : key.2.1.val ≠ 0 → key.2.1.val - 1 < keys.val.length ∧
      ∀ h : key.2.1.val - 1 < sl.length, scKind sl[key.2.1.val - 1] = key.2.2.val)
    (hD : Distinct rl) :
    eval.keyed.match_in_chain heap index rows vs key keys ksl ⦃ r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ g ∈ kdChain ks (kdTv key), ∀ m ∈ (kdGs index.groups.val).getD g [],
        ¬ KdMatch rl sl m) ⦄ := by
  have hGl : (kdGs index.groups.val).length = index.groups.val.length := by simp [kdGs]
  have hkl := H.chain.len_ks
  have hnl : index.next.val.length = index.groups.val.length := by
    have := H.chain.len_next; simp only [List.length_map] at this; rw [this, hGl]
  unfold eval.keyed.match_in_chain
  step with TableSpec.get_spec index.firsts key H.chain.wf as ⟨head, hhead⟩
  set L := kdChain ks (kdTv key) with hL
  have hLnd : L.Nodup := kd_chain_nodup ks _
  have hmemL : ∀ y ∈ L, ∃ (hy : y < ks.length), ks[y] = kdTv key := by
    intro y hy
    rw [hL, kd_chain_mem, kd_gk_mem] at hy
    exact hy
  have hnextL : ∀ (j : Nat) (hj : j < L.length),
      index.next.val[L[j]]?.map (·.map (·.val)) = some L[j + 1]? := by
    intro j hj
    obtain ⟨hy1, hy2⟩ := hmemL L[j] (List.getElem_mem hj)
    have := H.chain.next L[j] hy1
    rw [List.getElem?_map] at this
    rw [this, hy2]
    unfold kdSucc
    rw [← hL, hLnd.idxOf_getElem j hj]
  have hheadL : head.map (·.val) = L.head? := by
    rw [hhead, hL, kd_chain_head, H.chain.get]
    rfl
  -- what one group of the chain gives
  have hgroup : ∀ g ∈ L, ∀ (members : Slice Usize),
      members.val.map (·.val) = (kdGs index.groups.val).getD g [] →
      (key.2.1 = 0#usize → eval.keyed.match_in_group heap rows vs members ksl ⦃ r =>
        (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
        (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val) ⦄) ∧
      (key.2.1 ≠ 0#usize → ∀ i1 : Usize, i1.val = key.2.1.val - 1 →
        eval.keyed.match_in_spans heap rows vs members keys ksl i1 ⦃ r =>
        (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
        (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val) ⦄) := by
    intro g hgL members hmv
    obtain ⟨hgk, hkg⟩ := hmemL g hgL
    obtain ⟨hlt, hnd, htag⟩ := kd_group_facts H hgk
    rw [← hmv] at hlt hnd htag
    have hm : ∀ m ∈ members.val, m.val < rows.val.length :=
      fun m hm => hlt m.val (List.mem_map_of_mem hm)
    have htag' : ∀ m ∈ members.val, KdTag (kdKeyOf rl m.val) key.2.1.val key.2.2.val := by
      intro m hm'
      have := htag m.val (List.mem_map_of_mem hm')
      rw [hkg] at this
      exact this
    have hsame : ∀ m ∈ members.val, ∀ m' ∈ members.val,
        KdSamePts (kdSpanAt (kdKeyOf rl m.val)) (kdKeyOf rl m.val) (kdKeyOf rl m'.val) := by
      intro m hm1 m' hm2
      exact H.same g m.val (by rw [← hmv]; exact List.mem_map_of_mem hm1) m'.val
        (by rw [← hmv]; exact List.mem_map_of_mem hm2)
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have hnone : ∀ m ∈ members.val, ∀ k, kdSpanAt (kdKeyOf rl m.val) k = false := by
        intro m hm' k
        have := htag' m hm'
        rw [h0] at this
        rcases this with ⟨-, -, hall⟩ | ⟨p, -, -, -, hb, -⟩
        · exact hall k
        · simp at hb
      exact kd_match_in_group_spec heap rows vs rl hrows members hm hsame hnone ksl sl hks
    · have h0' : key.2.1.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
      obtain ⟨hpk, hkind⟩ := hspan h0'
      intro p hp
      have htag2 : ∀ m ∈ members.val, KdTag (kdKeyOf rl m.val) (p.val + 1) key.2.2.val := by
        intro m hm'
        have := htag' m hm'
        rwa [show key.2.1.val = p.val + 1 by omega] at this
      have hsrt : KdSortedBy rl p.val (members.val.map (·.val)) := by
        rw [hmv]
        apply hsort g hgk
        rw [hkg]
        simp [kdSpanOf, kdTv, h0', hp]
      exact kd_match_in_spans_spec heap rows vs rl hrows members hm hnd p key.2.2.val htag2 hsame
        hsrt keys xs hkeys ksl sl hks hsc (by omega) (fun h => by rw [← hkind (by omega)]; simp only [hp]) hD
  obtain ⟨k1, ki, k2⟩ := key
  unfold eval.keyed.match_in_chain_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Option Usize × Option Usize) =>
      if s.2.isNone then (match s.1 with | none => 0 | some g => L.length - L.idxOf g.val) + 1
      else 0)
    (inv := fun s => match s.2 with
      | some m => m.val < rows.val.length ∧ KdMatch rl sl m.val
      | none => ∃ j ≤ L.length, s.1.map (·.val) = L[j]? ∧
          ∀ (j' : Nat) (hj' : j' < j) (hjl : j' < L.length),
            ∀ m ∈ (kdGs index.groups.val).getD L[j'] [], ¬ KdMatch rl sl m)
  · rintro ⟨at0, found⟩ hinv
    unfold eval.keyed.match_in_chain_loop.body
    cases found with
    | some m =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok] at hinv ⊢
      exact ⟨fun m' hm' => by obtain rfl := Option.some.inj hm'; exact hinv, fun h => by cases h⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hinv ⊢
      obtain ⟨j, hjl, hat, hprev⟩ := hinv
      cases at0 with
      | none =>
        have hj : L.length ≤ j := by
          by_contra hc
          rw [Option.map_none, List.getElem?_eq_getElem (by omega)] at hat
          cases hat
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        refine ⟨fun m h => (by cases h), fun _ g hg m hm => ?_⟩
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hg
        exact hprev j' (by omega) hj' m hm
      | some g =>
        have hjL : j < L.length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at hat
          cases hat
        have hgj : g.val = L[j] := by
          rw [List.getElem?_eq_getElem hjL] at hat
          simpa using hat
        have hidx : L.idxOf g.val = j := by rw [hgj]; exact hLnd.idxOf_getElem j hjL
        have hgL : g.val ∈ L := by rw [hgj]; exact List.getElem_mem hjL
        obtain ⟨hgk, -⟩ := hmemL g.val hgL
        have hgl : g.val < index.groups.val.length := by omega
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
        step with core.option.Option.expect.spec (some g) _ (by simp) as ⟨g', hg'⟩
        obtain rfl := Option.some.inj hg'
        refine spec_bind (Pₘ := fun found1 =>
          (∀ m, found1 = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
            (found1 = none → ∀ m ∈ (kdGs index.groups.val).getD g.val [], ¬ KdMatch rl sl m))
          ?_ ?_
        · by_cases h0 : ki = 0#usize
          · simp only [h0, ↓reduceIte]
            step as ⟨v2, hv2⟩
            have hmv : (alloc.vec.Vec.deref v2).val.map (·.val) =
                (kdGs index.groups.val).getD g.val [] := by
              rw [s1_deref_val]
              simp [kdGs, hv2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
            obtain ⟨hA, -⟩ := hgroup g.val hgL (alloc.vec.Vec.deref v2) hmv
            apply spec_mono (hA h0)
            rintro found1 ⟨hf1, hf2⟩
            refine ⟨hf1, fun h m hm => ?_⟩
            rw [← hmv] at hm
            obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
            exact hf2 h m' hm'
          · simp only [h0, ↓reduceIte]
            step as ⟨v2, hv2⟩
            have hmv : (alloc.vec.Vec.deref v2).val.map (·.val) =
                (kdGs index.groups.val).getD g.val [] := by
              rw [s1_deref_val]
              simp [kdGs, hv2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
            obtain ⟨-, hB⟩ := hgroup g.val hgL (alloc.vec.Vec.deref v2) hmv
            step as ⟨i1, hi1⟩
            apply spec_mono (hB h0 i1 hi1)
            rintro found1 ⟨hf1, hf2⟩
            refine ⟨hf1, fun h m hm => ?_⟩
            rw [← hmv] at hm
            obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
            exact hf2 h m' hm'
        · intro found1 ⟨hf1, hf2⟩
          have hgn : g.val < index.next.val.length := by omega
          step as ⟨at1, hat1⟩
          cases found1 with
          | some m => exact ⟨hf1 m rfl, by simp⟩
          | none =>
            have hnx := hnextL j hjL
            rw [← hgj, List.getElem?_eq_getElem hgn, ← hat1] at hnx
            simp only [Option.map_some, Option.some.injEq] at hnx
            refine ⟨⟨j + 1, by omega, hnx, fun j' hj' hjl' => ?_⟩, ?_⟩
            · by_cases hjj : j' < j
              · exact hprev j' hjj hjl'
              · have : j' = j := by omega
                subst this
                rw [← hgj]; exact hf2 rfl
            · simp only [Option.isNone_none, ↓reduceIte]
              rw [hidx]
              cases at1 with
              | none => simp only; omega
              | some g' =>
                simp only
                simp only [Option.map_some] at hnx
                have hj1 : j + 1 < L.length := by
                  by_contra hc
                  rw [List.getElem?_eq_none (by omega)] at hnx
                  cases hnx
                rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hnx
                rw [hnx, hLnd.idxOf_getElem (j + 1) hj1]
                omega
  · refine ⟨0, by omega, ?_, fun j' hj' => absurd hj' (by omega)⟩
    rw [hheadL]
    cases L <;> rfl


/-! ## The row of a lookup -/

theorem kd_filter_range_beq {n p : Nat} (hp : p < n) :
    (List.range n).filter (fun k => k == p) = [p] := by
  rw [List.filter_beq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hp)]
  rfl

theorem kd_hash_P (heap : eval.heap.Heap) {P Q : Nat → Bool} (key : Slice Usize)
    (h : ∀ k < key.val.length, P k = Q k) : kdHash heap P key = kdHash heap Q key := by
  have : (List.range key.val.length).filter (fun k => !P k) =
      (List.range key.val.length).filter (fun k => !Q k) :=
    List.filter_congr (fun k hk => by rw [h k (List.mem_range.mp hk)])
  simp only [kdHash, kdPts, this]

/-- A kept row that matches the scalars of the values has their scalars at the places that are
no range. -/
theorem kd_samePts_of_match {rl : List (Instance × List Value)} {sl : List Sc} {m : Nat}
    {xs : List Value} (hk : KdKept rl m) (hm : KdMatch rl sl m)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) :
    KdSamePts (kdSpanAt (kdKeyOf rl m)) (kdKeyOf rl m) xs := by
  have hl1 : (kdKeyOf rl m).length = sl.length := hm.length_eq
  have hl2 : xs.length = sl.length := hsc.length_eq
  refine ⟨by omega, fun k ha hb hP => ?_⟩
  have hne := hk.2 _ (List.getElem_mem ha)
  have hsp : kdIsSpan (kdShapeOf (kdKeyOf rl m)[k]) = false := by
    simpa [kdSpanAt, List.getElem?_eq_getElem ha] using hP
  obtain ⟨_, hmk⟩ := kd_forall₂_getElem hm ha
  obtain ⟨_, hxk⟩ := kd_forall₂_getElem hsc hb
  cases hsh : kdShapeOf (kdKeyOf rl m)[k] with
  | point s =>
    have h1 := kd_shape_point hsh
    rw [kd_matches_point h1] at hmk
    exact ⟨s, h1, by rw [hxk, hmk]⟩
  | span l h => rw [hsh] at hsp; cases hsp
  | never => exact absurd hsh hne

/-- The group of a row that matches: its key has the hash of the values at the places that are no
range. -/
theorem kd_match_hash {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {sl : List Sc} {m : Nat} {ks : List (Nat × Nat × Nat)}
    {g : Nat} (hg : g < ks.length) (hkey : KdRowKey nodes heap rl m ks[g]) (hk : KdKept rl m)
    (hm : KdMatch rl sl m) (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (P : Nat → Bool)
    (hP : ∀ k < keys.val.length, P k = kdSpanAt (kdKeyOf rl m) k) (h : Usize)
    (hh : kdHash heap P keys = ok h) : h.val = ks[g].1 := by
  obtain ⟨hv, hv1, hv2⟩ := hkey.1 keys xs hkeys (kd_samePts_of_match hk hm hsc)
  rw [kd_hash_P heap keys hP, hv1] at hh
  rw [← Result.ok_injective hh]
  exact hv2

/-- `find_row`: a row of the table that matches the scalars, when there is one. -/
theorem kd_find_row_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (index : eval.keyed.KeyedIndex) (hidx : KdIdx nodes heap rows.val.length rl index)
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (ksl : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ksl.val sl)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hD : Distinct rl) :
    eval.keyed.find_row heap index rows vs keys ksl ⦃ r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m < rl.length, ¬ KdMatch rl sl m) ⦄ := by
  obtain ⟨ks, H, hsort, HP⟩ := hidx
  have hn := kd_rowsRep_length hrows
  have hxl : xs.length = keys.val.length := by simpa using hkeys.length_eq.symm
  have hsl : xs.length = sl.length := hsc.length_eq
  have hkl := H.chain.len_ks
  have hGl : (kdGs index.groups.val).length = index.groups.val.length := by simp [kdGs]
  -- a row that matches is in a group
  have hgroupOf : ∀ m < rl.length, KdMatch rl sl m → ∃ (g : Nat) (hg : g < ks.length),
      m ∈ (kdGs index.groups.val).getD g [] ∧ KdKept rl m := by
    intro m hm hmm
    have hk := kd_kept_of_match hm hmm
    have hK : m ∈ kdKeptUpto rl rows.val.length := kd_keptUpto_mem.mpr ⟨by omega, hk⟩
    obtain ⟨l, hl, hml⟩ := List.mem_flatten.mp (H.perm.symm.subset hK)
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hl
    refine ⟨g, by omega, ?_, hk⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    exact hml
  unfold eval.keyed.find_row
  rw [HeapSpec.lift_ok, bind_ok]
  step with kd_hash_points_spec heap keys (Array.to_slice (Std.Array.empty Usize)) (fun _ => false)
    nodes xs hkeys (by simp [Array.to_slice, Std.Array.empty]) as ⟨h0, hh0⟩
  step with kd_match_in_chain_spec heap rows vs rl hrows index ks H hsort (h0, 0#usize, 0#usize)
    keys xs hkeys ksl sl hks hsc (fun h => absurd rfl h) hD as ⟨found, hf1, hf2⟩
  -- the rows that match and have no range are not in the chains left
  have hinit : found = none → ∀ m < rl.length, KdMatch rl sl m → ∃ (g : Nat) (hg : g < ks.length)
      (p : Nat), m ∈ (kdGs index.groups.val).getD g [] ∧ ks[g].2.1 = p + 1 ∧
      kdSpanAt (kdKeyOf rl m) p = true := by
    intro hfn m hm hmm
    obtain ⟨g, hg, hmg, hk⟩ := hgroupOf m hm hmm
    have hkey := H.key g hg m hmg
    rcases hkey.2 with ⟨hb, hc, hall⟩ | ⟨p, v, l, hi, hb, hv, hs, -, -⟩
    · exfalso
      have hh := kd_match_hash hg hkey hk hmm keys xs hkeys hsc (fun _ => false)
        (fun k _ => (hall k).symm) h0 hh0
      have hgc : g ∈ kdChain ks (kdTv (h0, 0#usize, 0#usize)) := by
        rw [kd_chain_mem, kd_gk_mem]
        refine ⟨hg, ?_⟩
        simp only [kdTv]
        rw [hh]
        ext <;> simp [hb, hc]
      exact hf2 hfn g hgc m hmg hmm
    · refine ⟨g, hg, p, hmg, hb, ?_⟩
      simp [kdSpanAt, hv, hs, kdIsSpan]
  have hpl := HP.len
  unfold eval.keyed.find_row_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Option Usize × Usize) =>
      if s.1.isNone then index.places.val.length - s.2.val + 1 else 0)
    (inv := fun s => s.2.val ≤ index.places.val.length ∧
      (∀ m, s.1 = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (s.1 = none → ∀ m < rl.length, KdMatch rl sl m → ∃ (g : Nat) (hg : g < ks.length)
        (p : Nat), m ∈ (kdGs index.groups.val).getD g [] ∧ ks[g].2.1 = p + 1 ∧
        kdSpanAt (kdKeyOf rl m) p = true ∧
        ((kdKeyOf rl m).length, p) ∉ (index.places.val.map kdPv).take s.2.val))
  · rintro ⟨fd, i⟩ ⟨hi, hs1, hs2⟩
    simp only at hi hs1 hs2 ⊢
    unfold eval.keyed.find_row_loop.body
    cases fd with
    | some m =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨hs1, fun h => by cases h⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hs2' := hs2 rfl
      by_cases hlt : i < alloc.vec.Vec.len index.places
      · simp only [hlt, ↓reduceIte]
        have hlt' : i.val < index.places.val.length := by scalar_tac
        step as ⟨len, p, hq⟩
        have hqi : (index.places.val.map kdPv)[i.val]'(by simpa using hlt') = (len.val, p.val) := by
          simp only [List.getElem_map, kdPv]
          rw [← hq]
        have hplt : p.val < len.val := by
          have := HP.lt _ (List.getElem_mem (l := index.places.val.map kdPv) (by simpa using hlt'))
          rw [hqi] at this; exact this
        have htake : (index.places.val.map kdPv).take (i.val + 1) =
            (index.places.val.map kdPv).take i.val ++ [(len.val, p.val)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt'), hqi]; simp
        refine spec_bind (Pₘ := fun found1 =>
          (∀ m, found1 = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
          (found1 = none → ∀ m < rl.length, KdMatch rl sl m → ∃ (g : Nat) (hg : g < ks.length)
            (p : Nat), m ∈ (kdGs index.groups.val).getD g [] ∧ ks[g].2.1 = p + 1 ∧
            kdSpanAt (kdKeyOf rl m) p = true ∧
            ((kdKeyOf rl m).length, p) ∉ (index.places.val.map kdPv).take (i.val + 1)))
          ?_ ?_
        · by_cases hlen : len = Slice.len keys
          · simp only [hlen, ↓reduceIte]
            have hlen' : len.val = keys.val.length := by rw [hlen]; simp
            have hpk : p.val < keys.val.length := by omega
            obtain ⟨_, hxp⟩ := kd_forall₂_getElem hkeys (j := p.val) (by simpa using hpk)
            simp only [List.getElem_map] at hxp
            obtain ⟨_, hsp⟩ := kd_forall₂_getElem hsc (j := p.val) (by omega)
            step as ⟨y, hy⟩
            have hy' : ValueRep nodes heap y.val xs[p.val] := by rw [hy]; exact hxp
            step with kd_sc_kind_spec heap y xs[p.val] nodes hy' as ⟨o, ho⟩
            rw [hsp] at ho
            cases o with
            | none => simp at ho
            | some kind =>
              simp only [Option.map_some, Option.some.injEq] at ho
              simp only
              rw [HeapSpec.lift_ok, bind_ok]
              have hr1 : (Array.to_slice (Array.make 1#usize [p])).val.map (·.val) =
                  (List.range keys.val.length).filter (fun k => k == p.val) := by
                rw [kd_filter_range_beq hpk]
                rfl
              step with kd_hash_points_spec heap keys (Array.to_slice (Array.make 1#usize [p]))
                (fun k => k == p.val) nodes xs hkeys hr1 as ⟨h, hh⟩
              step as ⟨i4, hi4⟩
              step with kd_match_in_chain_spec heap rows vs rl hrows index ks H hsort (h, i4, kind)
                keys xs hkeys ksl sl hks hsc (fun _ => ⟨by simp only; omega, fun _ => by
                  simp only; rw [ho]; simp only [hi4, Nat.add_sub_cancel]⟩) hD as ⟨found1, hg1, hg2⟩
              refine ⟨hg1, fun hfn m hm hmm => ?_⟩
              obtain ⟨g, hg, p', hmg, hgp, hspan, hnot⟩ := hs2' m hm hmm
              refine ⟨g, hg, p', hmg, hgp, hspan, ?_⟩
              rw [htake, List.mem_append, List.mem_singleton]
              rintro (hin | heq)
              · exact hnot hin
              · obtain ⟨hl1, hp1⟩ := Prod.mk.inj heq
                -- the row is in the chain of the key that was looked up
                obtain ⟨-, -, -, hk⟩ := hgroupOf m hm hmm
                have hkey := H.key g hg m hmg
                have ht : KdTag (kdKeyOf rl m) (p' + 1) ks[g].2.2 := by rw [← hgp]; exact hkey.2
                obtain ⟨hpm, l, hi', hsh, hst, hkl', huniq⟩ := kd_tag_span ht
                have hh' := kd_match_hash hg hkey hk hmm keys xs hkeys hsc (fun k => k == p.val)
                  (fun k hk' => by
                    cases hsa : kdSpanAt (kdKeyOf rl m) k
                    · simp only [beq_eq_false_iff_ne, ne_eq]
                      intro hkp; rw [hkp, ← hp1, hspan] at hsa; cases hsa
                    · simp [huniq k hsa, hp1]) h hh
                have hkind : scKind l = kind.val := by
                  obtain ⟨_, hmp⟩ := kd_forall₂_getElem hmm hpm
                  rw [kd_partMatches_shape, hsh] at hmp
                  have h1 : scKind l = scKind sl[p'] :=
                    kd_sc_cmp_isSome.mp (by rcases hmp.1 with h1 | h1 <;> rw [h1] <;> rfl)
                  rw [h1, ho]
                  simp only [hp1]
                have hgc : g ∈ kdChain ks (kdTv (h, i4, kind)) := by
                  rw [kd_chain_mem, kd_gk_mem]
                  refine ⟨hg, ?_⟩
                  simp only [kdTv]
                  ext
                  · exact hh'.symm
                  · simp only; rw [hgp, hi4, hp1]
                  · simp only; rw [← hkl', hkind]
                exact hg2 hfn g hgc m hmg hmm
          · simp only [hlen, ↓reduceIte]
            apply (spec_ok _).mpr
            refine ⟨fun m h => (by cases h), fun _ m hm hmm => ?_⟩
            obtain ⟨g, hg, p', hmg, hgp, hspan, hnot⟩ := hs2' m hm hmm
            refine ⟨g, hg, p', hmg, hgp, hspan, ?_⟩
            rw [htake, List.mem_append, List.mem_singleton]
            rintro (hin | heq)
            · exact hnot hin
            · obtain ⟨hl1, -⟩ := Prod.mk.inj heq
              apply hlen
              apply UScalar.eq_of_val_eq
              have : (kdKeyOf rl m).length = sl.length := hmm.length_eq
              rw [Slice.len_val]
              simp only [Slice.length]
              omega
        · intro found1 ⟨hg1, hg2⟩
          step as ⟨i3, hi3⟩
          refine ⟨by omega, hg1, fun h => ?_, ?_⟩
          · rw [hi3]; exact hg2 h
          · cases found1 with
            | none => simp only [Option.isNone_none, ↓reduceIte]; omega
            | some m => simp
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hie : i.val = index.places.val.length := by scalar_tac
        refine ⟨fun m h => (by cases h), fun _ m hm hmm => ?_⟩
        obtain ⟨g, hg, p', hmg, -, hspan, hnot⟩ := hs2' m hm hmm
        have hK : m ∈ kdKeptUpto rl rows.val.length :=
          kd_keptUpto_mem.mpr ⟨by omega, kd_kept_of_match hm hmm⟩
        apply hnot
        rw [hie, ← List.length_map (f := kdPv), List.take_length]
        exact HP.mem m hK p' hspan
  · refine ⟨by simp, hf1, fun h m hm hmm => ?_⟩
    obtain ⟨g, hg, p, hmg, hgp, hspan⟩ := hinit h m hm hmm
    exact ⟨g, hg, p, hmg, hgp, hspan, by simp⟩


/-! ## `lookup_out` -/

theorem kd_lookup_unique (rl : List (Instance × List Value)) (hD : Distinct rl) (sl : List Sc)
    (x y : Instance × List Value) (hx : x ∈ rl) (hy : y ∈ rl)
    (mx : List.Forall₂ partMatches x.2 sl) (my : List.Forall₂ partMatches y.2 sl) : x = y := by
  by_contra hne
  have : Std.Symm (fun r s : Instance × List Value => ¬ Conflict r.2 s.2) :=
    ⟨fun a b h hc => h (kd_conflict_symm hc)⟩
  exact (List.Pairwise.forall hD hx hy hne) ⟨sl, mx, my⟩

/-- The instance that `lookupOut` chooses is that of a row that matches. -/
theorem kd_lookup_choose (rl : List (Instance × List Value)) (hD : Distinct rl) (sl : List Sc)
    (m : Nat) (I : Instance) (ks0 : List Value) (hrl : rl[m]? = some (I, ks0))
    (hm : KdMatch rl sl m) :
    ∃ hh : (∃ r, ∃ key, (r, key) ∈ rl ∧ List.Forall₂ partMatches key sl), hh.choose = I := by
  have hmem : (I, ks0) ∈ rl := List.mem_of_getElem? hrl
  have hmatch : List.Forall₂ partMatches ks0 sl := by
    unfold KdMatch kdKeyOf at hm; rw [hrl] at hm; exact hm
  have hh : ∃ r, ∃ key, (r, key) ∈ rl ∧ List.Forall₂ partMatches key sl := ⟨I, ks0, hmem, hmatch⟩
  refine ⟨hh, ?_⟩
  obtain ⟨hc1, hc2⟩ := hh.choose_spec.choose_spec
  have := kd_lookup_unique rl hD sl _ _ hc1 hmem hc2 hmatch
  exact (Prod.mk.inj this).1

theorem kd_lookup_none (rl : List (Instance × List Value)) (sl : List Sc)
    (h : ∀ m < rl.length, ¬ KdMatch rl sl m) :
    ¬ (∃ r, ∃ key, (r, key) ∈ rl ∧ List.Forall₂ partMatches key sl) := by
  rintro ⟨r, key, hmem, hm⟩
  obtain ⟨m, hml, hrm⟩ := List.getElem_of_mem hmem
  apply h m hml
  unfold KdMatch kdKeyOf
  rw [List.getElem?_eq_getElem hml, hrm]
  exact hm

theorem kd_slice_tail_spec (vs : Slice Usize) (h : 1 ≤ vs.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := 1#usize, «end» := Slice.len vs } vs
      ⦃ keys => keys.val = vs.val.drop 1 ⦄ := by
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hcond : (1#usize) ≤ Slice.len vs ∧ Slice.len vs ≤ Slice.length vs := by
    constructor
    · scalar_tac
    · scalar_tac
  rw [ite_eq_left hcond, spec_ok]
  simp [Slice.from_val, List.slice]

/-- THE SPEC of `lookup_out`: the instance of the row of the table whose key matches the values,
or the violation `match_`. The table has distinct rows with a range at most at the last place
of their keys, as its type says. -/
theorem kd_lookup_out_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hxl : xs.length ≤ Usize.max / 8)
    (hD : ∀ rows vs', xs = .keyed rows :: vs' → Distinct rows)
    (hlast : ∀ rows vs', xs = .keyed rows :: vs' → ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2) :
    eval.keyed.lookup_out ctx heap frame vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 3 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (lookupOut c Φ xs) ⦄ := by
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hpe.2.2.1
  have hroomH : HeapStepRoom heap := hpe.2.2.2.2.1
  have hsm : CellsSmall heap := hpe.2.2.2.2.2.1
  have hlen : heap.cells.val.length + 2 < Usize.max := by have := hroomH.slack; omega
  have hgrew0 : Grew ctx.program.exprs.nodes.val heap heap 3 := (Grew.refl hwf).mono (by omega)
  unfold eval.keyed.lookup_out
  step as ⟨b, hb⟩
  cases xs with
  | nil =>
    have h0 : vs.val = [] := by
      have := hvs.length_eq; simpa using this
    have hb' : b = true := by rw [hb]; simp [h0]
    simp only [hb', ↓reduceIte, spec_ok]
    exact ⟨hgrew0, trivial⟩
  | cons x xs' =>
    have hl1 : vs.val.length = xs'.length + 1 := by simpa using hvs.length_eq
    have hb' : b = false := by
      have : ¬ (vs.length = 0) := by
        show ¬ vs.val.length = 0
        omega
      simpa [this] using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    step as ⟨i0, hi0⟩
    have hv0 : ValueRep ctx.program.exprs.nodes.val heap i0.val x := by
      obtain ⟨_, h⟩ := kd_forall₂_getElem hvs (j := 0) (by simp [hl1])
      simpa [hi0] using h
    have hbd : i0.val < heap.cells.val.length := by
      cases hv0 with
      | bool h | num h _ _ | amt h _ _ _ | text h _ _ | range h _ _ | list h _ _ | inst h _
        | keyed h _ _ _ =>
        exact (List.getElem?_eq_some_iff.mp h).1
    step as ⟨c0, hc0⟩
    cases hv0 with
    | bool h =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | num h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | amt h _ _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | text h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | range h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | list h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | inst h _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | @keyed _ sp sv rl h hs hsv hr =>
      have hcell := (List.getElem?_eq_some_iff.mp h).2
      rw [hcell] at hc0
      subst hc0
      dsimp only
      have hDl : Distinct rl := hD rl xs' rfl
      have hll : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2 := hlast rl xs' rfl
      step with kd_slice_tail_spec vs (by omega) as ⟨keys, hkeys⟩
      have hkv : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap)
          (keys.val.map (·.val)) xs' := by
        rw [hkeys]
        have := kd_forall₂_drop hvs 1
        simpa [List.map_drop] using this
      have hkmax := keys.property
      step with kd_scalars_of_loop_spec heap keys xs' hkv
        (alloc.vec.Vec.new primitives.Sc) [] .nil 0#usize (by simp)
        (by simp [alloc.vec.Vec.new]) as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        simp only [List.drop_zero] at ho
        simp only [lookupOut, ho, Option.map_none]
        exact ⟨hgrew0, trivial⟩
      | some ks =>
        obtain ⟨t, ht, hks⟩ := ho
        simp only [List.drop_zero, List.nil_append] at ht hks
        dsimp only
        -- the index of the table
        have hLA : LookupsAgree heap := hwf.lookups
        obtain ⟨j, L, rs, ws, hkj, hLj, hrs, hws, hki⟩ := hLA.2.2 i0.val sp sv h
        step with TableSpec.get_spec heap.lookup_of (i0, 0#usize, 0#usize) hLA.1 as ⟨o1, ho1⟩
        rw [hkj] at ho1
        cases o1 with
        | none => simp at ho1
        | some at0 =>
          simp only [Option.map_some, Option.some.injEq] at ho1
          dsimp only
          have hjl : j < heap.lookups.val.length := (List.getElem?_eq_some_iff.mp hLj).1
          step as ⟨ki, hki'⟩
          have hkiL : ki = L := by
            have hL2 := hLj
            rw [← ho1, List.getElem?_eq_getElem (by omega)] at hL2
            rw [hki']
            exact Option.some.inj hL2
          subst hkiL
          rw [hrs, bind_ok, hws, bind_ok]
          obtain ⟨rs', hrs', hrsv⟩ := spec_imp_exists (rows_of_spec heap sp hs)
          rw [hrs] at hrs'
          obtain rfl := Result.ok_injective hrs'
          obtain ⟨ws', hws', hwsv⟩ := spec_imp_exists (ids_of_spec heap sv hsv)
          rw [hws] at hws'
          obtain rfl := Result.ok_injective hws'
          have hr1 : RowsRep ctx.program.exprs.nodes.val heap (ws.val.map (·.val)) rs.val rl := by
            rw [hrsv, hwsv]; exact hr
          have hsmall : rs.val.length ≤ Usize.max / 64 := by
            have := hsm _ (List.mem_of_getElem? h)
            simp only [CellSmall] at this
            rw [hrsv, HeapSpec.spanOf_length hs]
            exact this.1
          have hroom : rs.val.length + 2 ≤ Usize.max := by
            have : 4294967295 ≤ Usize.max := by scalar_tac
            omega
          obtain ⟨L', hL', hidx⟩ := spec_imp_exists
            (kd_keyed_index_spec heap rs ws rl hr1 hll hroom)
          rw [hki] at hL'
          obtain rfl := Result.ok_injective hL'
          have hsc := kd_mapM_scOf ht
          step with kd_find_row_spec heap rs ws rl hr1 ki hidx keys xs' hkv
            (alloc.vec.Vec.deref ks) t (by simpa [s1_deref_val] using hks) hsc hDl
            as ⟨found, hf1, hf2⟩
          simp only [lookupOut, ht, Option.map_some]
          cases found with
          | none =>
            dsimp only
            step with kd_copy_ids_spec keys as ⟨v1, hv1⟩
            have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
                (eval.heap.Requirement.Match v1) (.match_ xs') := by
              show List.Forall₂ _ (ids v1) xs'
              unfold ids
              rw [hv1]
              exact hkv
            obtain ⟨o1, heap1, hr1', hg1, hout⟩ := kdRaise1_proof ctx heap c frame Φ _ _ hpe hΦ hreq
              (by
                simp only [List.length_cons] at hxl
                simp only [HeapSpec.ReqSmall, HeapSpec.reqValueLens, List.mem_singleton, forall_eq]
                omega)
            rw [hr1']
            refine spec_bind (Pₘ := fun x => x = (o1, heap1)) ((spec_ok _).mpr rfl) ?_
            intro x hx
            subst hx
            apply (spec_ok _).mpr
            rw [dite_eq_right (kd_lookup_none rl t (hf2 rfl))]
            exact ⟨hg1, (show OutcomeRep _ _ _ _ from hout)⟩
          | some row =>
            obtain ⟨hrow, hmatch⟩ := hf1 row rfl
            dsimp only
            step as ⟨r1, hr1'⟩
            obtain ⟨I, ks0, hrl, hI, -, -⟩ := kd_rowsRep_get hr1 row.val hrow
            step with value_inst_spec heap r1.instance I hwf (by omega) (by rw [hr1']; exact hI)
              as ⟨i1, heap1, hg1, hv1⟩
            obtain ⟨hh, hch⟩ := kd_lookup_choose rl hDl t row.val I ks0 hrl hmatch
            rw [dite_eq_left hh, hch]
            exact ⟨hg1.mono (by omega), (show OutcomeRep _ _ _ _ from .val hv1)⟩

end Lemma.Proofs
