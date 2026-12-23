module
public import Proofs.Steps.KeyedProbe
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.KeyedIndex

/-! `lookup_out` of `engine/src/core/eval/keyed.rs` against `lookupOut`: the row is found through the
index of the table (`KdIdx`), which the heap keeps for every table cell (`LookupsAgree`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir
open Lemma.Link.Merge Ir.Execution

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M}

theorem kd_key_matches_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (ks : Slice Usize) (sl : List Sc) (hks : List.Forall₂ (ScalarAt nodes heap) ks.val sl)
    (ok1 : Bool) (i : Usize) (hi : i.val ≤ key.val.length)
    (hl : ok1 = true → key.val.length = ks.val.length)
    (live : c.Live 0 prior state) :
    eval.keyed.key_matches_loop c.limbs heap key ks state ok1 i ⦃ out => c.Post 0 prior (fun r =>
      (r = true ↔ (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val)))) out ⦄ := by
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  unfold eval.keyed.key_matches_loop
  apply loop.spec_decr_nat
    (measure := fun (q : M × Bool × Usize) => if q.2.1 = true then key.val.length - q.2.2.val + 1 else 0)
    (inv := fun t => c.Live 0 prior t.1 ∧ let q := t.2; q.2.val ≤ key.val.length ∧ (q.1 = true → key.val.length = ks.val.length) ∧
      ((q.1 = true ∧ List.Forall₂ partMatches (kv.drop q.2.val) (sl.drop q.2.val)) ↔
        (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))))
  · rintro ⟨s0, o, j⟩ ⟨cur, hj, hlo, hiff⟩
    simp only at hj hlo hiff ⊢
    unfold eval.keyed.key_matches_loop.body
    cases o with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨cur,?_⟩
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
        have hsr : ScalarAt nodes heap s sl[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hks (j := j.val) (by omega)
          simpa [hs] using h
        obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists
          (matches_value_spec hxr hsr cur)
        simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        cases res with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,SortHost.Post] using post
        | Ok b =>
        obtain ⟨paid,hb⟩ := post
        simp only [bind_ok]
        step as ⟨j', hj'⟩
        have hd1 : kv.drop j.val = kv[j.val] :: kv.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hd2 : sl.drop j.val = sl[j.val] :: sl.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        refine ⟨paid, by omega, fun _ => hlen, ?_, ?_⟩
        · rw [← hiff, hj', hd1, hd2, List.forall₂_cons]
          simp only [hb, true_and]
        · cases b <;> simp
          omega
      · have hlt' : ¬ j.val < key.val.length := by simpa [Slice.len_val] using hlt
        simp only [spec_ok]
        have h1 : kv.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        have h2 : sl.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨cur,?_⟩
        rw [← hiff, h1, h2]
        simp
  · exact ⟨live, hi, hl, Iff.rfl⟩

theorem kd_key_matches_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (ks : Slice Usize) (sl : List Sc) (hks : List.Forall₂ (ScalarAt nodes heap) ks.val sl)
    (live : c.Live 0 prior state) :
    eval.keyed.key_matches c.limbs heap key ks state ⦃ out => c.Post 0 prior (fun r => (r = true ↔ List.Forall₂ partMatches kv sl)) out ⦄ := by
  unfold eval.keyed.key_matches
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  refine spec_mono (kd_key_matches_loop_spec heap key kv hk ks sl hks _ 0#usize (by simp) ?_ live) ?_
  · intro h
    simp only [Slice.len, decide_eq_true_eq] at h
    have := congrArg Aeneas.Std.UScalar.val h
    simpa using this
  · rintro ⟨r,t⟩ hr
    cases r with
    | Err reason => exact hr
    | Ok value =>
    obtain ⟨live',rel⟩ := hr
    refine ⟨live',?_⟩
    simp only
    rw [rel]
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
      exact ⟨Or.inr (Lemma.Ir.Sc.cmp_self lb), (kd_shape_span hsb).1⟩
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
    (ks : Slice Usize) (sl : List Sc) (hks : List.Forall₂ (ScalarAt nodes heap) ks.val sl)
    (live : c.Live 0 prior state) :
    eval.keyed.match_in_group c.limbs heap rows vs members ks state ⦃ out => c.Post 0 prior (fun r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val)) out ⦄ := by
  unfold eval.keyed.match_in_group
  step as ⟨b, hb⟩
  cases b with
  | true =>
    have h0 : members.val = [] := by
      have : members.length = 0 := by simpa using hb
      exact List.length_eq_zero_iff.mp (by simpa using this)
    simp only [↓reduceIte, spec_ok]
    refine ⟨live,fun m h => (by cases h), fun _ m hm' => ?_⟩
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
    obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists
      (kd_key_matches_spec heap s (kdKeyOf rl f.val) hs ks sl hks live)
    simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases res with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,SortHost.Post] using post
    | Ok b1 =>
    obtain ⟨paid,hb1⟩ := post
    simp only [bind_ok]
    cases b1 with
    | true =>
      simp only [↓reduceIte]
      apply (spec_ok _).mpr
      refine ⟨paid,fun m hm' => ?_, fun h => by cases h⟩
      obtain rfl := Option.some.inj hm'
      exact ⟨hfl, hb1.mp rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply (spec_ok _).mpr
      refine ⟨paid,fun m h => (by cases h), fun _ m hm' hmm => ?_⟩
      have hf' : List.Forall₂ partMatches (kdKeyOf rl f.val) sl :=
        kd_match_of_same (hsame m hm' f hfm) hmm (fun k _ _ hk => by
          rw [hnone m hm' k] at hk; cases hk)
      have := hb1.mpr hf'
      cases this

/-- The sorted first coordinate excludes the suffix above the query. If it is
the only range, distinctness also excludes every candidate before the predecessor. -/
theorem kd_upper_bound_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (hm : ∀ m ∈ members.val, m.val < rows.val.length) (hnd : (members.val.map (·.val)).Nodup)
    (p : Usize) (K : Nat) (multiple : Bool)
    (htag : ∀ m ∈ members.val, ∃ (hp : p.val < (kdKeyOf rl m.val).length) (l hi : Sc),
      kdShapeOf (kdKeyOf rl m.val)[p.val] = .span l hi ∧ kdSt rl p.val m.val = l ∧
      scKind l = K ∧ (multiple = false → ∀ k, kdSpanAt (kdKeyOf rl m.val) k = true → k = p.val))
    (hsame : ∀ m ∈ members.val, ∀ m' ∈ members.val,
      KdSamePts (kdSpanAt (kdKeyOf rl m.val)) (kdKeyOf rl m.val) (kdKeyOf rl m'.val))
    (hsort : KdSortedBy rl p.val (members.val.map (·.val)))
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (sl : List Sc)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hp : p.val < keys.val.length)
    (hkind : ∀ h : p.val < sl.length, scKind sl[p.val] = K) (hD : Distinct rl) (live : c.Live 0 prior state) :
    eval.keyed.span_upper_bound c.limbs heap rows vs members keys p state ⦃ out =>
      c.Post 0 prior (fun lo => lo.val ≤ members.val.length ∧
      ∀ (j : Nat) (hj : j < members.val.length), KdMatch rl sl members.val[j].val →
        j < lo.val ∧ (multiple = false → j + 1 = lo.val)) out ⦄ := by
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
    obtain ⟨hpj, l, hi, hsh, hst, -, -⟩ := htag _ (List.getElem_mem hj)
    obtain ⟨_, hpm⟩ := kd_forall₂_getElem hmj hpj
    rw [kd_partMatches_shape, hsh] at hpm
    rw [hst] at hgt
    exact kd_scLE_not_gt hpm.1 hgt
  let x := xs[p.val]
  let v := sl[p.val]
  have hxv : scOf x = some v := hxv
  have hkind := hkind hpl
  have hmax := members.property
  have hkd : ∀ (j : Nat) (hj : j < members.val.length),
      scKind (kdSt rl p.val members.val[j].val) = K := by
    intro j hj
    obtain ⟨-, l, hi, -, hst, hk, -⟩ := htag _ (List.getElem_mem hj)
    rw [hst, hk]
  have hsrt : ∀ (a b : Nat) (ha : a < members.val.length) (hb : b < members.val.length), a < b →
      ScLE (kdSt rl p.val members.val[a].val) (kdSt rl p.val members.val[b].val) := by
    intro a b ha hb hab
    have := hsort a b hab (by simpa using hb)
    simp only [List.getElem_map] at this
    exact kd_sc_le_of_not_gt (by rw [hkd a ha, hkd b hb]) this
  unfold eval.keyed.span_upper_bound eval.keyed.span_upper_bound_loop
  apply loop.spec_decr_nat (measure := fun (s : M × Usize × Usize) => s.2.2.val - s.2.1.val)
    (inv := fun t => c.Live 0 prior t.1 ∧ let s := t.2; s.1.val ≤ s.2.val ∧ s.2.val ≤ members.val.length ∧
      (∀ (j : Nat) (hj : j < members.val.length), j < s.1.val →
        ScLE (kdSt rl p.val members.val[j].val) v) ∧
      (∀ (j : Nat) (hj : j < members.val.length), s.2.val ≤ j →
        Sc.cmp (kdSt rl p.val members.val[j].val) v = some .gt))
  · rintro ⟨st0, lo, hi⟩ ⟨cur,hlh, hhn, hbel, hhi⟩
    simp only at hlh hhn hbel hhi ⊢
    unfold eval.keyed.span_upper_bound_loop.body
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
      obtain ⟨hpl, l, hi', hsh, hst, hkl, -⟩ := htag mm hmmem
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
      obtain ⟨o,_,cmp,ho⟩ := s1_op_cmp_checked heap start y w x nodes hw hy'
      obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists
        (SortHost.comparison cur cmp)
      simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post] using post
      | Ok z =>
      obtain ⟨paid,heq⟩ := post
      simp only [bind_ok]
      subst z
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
            simp only [bind_ok, uncurry, ↓reduceIte, spec_ok]
            refine ⟨paid, by omega, by omega, hbel, fun j hj hjm => ?_, by omega⟩
            rcases Nat.lt_or_eq_of_le hjm with hjm | hjm
            · have h1 := hsrt mid.val j hmn hj hjm
              rw [hmidst] at h1
              exact kd_sc_gt_of_lt (kd_sc_lt_le (kd_sc_lt_of_gt hcv) h1)
            · subst hjm; rw [hmidst]; exact hcv
          | Less =>
            have hc' : c' = .lt := by cases c' <;> simp_all [KdOptOrd, OrderingRep]
            subst hc'
            simp only [bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]
            step as ⟨lo1, hlo1⟩
            refine ⟨paid, by omega, hhn, fun j hj hjl => ?_, hhi, by omega⟩
            rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by omega) with hjm | hjm
            · have h1 := hsrt j mid.val hj hmn hjm
              rw [hmidst] at h1
              exact kd_sc_le_trans h1 (Or.inl hcv)
            · subst hjm; rw [hmidst]; exact Or.inl hcv
          | Equal =>
            have hc' : c' = .eq := by cases c' <;> simp_all [KdOptOrd, OrderingRep]
            subst hc'
            simp only [bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]
            step as ⟨lo1, hlo1⟩
            refine ⟨paid, by omega, hhn, fun j hj hjl => ?_, hhi, by omega⟩
            rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by omega) with hjm | hjm
            · have h1 := hsrt j mid.val hj hmn hjm
              rw [hmidst] at h1
              exact kd_sc_le_trans h1 (Or.inr hcv)
            · subst hjm; rw [hmidst]; exact Or.inr hcv
    · simp only [hlt, ↓reduceIte]
      have : lo.val = hi.val := by scalar_tac
      have hgt : ∀ (j : Nat) (hj : j < members.val.length), lo.val ≤ j →
          Sc.cmp (kdSt rl p.val members.val[j].val) v = some .gt :=
        fun j hj hjl => hhi j hj (by omega)
      have hbelow : ∀ (j : Nat) (hj : j < members.val.length), KdMatch rl sl members.val[j].val →
          j < lo.val := by
        intro j hj hmj
        by_contra hc
        exact hmatch j hj hmj (hgt j hj (by omega))
      apply (spec_ok _).mpr
      refine ⟨cur,by omega,fun j hj hmj => ⟨hbelow j hj hmj,fun single => ?_⟩⟩
      have hjl := hbelow j hj hmj
      by_contra ne
      let t := lo.val - 1
      have hjt : j < t := by omega
      have htn : t < members.val.length := by omega
      let mt := members.val[t]
      have hmt : mt = members.val[t] := rfl
      have hmtm : mt ∈ members.val := List.getElem_mem htn
      have hmtr := hm mt hmtm
      obtain ⟨hpj, lj, hj', hshj, hstj, hkj, hspj⟩ := htag _ (List.getElem_mem hj)
      obtain ⟨hpt, lt, ht', hsht, hstt, hkt, -⟩ := htag mt hmtm
      obtain ⟨_, hpm⟩ := kd_forall₂_getElem hmj hpj
      rw [kd_partMatches_shape, hshj] at hpm
      have hsrt := hsort j t hjt (by simpa using htn)
      simp only [List.getElem_map] at hsrt
      rw [← hmt, hstj, hstt] at hsrt
      have hle : ScLE lj lt := kd_sc_le_of_not_gt (by rw [hkj, hkt]) hsrt
      have hlt : Sc.cmp lt hj' = some .lt := by
        have h2 := hbel t htn (by omega)
        rw [← hmt, hstt] at h2
        exact kd_sc_le_lt h2 hpm.2
      have hC := kd_spans_conflict hmj hpj hshj hpt hsht (hspj single)
        (hsame _ (List.getElem_mem hj) mt hmtm) hle hlt
      have hne : members.val[j].val ≠ mt.val := by
        intro he
        have hj2 : (members.val.map (·.val))[j]'(by simpa using hj) =
            (members.val.map (·.val))[t]'(by simpa using htn) := by
          simp only [List.getElem_map]; rw [he, hmt]
        have := (hnd.getElem_inj_iff).mp hj2
        omega
      exact kd_distinct_ne hD hne (by have := hm _ (List.getElem_mem hj); omega)
        (by omega) hC
  · exact ⟨live, by simp, by simp, fun j hj h => absurd h (by simp),
      fun j hj h => absurd hj (by simp at h; omega)⟩



/-- Composite lookup checks the candidate prefix backwards. Single ranges
stop after the predecessor. The first failed allocation stops either search. -/
theorem kd_match_in_spans_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (hm : ∀ m ∈ members.val, m.val < rows.val.length) (hnd : (members.val.map (·.val)).Nodup)
    (p : Usize) (K : Nat) (multiple : Bool)
    (htag : ∀ m ∈ members.val, ∃ (hp : p.val < (kdKeyOf rl m.val).length) (l hi : Sc),
      kdShapeOf (kdKeyOf rl m.val)[p.val] = .span l hi ∧ kdSt rl p.val m.val = l ∧
      scKind l = K ∧ (multiple = false → ∀ k, kdSpanAt (kdKeyOf rl m.val) k = true → k = p.val))
    (hsame : ∀ m ∈ members.val, ∀ m' ∈ members.val,
      KdSamePts (kdSpanAt (kdKeyOf rl m.val)) (kdKeyOf rl m.val) (kdKeyOf rl m'.val))
    (hsort : KdSortedBy rl p.val (members.val.map (·.val)))
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (sl : List Sc)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hp : p.val < keys.val.length)
    (hkind : ∀ h : p.val < sl.length, scKind sl[p.val] = K) (hD : Distinct rl) (live : c.Live 0 prior state) :
    eval.keyed.match_in_spans c.limbs heap rows vs members keys (p,multiple) state ⦃ out => c.Post 0 prior (fun r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val)) out ⦄ := by
  unfold eval.keyed.match_in_spans
  obtain ⟨⟨result,start⟩,call,post⟩ := spec_imp_exists (kd_upper_bound_spec
    heap rows vs rl hrows members hm hnd p K multiple htag hsame hsort keys xs hkeys sl hsc hp hkind hD live)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using post
  | Ok lo =>
  obtain ⟨ready,limit,below⟩ := post
  simp only [bind_ok]
  unfold eval.keyed.match_in_spans_loop
  apply loop.spec_decr_nat (measure := fun (s : M × Option Usize × Usize) => s.2.2.val)
    (inv := fun s => c.Live 0 prior s.1 ∧ s.2.2.val ≤ lo.val ∧
      match s.2.1 with
      | some m => m.val < rows.val.length ∧ KdMatch rl sl m.val
      | none => ∀ j (hj : j < members.val.length), KdMatch rl sl members.val[j].val → j < s.2.2.val)
  · rintro ⟨st,found,remaining⟩ ⟨cur,small,valid⟩
    simp only at small valid ⊢
    unfold eval.keyed.match_in_spans_loop.body
    cases found with
    | some m =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,spec_ok]
      exact ⟨cur,fun m' eq => by cases eq; exact valid,fun h => by cases h⟩
    | none =>
    have done (stop : ¬ (remaining > 0#usize ∧ (multiple = true ∨ remaining = lo))) :
        ∀ m ∈ members.val, ¬ KdMatch rl sl m.val := by
      intro m hmem matchRow
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hmem
      have lt := valid j hj matchRow
      apply stop
      refine ⟨by scalar_tac,?_⟩
      by_cases many : multiple = true
      · exact Or.inl many
      have := (below j hj matchRow).2 (by simpa using many)
      exact Or.inr (UScalar.eq_of_val_eq (by omega))
    simp only [core.option.Option.is_none,Option.isNone_none,ite_true]
    by_cases check : remaining > 0#usize ∧ (multiple = true ∨ remaining = lo)
    · rw [ite_eq_left check.1]
      have combine {α : Type} (a b : α) :
          (if multiple = true then a else if remaining = lo then a else b) = a := by
        rcases check.2 with hm | he
        · simp [hm]
        · simp [he]
      rw [combine]
      have positive := check.1
      step as ⟨t, ht⟩
      have htn : t.val < members.val.length := by omega
      step as ⟨mt, hmt⟩
      have hmtm : mt ∈ members.val := by rw [hmt]; exact List.getElem_mem htn
      have hmtr := hm mt hmtm
      step as ⟨row, hrow⟩
      rw [hrow]
      step with kd_key_of_rep rows vs rl hrows mt.val hmtr as ⟨s, hs⟩
      obtain ⟨⟨res,st1⟩,check,post⟩ := spec_imp_exists
        (kd_key_matches_spec heap s (kdKeyOf rl mt.val) hs keys sl (scalar_ids hkeys hsc) cur)
      simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post] using post
      | Ok b =>
      obtain ⟨paid,hb⟩ := post
      simp only [bind_ok]
      cases b with
      | true =>
        simp only [ite_true,spec_ok]
        exact ⟨paid,by omega,⟨hmtr,hb.mp rfl⟩,by omega⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false,spec_ok]
        refine ⟨paid,by omega,?_,by omega⟩
        intro j hj matchRow
        have lt := valid j hj matchRow
        by_contra fail
        have eq : j = t.val := by omega
        subst j
        have := hb.mpr (by rw [hmt]; exact matchRow)
        cases this
    · have impossible := done check
      by_cases pos : remaining > 0#usize
      · have no := not_or.mp (fun h => check ⟨pos,h⟩)
        simp only [pos,no.1,no.2,Bool.false_eq_true,ite_true,ite_false,spec_ok]
        exact ⟨cur,fun m h => (by cases h),fun _ => impossible⟩
      · simp only [pos,ite_false,spec_ok]
        exact ⟨cur,fun m h => (by cases h),fun _ => impossible⟩
  · exact ⟨ready,le_rfl,fun j hj matchRow => (below j hj matchRow).1⟩

/-! ## The chain of a key -/

/-- The rows of a group of the index: rows of the table, each once, with the key of the group. -/
theorem kd_group_facts {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {n : Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl (kdKeptUpto rl n) gs ks nx firsts) {g : Nat}
    (hg : g < ks.length) :
    (∀ m ∈ gs.getD g [], m < n) ∧ (gs.getD g []).Nodup ∧
      ∀ m ∈ gs.getD g [], KdIndexedTag rl (kdKeyOf rl m) ks[g].2.1 ks[g].2.2 := by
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
    (hsort : ∀ (g : Nat) (hg : g < ks.length) (p : Nat), kdSpanOf rl ks[g] = some p →
      KdSortedBy rl p ((kdGs index.groups.val).getD g []))
    (key : Usize × Usize × Usize) (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (sl : List Sc)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl)
    (hspan : key.2.1.val ≠ 0 → ∃ p : Usize,
      (if key.2.2 ≥ 4#usize then do
          let i ← key.2.1 - 1#usize
          let positions ← index.multiple.index_usize i
          positions.index_usize 0#usize
        else key.2.1 - 1#usize) = ok p ∧
      kdSpanOf rl (kdTv key) = some p.val ∧ p.val < keys.val.length ∧
      ∀ h : p.val < sl.length, scKind sl[p.val] = key.2.2.val % 4)
    (hD : Distinct rl) (live : c.Live 0 prior state) :
    eval.keyed.match_in_chain c.limbs heap index rows vs key keys state ⦃ out => c.Post 0 prior (fun r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ g ∈ kdChain ks (kdTv key), ∀ m ∈ (kdGs index.groups.val).getD g [],
        ¬ KdMatch rl sl m)) out ⦄ := by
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
  have hgroup : ∀ {s₀}, c.Live 0 prior s₀ → ∀ g ∈ L, ∀ (members : Slice Usize),
      members.val.map (·.val) = (kdGs index.groups.val).getD g [] →
      (key.2.1 = 0#usize → eval.keyed.match_in_group c.limbs heap rows vs members keys s₀ ⦃ out => c.Post 0 prior (fun r =>
        (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
        (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val)) out ⦄) ∧
      (key.2.1 ≠ 0#usize → ∀ i1 : Usize, kdSpanOf rl (kdTv key) = some i1.val →
        eval.keyed.match_in_spans c.limbs heap rows vs members keys (i1,decide (key.2.2 ≥ 4#usize)) s₀ ⦃ out => c.Post 0 prior (fun r =>
        (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
        (r = none → ∀ m ∈ members.val, ¬ KdMatch rl sl m.val)) out ⦄) := by
    intro s₀ cur g hgL members hmv
    obtain ⟨hgk, hkg⟩ := hmemL g hgL
    obtain ⟨hlt, hnd, htag⟩ := kd_group_facts H hgk
    rw [← hmv] at hlt hnd htag
    have hm : ∀ m ∈ members.val, m.val < rows.val.length :=
      fun m hm => hlt m.val (List.mem_map_of_mem hm)
    have htag' : ∀ m ∈ members.val, KdIndexedTag rl (kdKeyOf rl m.val) key.2.1.val key.2.2.val := by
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
        rcases this with (⟨-, -, hall⟩ | ⟨p, -, -, -, hb, -⟩) | ⟨hb,-⟩
        · exact hall k
        · simp at hb
        · simp at hb
      exact kd_match_in_group_spec heap rows vs rl hrows members hm hsame hnone keys sl (scalar_ids hkeys hsc) cur
    · have h0' : key.2.1.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
      obtain ⟨position,_,hs,hpk,hkind⟩ := hspan h0'
      intro p hp
      have ep : p = position := UScalar.eq_of_val_eq (Option.some.inj (hp.symm.trans hs))
      subst position
      have hsrt : KdSortedBy rl p.val (members.val.map (·.val)) := by
        rw [hmv]
        apply hsort g hgk
        rw [hkg]
        exact hp
      refine kd_match_in_spans_spec heap rows vs rl hrows members hm hnd p (key.2.2.val % 4)
        (decide (key.2.2 ≥ 4#usize)) ?_ hsame hsrt keys xs hkeys sl hsc hpk hkind hD cur
      intro m hmem
      rcases htag' m hmem with tag | ⟨_,_,p',q,ps,v,l,r,decl,hv,shape,kind⟩
      · have small := tag.small
        simp only [kdSpanOf,kdTv,Nat.not_le.mpr small,h0',ite_false,Option.some.injEq] at hp
        rw [show key.2.1.val = p.val + 1 by omega] at tag
        obtain ⟨lt,l,r,shape,start,kind,unique⟩ := kd_tag_span tag
        exact ⟨lt,l,r,shape,start,by rw [Nat.mod_eq_of_lt small,kind],fun _ => unique⟩
      · have big : 4 ≤ key.2.2.val := by omega
        simp [kdSpanOf,kdTv,big,decl] at hp
        subst p'
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hv
        refine ⟨lt,l,r,by rw [eq]; exact shape,?_,?_,?_⟩
        · simp [kdSt,kd_part_eq lt,eq,shape,kdStart]
        · rw [kind,Nat.add_mod_right,Nat.mod_eq_of_lt (kd_scKind_lt l)]
        · intro no
          have : key.2.2 ≥ 4#usize := by scalar_tac
          simp [this] at no
  obtain ⟨k1, ki, k2⟩ := key
  unfold eval.keyed.match_in_chain_loop
  apply loop.spec_decr_nat
    (measure := fun (t : M × Option Usize × Option Usize) => let s := t.2;
      if s.2.isNone then (match s.1 with | none => 0 | some g => L.length - L.idxOf g.val) + 1
      else 0)
    (inv := fun t => c.Live 0 prior t.1 ∧ let s := t.2; match s.2 with
      | some m => m.val < rows.val.length ∧ KdMatch rl sl m.val
      | none => ∃ j ≤ L.length, s.1.map (·.val) = L[j]? ∧
          ∀ (j' : Nat) (hj' : j' < j) (hjl : j' < L.length),
            ∀ m ∈ (kdGs index.groups.val).getD L[j'] [], ¬ KdMatch rl sl m)
  · rintro ⟨s₀, at0, found⟩ ⟨cur,hinv⟩
    unfold eval.keyed.match_in_chain_loop.body
    cases found with
    | some m =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok] at hinv ⊢
      exact ⟨cur,fun m' hm' => by obtain rfl := Option.some.inj hm'; exact hinv, fun h => by cases h⟩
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
        refine ⟨cur,fun m h => (by cases h), fun _ g hg m hm => ?_⟩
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
        by_cases h0 : ki = 0#usize
        case' pos => simp only [h0,ite_true]
        case' neg =>
          obtain ⟨i1,posCall,hi1,-⟩ := hspan (fun h => h0 (UScalar.eq_of_val_eq (by simpa using h)))
          simp only at posCall
          simp only [h0,ite_false,posCall,bind_ok]
        all_goals
          step as ⟨v2, hv2⟩
          have hmv : (alloc.vec.Vec.deref v2).val.map (·.val) =
              (kdGs index.groups.val).getD g.val [] := by
            rw [deref_val]
            simp [kdGs, hv2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
          obtain ⟨hA,hB⟩ := hgroup cur g.val hgL (alloc.vec.Vec.deref v2) hmv
          first
          | guard_hyp h0 : ki = 0#usize
            obtain ⟨⟨res,s₁⟩,check,post⟩ := spec_imp_exists (hA h0)
          | obtain ⟨⟨res,s₁⟩,check,post⟩ := spec_imp_exists (hB h0 i1 hi1)
          simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          cases res with
          | Err reason =>
            simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,SortHost.Post] using post
          | Ok found1 =>
          obtain ⟨paid,hf1,hf⟩ := post
          simp only [bind_ok]
          have hf2 : found1 = none → ∀ m ∈ (kdGs index.groups.val).getD g.val [],
              ¬ KdMatch rl sl m := by
            intro eq m hm
            rw [← hmv] at hm
            obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
            exact hf eq m' hm'
          have hgn : g.val < index.next.val.length := by omega
          step as ⟨at1, hat1⟩
          cases found1 with
          | some m => exact ⟨paid,hf1 m rfl, by simp⟩
          | none =>
            have hnx := hnextL j hjL
            rw [← hgj, List.getElem?_eq_getElem hgn, ← hat1] at hnx
            simp only [Option.map_some, Option.some.injEq] at hnx
            refine ⟨paid,⟨j + 1, by omega, hnx, fun j' hj' hjl' => ?_⟩, ?_⟩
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
  · refine ⟨live,0, by omega, ?_, fun j' hj' => absurd hj' (by omega)⟩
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

/-- A direct range tag accounts for at most one position. -/
theorem KdTag.few {kv : List Value} {b c : Nat} (tag : KdTag kv b c) :
    (kdPositions kv).length ≤ 1 := by
  have sub : kdPositions kv ⊆ [b - 1] := by
    intro k hk
    have active := (List.mem_filter.mp hk).2
    rcases tag with ⟨_,_,none⟩ | ⟨p,v,l,r,hb,_,_,_,sole⟩
    · rw [none] at active; cases active
    · simp [hb,sole k active]
  exact ((List.nodup_range.filter _).subperm sub).length_le

theorem kd_intervals_sorted (rl : List (Instance × List Value)) :
    (kdIntervalsOf rl).Pairwise (· < ·) := List.pairwise_lt_range.sublist (List.filter_sublist)

/-- The probe may have a different width. Once its width covers the final
range position, hashing with the stored positions reads exactly the complement. -/
theorem kd_probe_filter {rl : List (Instance × List Value)} {n : Nat}
    (inside : ∀ p ∈ kdIntervalsOf rl, p < n) :
    kdIntervalsOf rl = (List.range n).filter (fun k => decide (k ∈ kdIntervalsOf rl)) := by
  have sorted := kd_intervals_sorted rl
  have right : ((List.range n).filter (fun k => decide (k ∈ kdIntervalsOf rl))).Pairwise (· < ·) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (sorted.imp Nat.le_of_lt) (right.imp Nat.le_of_lt)
  rw [List.perm_ext_iff_of_nodup (sorted.imp Nat.ne_of_lt) (right.imp Nat.ne_of_lt)]
  intro k
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun hk => ⟨inside k hk,hk⟩,And.right⟩

/-- A matching row occurs in exactly one of the index's nonempty groups. -/
theorem kd_match_group {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {n : Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl (kdKeptUpto rl n) gs ks nx firsts) (hn : n = rl.length)
    {sl : List Sc} (m : Nat) (hm : m < rl.length) (hmm : KdMatch rl sl m) :
    ∃ g < ks.length, m ∈ gs.getD g [] ∧ KdKept rl m := by
  have hk := kd_kept_of_match hm hmm
  have hK : m ∈ kdKeptUpto rl n := kd_keptUpto_mem.mpr ⟨by omega,hk⟩
  obtain ⟨l,hl,hml⟩ := List.mem_flatten.mp (H.perm.symm.subset hK)
  obtain ⟨g,hg,rfl⟩ := List.getElem_of_mem hl
  refine ⟨g,by rw [H.chain.len_ks]; exact hg,?_,hk⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hg,Option.getD_some]
  exact hml

/-- Exact and single-range probes. -/
theorem kd_find_simple_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (index : eval.keyed.KeyedIndex) (hidx : KdIdx nodes heap rows.val.length rl index)
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (sl : List Sc)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hD : Distinct rl) (live : c.Live 0 prior state) :
    eval.keyed.find_simple c.limbs heap index rows vs keys state ⦃ out => c.Post 0 prior (fun r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → (kdIntervalsOf rl).length ≤ 1 → ∀ m < rl.length, ¬ KdMatch rl sl m)) out ⦄ := by
  have simple : ∀ {kv : List Value} {b c : Nat}, (kdIntervalsOf rl).length ≤ 1 →
      KdIndexedTag rl kv b c → KdTag kv b c := by
    rintro kv b c few (tag | ⟨_,_,p,q,ps,_,_,_,decl,_⟩)
    · exact tag
    · simp [decl] at few
  obtain ⟨ks, H, hsort, ⟨_,HP⟩, -⟩ := hidx
  have hn := kd_rowsRep_length hrows
  have hxl : xs.length = keys.val.length := by simpa using hkeys.length_eq.symm
  have hsl : xs.length = sl.length := hsc.length_eq
  have hgroupOf := kd_match_group (sl := sl) H hn
  unfold eval.keyed.find_simple
  rw [HeapSpec.lift_ok, bind_ok]
  step with kd_hash_points_spec heap keys (Array.to_slice (Std.Array.empty Usize)) (fun _ => false)
    nodes xs hkeys (by simp [Array.to_slice, Std.Array.empty]) as ⟨h0, hh0⟩
  obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists
    (kd_match_in_chain_spec heap rows vs rl hrows index ks H hsort (h0, 0#usize, 0#usize)
      keys xs hkeys sl hsc (fun h => absurd rfl h) hD live)
  simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using post
  | Ok found =>
  obtain ⟨initial,hf1,hf2⟩ := post
  simp only [bind_ok]
  -- the rows that match and have no range are not in the chains left
  have hinit : found = none → (kdIntervalsOf rl).length ≤ 1 → ∀ m < rl.length, KdMatch rl sl m → ∃ (g : Nat) (hg : g < ks.length)
      (p : Nat), m ∈ (kdGs index.groups.val).getD g [] ∧ ks[g].2.1 = p + 1 ∧
      kdSpanAt (kdKeyOf rl m) p = true := by
    intro hfn few m hm hmm
    obtain ⟨g, hg, hmg, hk⟩ := hgroupOf m hm hmm
    have hkey := H.key g hg m hmg
    rcases simple few hkey.2 with ⟨hb, hc, hall⟩ | ⟨p, v, l, hi, hb, hv, hs, -, -⟩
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
  unfold eval.keyed.find_simple_loop
  apply loop.spec_decr_nat
    (measure := fun (t : M × Option Usize × Usize) => let s := t.2;
      if s.1.isNone then index.places.val.length - s.2.val + 1 else 0)
    (inv := fun t => c.Live 0 prior t.1 ∧ let s := t.2; s.2.val ≤ index.places.val.length ∧
      (∀ m, s.1 = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (s.1 = none → (kdIntervalsOf rl).length ≤ 1 → ∀ m < rl.length, KdMatch rl sl m → ∃ (g : Nat) (hg : g < ks.length)
        (p : Nat), m ∈ (kdGs index.groups.val).getD g [] ∧ ks[g].2.1 = p + 1 ∧
        kdSpanAt (kdKeyOf rl m) p = true ∧
        ((kdKeyOf rl m).length, p) ∉ (index.places.val.map kdPv).take s.2.val))
  · rintro ⟨s₀, fd, i⟩ ⟨cur,hi, hs1, hs2⟩
    simp only at hi hs1 hs2 ⊢
    unfold eval.keyed.find_simple_loop.body
    cases fd with
    | some m =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨cur,hs1, fun h => by cases h⟩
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
        by_cases hlen : len = Slice.len keys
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
            have small : kind.val < 4 := by rw [ho]; exact kd_scKind_lt _
            have tiny : ¬ kind ≥ 4#usize := by scalar_tac
            obtain ⟨pos,sub,eq⟩ := HeapSpec.usize_sub_ok (x := i4) (y := 1#usize) (by scalar_tac)
            have ep : pos = p := by apply UScalar.eq_of_val_eq; scalar_tac
            subst pos
            obtain ⟨⟨res,s₁⟩,check,post⟩ := spec_imp_exists
              (kd_match_in_chain_spec heap rows vs rl hrows index ks H hsort (h, i4, kind)
                keys xs hkeys sl hsc (fun _ => ⟨p,by simp only [tiny,ite_false,sub],
                  by simp [kdSpanOf,kdTv,Nat.not_le.mpr small,hi4], hpk,
                  fun _ => by simp only; rw [Nat.mod_eq_of_lt small,ho]⟩) hD cur)
            simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
            cases res with
            | Err reason =>
              simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from,SortHost.Post] using post
            | Ok found1 =>
            obtain ⟨paid,hg1,hg2⟩ := post
            simp only [bind_ok]
            step as ⟨i5, hi5⟩
            refine ⟨paid,by omega,hg1,fun hfn few m hm hmm => ?_,?_⟩
            · rw [hi5]
              obtain ⟨g, hg, p', hmg, hgp, hspan, hnot⟩ := hs2' few m hm hmm
              refine ⟨g, hg, p', hmg, hgp, hspan, ?_⟩
              rw [htake, List.mem_append, List.mem_singleton]
              rintro (hin | heq)
              · exact hnot hin
              · obtain ⟨hl1, hp1⟩ := Prod.mk.inj heq
                -- the row is in the chain of the key that was looked up
                obtain ⟨-, -, -, hk⟩ := hgroupOf m hm hmm
                have hkey := H.key g hg m hmg
                have ht : KdTag (kdKeyOf rl m) (p' + 1) ks[g].2.2 := by rw [← hgp]; exact simple few hkey.2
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
            · cases found1 with
              | none => simp only [Option.isNone_none, ↓reduceIte]; omega
              | some m => simp
        · simp only [hlen, ↓reduceIte]
          step as ⟨i3, hi3⟩
          refine ⟨cur,by omega,fun m h => (by cases h),fun _ few m hm hmm => ?_,by simp; omega⟩
          rw [hi3]
          obtain ⟨g, hg, p', hmg, hgp, hspan, hnot⟩ := hs2' few m hm hmm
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
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hie : i.val = index.places.val.length := by scalar_tac
        refine ⟨cur,fun m h => (by cases h), fun _ few m hm hmm => ?_⟩
        obtain ⟨g, hg, p', hmg, -, hspan, hnot⟩ := hs2' few m hm hmm
        have hK : m ∈ kdKeptUpto rl rows.val.length :=
          kd_keptUpto_mem.mpr ⟨by omega, kd_kept_of_match hm hmm⟩
        apply hnot
        rw [hie, ← List.length_map (f := kdPv), List.take_length]
        exact HP.mem few m hK p' hspan
  · refine ⟨initial,by simp, hf1, fun h few m hm hmm => ?_⟩
    obtain ⟨g, hg, p, hmg, hgp, hspan⟩ := hinit h few m hm hmm
    exact ⟨g, hg, p, hmg, hgp, hspan, by simp⟩


/-- A composite probe hashes the exact coordinates and checks the sorted first range. -/
theorem kd_find_multiple_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (index : eval.keyed.KeyedIndex) (hidx : KdIdx nodes heap rows.val.length rl index)
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (sl : List Sc)
    (shape : RowsKeyParts rl)
    (simpleMiss : (kdIntervalsOf rl).length ≤ 1 → ∀ m < rl.length, ¬ KdMatch rl sl m)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hD : Distinct rl) (live : c.Live 0 prior state) :
    eval.keyed.find_multiple c.limbs heap index rows vs keys state ⦃ out => c.Post 0 prior (fun r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m < rl.length, ¬ KdMatch rl sl m)) out ⦄ := by
  obtain ⟨ks,H,hsort,_,registered⟩ := hidx
  have hn := kd_rowsRep_length hrows
  have hxl : xs.length = keys.val.length := by simpa using hkeys.length_eq.symm
  have hsl := hsc.length_eq
  have hm : index.multiple.val.length ≤ 1 := by
    rcases registered with ⟨empty,-⟩ | ⟨_,single,-⟩ <;> simp [*]
  unfold eval.keyed.find_multiple eval.keyed.find_multiple_loop
  apply loop.spec_decr_nat (measure := fun (s : M × Option Usize × Usize) =>
      index.multiple.val.length - s.2.2.val)
    (inv := fun s => c.Live 0 prior s.1 ∧
      (∀ m, s.2.1 = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (s.2.1 = none → 0 < s.2.2.val → ∀ m < rl.length, ¬ KdMatch rl sl m))
  · rintro ⟨st,found,j⟩ ⟨cur,hit,miss⟩
    simp only at hit miss ⊢
    unfold eval.keyed.find_multiple_loop.body
    cases found with
    | some m =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,spec_ok]
      exact ⟨cur,hit,fun eq => by cases eq⟩
    | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,ite_true]
    by_cases active : j < index.multiple.len
    case neg =>
      rw [ite_eq_right active,spec_ok]
      refine ⟨cur,hit,fun _ => ?_⟩
      by_cases pos : 0 < j.val
      · exact miss rfl pos
      have empty : index.multiple.val.length = 0 := by scalar_tac
      rcases registered with ⟨_,noKept | few⟩ | ⟨entry,single,-⟩
      · intro m lt matchRow
        have mem : m ∈ kdKeptUpto rl rows.val.length :=
          kd_keptUpto_mem.mpr ⟨by omega,kd_kept_of_match lt matchRow⟩
        rw [noKept] at mem
        cases mem
      · exact simpleMiss few
      · simp [single] at empty
    rw [ite_eq_left active]
    have zero : j = 0#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    subst j
    rcases registered with ⟨empty,-⟩ | ⟨entry,single,positions,_,many⟩
    · simp [empty] at active
    have length : index.multiple.val.length = 1 := by simp [single]
    have count : 1 < entry.val.length := by rw [← positions,List.length_map] at many; exact many
    step as ⟨ranges,eq⟩
    have same : ranges = entry := by simp [eq,single]
    clear eq
    subst ranges
    step as ⟨last,hlast⟩
    simp at hlast
    have lt : last.val < entry.val.length := by omega
    step as ⟨finalPos,hfinal⟩
    have ordered : (entry.val.map (·.val)).Pairwise (· < ·) := by
      rw [positions]; exact kd_intervals_sorted rl
    have finalMem : finalPos.val ∈ kdIntervalsOf rl := by
      rw [← positions,hfinal]; exact List.mem_map_of_mem (List.getElem_mem lt)
    by_cases covers : finalPos < keys.len
    case neg =>
      rw [ite_eq_right covers]
      step as ⟨j1,inc⟩
      refine ⟨cur,hit,fun _ _ m lt matchRow => ?_,by simp [inc,length]⟩
      have kept := kd_kept_of_match lt matchRow
      rw [← kd_positions shape kept] at finalMem
      have inside := List.mem_range.mp (List.mem_filter.mp finalMem).1
      have width : (kdKeyOf rl m).length = sl.length := matchRow.length_eq
      scalar_tac
    rw [ite_eq_left covers]
    have inside : ∀ k ∈ kdIntervalsOf rl, k < keys.val.length := by
      intro k mem
      rw [← positions] at mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
      have bound : finalPos.val < keys.val.length := by scalar_tac
      rw [hfinal] at bound
      rcases Nat.lt_or_eq_of_le (show i ≤ last.val by omega) with earlier | eq
      · have ord := List.pairwise_iff_getElem.mp ordered i last.val (by simp [hi]) (by simp [lt]) earlier
        simp only [List.getElem_map] at ord
        exact ord.trans bound
      · subst i; exact bound
    step as ⟨p,hp⟩
    have firstPos : (kdIntervalsOf rl).head? = some p.val := by
      rw [← positions,List.head?_eq_getElem?,List.getElem?_map,List.getElem?_eq_getElem (by omega)]
      simp [hp]
    have hpk := inside p.val (List.mem_of_mem_head? firstPos)
    obtain ⟨_,hxp⟩ := kd_forall₂_getElem hkeys (j := p.val) (by simpa using hpk)
    simp only [List.getElem_map] at hxp
    obtain ⟨_,hsp⟩ := kd_forall₂_getElem hsc (j := p.val) (by omega)
    step as ⟨y,hy⟩
    have hy' : ValueRep nodes heap y.val xs[p.val] := by rw [hy]; exact hxp
    step with kd_sc_kind_spec heap y xs[p.val] nodes hy' as ⟨o,ho⟩
    rw [hsp] at ho
    cases o with
    | none => simp at ho
    | some kind =>
    simp only [Option.map_some,Option.some.injEq] at ho
    simp only
    let P := fun k => decide (k ∈ kdIntervalsOf rl)
    step with kd_hash_points_spec heap keys entry.deref P nodes xs hkeys
      (by rw [deref_val,positions]; exact kd_probe_filter inside) as ⟨h,hh⟩
    have small : kind.val < 4 := by rw [ho]; exact kd_scKind_lt _
    step as ⟨slot,hslot⟩
    step as ⟨tag,htag⟩
    have big : tag ≥ 4#usize := by scalar_tac
    have encoded : tag.val = kind.val + 4 := by simpa using htag
    have slotOne : slot.val = 1 := by simpa using hslot
    obtain ⟨z,sub,hz⟩ := HeapSpec.usize_sub_ok (x := slot) (y := 1#usize) (by scalar_tac)
    have zero : z = 0#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    subst z
    have get : index.multiple.index_usize 0#usize = ok entry := Lemma.Machine.vec_index_usize_ok _ _ _ (by simp [single])
    have getPos : entry.index_usize 0#usize = ok p := Lemma.Machine.vec_index_usize_ok _ _ _
      (by rw [List.getElem?_eq_getElem (by scalar_tac)]; exact congrArg some hp.symm)
    obtain ⟨⟨res,s₁⟩,check,post⟩ := spec_imp_exists
      (kd_match_in_chain_spec heap rows vs rl hrows index ks H hsort (h,slot,tag)
        keys xs hkeys sl hsc (fun _ => ⟨p,by simp only [big,ite_true,sub,bind_ok,get,getPos],
          by simp [kdSpanOf,kdTv,encoded,firstPos],hpk,
          fun _ => by simp only; rw [encoded,Nat.add_mod_right,Nat.mod_eq_of_lt small,ho]⟩) hD cur)
    simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases res with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,SortHost.Post] using post
    | Ok found =>
    obtain ⟨paid,hit',miss'⟩ := post
    simp only [bind_ok,spec_ok]
    refine ⟨paid,hit',fun absent _ m hm matchRow => ?_,by simp [length,slotOne]⟩
    obtain ⟨g,hg,hmg,kept⟩ := kd_match_group H hn m hm matchRow
    have hkey := H.key g hg m hmg
    have positionsEq := kd_positions shape kept
    rcases hkey.2 with simple | ⟨first,_,q,u,ps,v,l,r,decl,hv,span,kindEq⟩
    · have := simple.few
      rw [positionsEq] at this
      omega
    have hash := kd_match_hash hg hkey kept matchRow keys xs hkeys hsc P (fun k _ => by
      simp only [P,← positionsEq,kdPositions,List.mem_filter,List.mem_range]
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      exact ⟨And.right,fun hk => ⟨kd_spanAt_lt hk,hk⟩⟩) h hh
    simp [decl] at firstPos
    subst q
    obtain ⟨pos,eq⟩ := List.getElem?_eq_some_iff.mp hv
    obtain ⟨_,matchPart⟩ := kd_forall₂_getElem matchRow pos
    rw [eq,kd_partMatches_shape,span] at matchPart
    have kindOk : scKind l = scKind sl[p.val] :=
      kd_sc_cmp_isSome.mp (by rcases matchPart.1 with h1 | h1 <;> rw [h1] <;> rfl)
    apply miss' absent g _ m hmg matchRow
    rw [kd_chain_mem,kd_gk_mem]
    refine ⟨hg,?_⟩
    simp only [kdTv]
    ext
    · exact hash.symm
    · exact first.trans slotOne.symm
    · simp [kindEq,encoded,kindOk,ho]
  · exact ⟨live,fun m h => (by cases h),fun _ pos => by simp at pos⟩

/-- The lookup index covers every matching row, including composite range keys. -/
theorem kd_find_row_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (index : eval.keyed.KeyedIndex) (hidx : KdIdx nodes heap rows.val.length rl index)
    (keys : Slice Usize) (xs : List Value)
    (hkeys : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs)
    (sl : List Sc)
    (shape : RowsKeyParts rl)
    (hsc : List.Forall₂ (fun x s => scOf x = some s) xs sl) (hD : Distinct rl) (live : c.Live 0 prior state) :
    eval.keyed.find_row c.limbs heap index rows vs keys state ⦃ out => c.Post 0 prior (fun r =>
      (∀ m, r = some m → m.val < rows.val.length ∧ KdMatch rl sl m.val) ∧
      (r = none → ∀ m < rl.length, ¬ KdMatch rl sl m)) out ⦄ := by
  unfold eval.keyed.find_row
  obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists
    (kd_find_simple_spec heap rows vs rl hrows index hidx keys xs hkeys sl hsc hD live)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using post
  | Ok found =>
  obtain ⟨ready,hit,miss⟩ := post
  cases found with
  | some m =>
    simp only [bind_ok,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,spec_ok]
    exact ⟨ready,hit,fun eq => by cases eq⟩
  | none =>
    obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
      (kd_find_multiple_spec heap rows vs rl hrows index hidx keys xs hkeys sl shape (miss rfl) hsc hD ready)
    simp only [bind_ok,core.option.Option.is_none,Option.isNone_none,ite_true,call,uncurry]
    cases res with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,SortHost.Post] using post
    | Ok value =>
      simp only [bind_ok,spec_ok]
      exact post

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


end Lemma.Proofs
