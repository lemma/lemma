import Proofs.Indices
import Proofs.Primitives
import Proofs.WrittenDates
import Specification.Written

/-! What the indices and the keys of the generated types are written for (`CORE.md` 7.10). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning Specification

variable {p : Program} {request : Request} {frames : List Frame}

/-! ## Parts of keys -/

/-- The order of two scalars. -/
theorem scalar_order_means {a b : Val} {s t : Meaning.Scalar} (h : WrittenScalar a s)
    (h' : WrittenScalar b t) : compareVals a b = s.order t := by
  cases h with
  | @date a =>
    cases h' with
    | @date b => simp only [compareVals, Meaning.Scalar.order, point_means]
    | _ => rfl
  | @time a =>
    cases h' with
    | @time b =>
      by_cases ho : a.offset = b.offset
      · simp [compareVals, Meaning.Scalar.order, timeOf, ho]
      · have hv : a.offset.val ≠ b.offset.val := fun hv => ho (IScalar.eq_of_val_eq hv)
        simp [compareVals, Meaning.Scalar.order, timeOf, ho, hv]
    | _ => rfl
  | _ => cases h' <;> rfl

/-- A scalar that has an order with a value: the value is a scalar. -/
theorem scalar_of_order {a v : Val} {s : Meaning.Scalar} (h : WrittenScalar a s)
    (hv : compareVals a v ≠ none) : ∃ t, WrittenScalar v t := by
  cases h <;> cases v <;> first
    | exact absurd rfl hv
    | exact ⟨_, .number⟩
    | exact ⟨_, .ratio⟩
    | exact ⟨_, .date⟩
    | exact ⟨_, .time⟩

/-- A scalar that has an order with a value as a part of a key: the value is a scalar. -/
theorem scalar_of_part {a v : Val} {s : Meaning.Scalar} (h : WrittenScalar a s)
    (hv : compareParts a v ≠ none) : ∃ t, WrittenScalar v t := by
  cases h <;> cases v <;> first
    | exact absurd rfl hv
    | exact ⟨_, .boolean⟩
    | exact ⟨_, .number⟩
    | exact ⟨_, .ratio⟩
    | exact ⟨_, .text⟩
    | exact ⟨_, .date⟩
    | exact ⟨_, .time⟩

theorem compareTexts_eq : ∀ {a b : List U32}, compareTexts a b = .eq ↔ a = b
  | [], [] => by simp [compareTexts]
  | [], _ :: _ => by simp [compareTexts]
  | _ :: _, [] => by simp [compareTexts]
  | x :: a, y :: b => by
    rw [compareTexts, Ordering.then_eq_eq, compareTexts_eq, List.cons.injEq, Nat.compare_eq_eq]
    exact and_congr_left' ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

/-- Two scalars are equal. -/
theorem scalar_equal_means {a b : Val} {s t : Meaning.Scalar} (h : WrittenScalar a s)
    (h' : WrittenScalar b t) : compareParts a b = some .eq ↔ s.Equal t := by
  cases h with
  | @date a =>
    cases h' with
    | @date b => simp [compareParts, compareVals, Meaning.Scalar.Equal, point_means]
    | _ => simp [compareParts, compareVals, Meaning.Scalar.Equal]
  | @time a =>
    cases h' with
    | @time b => simp [compareParts, Meaning.Scalar.Equal, timeOf, Ordering.then_eq_eq, and_comm]
    | _ => simp [compareParts, compareVals, Meaning.Scalar.Equal]
  | @text a =>
    cases h' with
    | @text b => simp [compareParts, Meaning.Scalar.Equal, compareTexts_eq, points_means]
    | _ => simp [compareParts, compareVals, Meaning.Scalar.Equal]
  | _ => cases h' <;> simp [compareParts, compareVals, Meaning.Scalar.Equal]

/-- Two scalars are of one kind. -/
theorem scalar_alike_means {a b : Val} {s t : Meaning.Scalar} (h : WrittenScalar a s)
    (h' : WrittenScalar b t) : compareParts a b ≠ none ↔ s.Alike t := by
  cases h <;> cases h' <;> simp [compareParts, compareVals, Meaning.Scalar.Alike]

theorem scalar_parts_range {a : Val} {s : Meaning.Scalar} (h : WrittenScalar a s) (x y : Val) :
    compareParts a (.range x y) = none := by
  cases h <;> rfl

theorem range_parts_scalar {a b v : Val} {t : Meaning.Scalar} (h : WrittenScalar v t) :
    compareParts (.range a b) v = compareVals a v := by
  cases h <;> rfl

/-- Two parts of keys have an ordering. -/
theorem comparable_means {x y : Val} {x' y' : Meaning.Part} (h : WrittenPart x x')
    (h' : WrittenPart y y') : compareParts x y ≠ none ↔ x'.Comparable y' := by
  cases h with
  | one h =>
    cases h' with
    | one h' => exact scalar_alike_means h h'
    | range _ _ =>
      rw [scalar_parts_range h]
      exact ⟨fun hn => hn rfl, False.elim⟩
  | range h _ =>
    cases h' with
    | one h' => rw [range_parts_scalar h', scalar_order_means h h']; rfl
    | range h' _ => rw [compareParts, scalar_order_means h h']; rfl

theorem scalar_matches_iff {a : Val} {s : Meaning.Scalar} (h : WrittenScalar a s) (v : Val) :
    PartMatches a v ↔ compareParts a v = some .eq := by
  cases h <;> rfl

/-- A part of a key matches a scalar. -/
theorem part_matches_means {x v : Val} {x' : Meaning.Part} {s : Meaning.Scalar}
    (h : WrittenPart x x') (h' : WrittenScalar v s) : PartMatches x v ↔ x'.Matches s := by
  cases h with
  | one h =>
    rw [scalar_matches_iff h]
    exact scalar_equal_means h h'
  | range h1 h2 =>
    rw [PartMatches, scalar_order_means h1 h', scalar_order_means h2 h']
    rfl

/-- What a part of a key matches is a scalar. -/
theorem scalar_of_match {x v : Val} {x' : Meaning.Part} (h : WrittenPart x x')
    (hm : PartMatches x v) : ∃ s, WrittenScalar v s := by
  cases h with
  | one h =>
    rw [scalar_matches_iff h] at hm
    exact scalar_of_part h (by simp [hm])
  | range h1 _ =>
    obtain ⟨l, hl, -⟩ := hm
    exact scalar_of_order h1 (by simp [hl])

theorem scalar_equal_refl (a : Meaning.Scalar) : a.Equal a := by
  cases a <;> rfl

/-- A part of a key that matches one of two equal scalars matches the other. -/
theorem matches_of_equal {x : Meaning.Part} {a s : Meaning.Scalar} (h : a.Equal s)
    (hm : x.Matches s) : x.Matches a := by
  cases a with
  | date d =>
    cases s with
    | date e =>
      change d.point = e.point at h
      cases x with
      | one b => cases b <;> simp_all [Meaning.Part.Matches, Meaning.Scalar.Equal]
      | range b c =>
        cases b <;> cases c <;> simp_all [Meaning.Part.Matches, Meaning.Scalar.order]
    | _ => cases h
  | _ =>
    cases h
    exact hm

/-- Two ranges that match one scalar match the lower end of one of them. -/
theorem ranges_meet {a b c d s : Meaning.Scalar} (h : (Meaning.Part.range a b).Matches s)
    (h' : (Meaning.Part.range c d).Matches s) :
    ((Meaning.Part.range a b).Matches a ∧ (Meaning.Part.range c d).Matches a) ∨
    ((Meaning.Part.range a b).Matches c ∧ (Meaning.Part.range c d).Matches c) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨m, h4, h5, h6⟩ := h'
  cases s with
  | boolean _ => cases a <;> cases h1
  | text _ => cases a <;> cases h1
  | time s =>
    cases a <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h1
    cases b <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h3
    cases c <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h4
    cases d <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h6
    split_ifs at h1 h3 h4 h6 with o1 o2 o3 o4
    cases h1
    cases h4
    simp only [ne_eq, compare_gt_iff_gt, not_lt, Option.some.injEq] at h2 h3 h5 h6
    simp only [Meaning.Part.Matches, Meaning.Scalar.order, o1, o2, o3, o4, ite_true,
      Option.some.injEq, exists_eq_left', ne_eq, compare_gt_iff_gt, not_lt]
    omega
  | date s =>
    cases a <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h1
    cases b <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h3
    cases c <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h4
    cases d <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h6
    cases h1
    cases h4
    simp only [ne_eq, compare_gt_iff_gt, not_lt, Option.some.injEq] at h2 h3 h5 h6
    simp only [Meaning.Part.Matches, Meaning.Scalar.order, Option.some.injEq, exists_eq_left',
      ne_eq, compare_gt_iff_gt, not_lt]
    omega
  | _ =>
    cases a <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h1
    cases b <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h3
    cases c <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h4
    cases d <;> simp only [Meaning.Scalar.order, reduceCtorEq] at h6
    cases h1
    cases h4
    simp only [ne_eq, compare_gt_iff_gt, not_lt, Option.some.injEq] at h2 h3 h5 h6
    simp only [Meaning.Part.Matches, Meaning.Scalar.order, Option.some.injEq, exists_eq_left',
      ne_eq, compare_gt_iff_gt, not_lt]
    rename_i a b c d
    rcases le_total a c with h | h
    · exact .inr ⟨⟨h, by linarith⟩, le_refl c, by linarith⟩
    · exact .inl ⟨⟨le_refl a, by linarith⟩, h, by linarith⟩

/-- Two parts of keys match one value. -/
theorem parts_meet {x y : Val} {x' y' : Meaning.Part} (h : WrittenPart x x')
    (h' : WrittenPart y y') :
    (∃ v, PartMatches x v ∧ PartMatches y v) ↔ ∃ s, x'.Matches s ∧ y'.Matches s := by
  constructor
  · rintro ⟨v, hx, hy⟩
    obtain ⟨s, hs⟩ := scalar_of_match h hx
    exact ⟨s, (part_matches_means h hs).mp hx, (part_matches_means h' hs).mp hy⟩
  · rintro ⟨s, hx, hy⟩
    have done : ∀ {v t}, WrittenScalar v t → x'.Matches t → y'.Matches t →
        ∃ v, PartMatches x v ∧ PartMatches y v := fun hv h1 h2 =>
      ⟨_, (part_matches_means h hv).mpr h1, (part_matches_means h' hv).mpr h2⟩
    cases h with
    | one hw => exact done hw (scalar_equal_refl _) (matches_of_equal hx hy)
    | range h1 h2 =>
      cases h' with
      | one hw => exact done hw (matches_of_equal hy hx) (scalar_equal_refl _)
      | range h3 h4 =>
        rcases ranges_meet hx hy with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact done h1 k1 k2
        · exact done h3 k1 k2

/-! ## Keys -/

/-- Keys have an order when their parts do. -/
theorem compareKeys_means {a b : List Val} {a' b' : List Meaning.Part}
    (h : List.Forall₂ WrittenPart a a') (h' : List.Forall₂ WrittenPart b b') :
    compareKeys a b = none ↔ ¬ Meaning.Comparable a' b' := by
  induction h generalizing b b' with
  | nil => simp [compareKeys, Meaning.Comparable]
  | cons hx _ ih =>
    cases h' with
    | nil => simp [compareKeys, Meaning.Comparable]
    | cons hy hb =>
      have hp := comparable_means hx hy
      have hi := ih hb
      rw [compareKeys_cons]
      unfold Meaning.Comparable at hi ⊢
      rw [List.zip_cons_cons, List.forall_mem_cons, ← hp, not_and_or, ← hi, not_not]
      generalize compareParts _ _ = o
      generalize compareKeys _ _ = o'
      cases o <;> cases o' <;> simp [thenOrder]

theorem conflict_cons {x y : Val} {a b : List Val} : Specification.Conflict (x :: a) (y :: b) ↔
    (∃ v, PartMatches x v ∧ PartMatches y v) ∧ Specification.Conflict a b := by
  constructor
  · rintro ⟨vs, h1, h2⟩
    cases h1 with
    | cons h1 k1 =>
      cases h2 with
      | cons h2 k2 => exact ⟨⟨_, h1, h2⟩, _, k1, k2⟩
  · rintro ⟨⟨v, h1, h2⟩, vs, k1, k2⟩
    exact ⟨v :: vs, .cons h1 k1, .cons h2 k2⟩

theorem meaning_conflict_cons {x y : Meaning.Part} {a b : List Meaning.Part} :
    Meaning.Conflict (x :: a) (y :: b) ↔
      (∃ s, x.Matches s ∧ y.Matches s) ∧ Meaning.Conflict a b := by
  constructor
  · rintro ⟨vs, h1, h2⟩
    cases h1 with
    | cons h1 k1 =>
      cases h2 with
      | cons h2 k2 => exact ⟨⟨_, h1, h2⟩, _, k1, k2⟩
  · rintro ⟨⟨v, h1, h2⟩, vs, k1, k2⟩
    exact ⟨v :: vs, .cons h1 k1, .cons h2 k2⟩

/-- Two keys conflict. -/
theorem conflict_means {a b : List Val} {a' b' : List Meaning.Part}
    (h : List.Forall₂ WrittenPart a a') (h' : List.Forall₂ WrittenPart b b') :
    Specification.Conflict a b ↔ Meaning.Conflict a' b' := by
  induction h generalizing b b' with
  | nil =>
    cases h' with
    | nil => exact ⟨fun _ => ⟨[], .nil, .nil⟩, fun _ => ⟨[], .nil, .nil⟩⟩
    | cons _ _ =>
      exact ⟨fun ⟨_, k1, k2⟩ => (by cases k1; cases k2), fun ⟨_, k1, k2⟩ => (by cases k1; cases k2)⟩
  | cons hx _ ih =>
    cases h' with
    | nil =>
      exact ⟨fun ⟨_, k1, k2⟩ => (by cases k2; cases k1), fun ⟨_, k1, k2⟩ => (by cases k2; cases k1)⟩
    | cons hy hb => rw [conflict_cons, meaning_conflict_cons, parts_meet hx hy, ih hb]

/-- A key matches values. -/
theorem matches_means {a b : List Val} {a' b' : List Meaning.Part}
    (h : List.Forall₂ WrittenPart a a') (h' : List.Forall₂ WrittenPart b b') :
    KeyMatches a b ↔ ∃ ss, b' = ss.map .one ∧ Meaning.Matches a' ss := by
  induction h generalizing b b' with
  | nil =>
    cases h' with
    | nil => exact ⟨fun _ => ⟨[], rfl, .nil⟩, fun _ => .nil⟩
    | cons _ _ => exact ⟨(nomatch ·), by rintro ⟨_, h1, h2⟩; cases h2; cases h1⟩
  | cons hx _ ih =>
    cases h' with
    | nil => exact ⟨(nomatch ·), by rintro ⟨_, h1, h2⟩; cases h2; cases h1⟩
    | @cons y y' b b' hy hb =>
      have hi := ih hb
      unfold KeyMatches at hi ⊢
      rw [List.forall₂_cons, hi]
      constructor
      · rintro ⟨hm, ss, rfl, hs⟩
        cases hy with
        | one hy => exact ⟨_ :: ss, rfl, .cons ((part_matches_means hx hy).mp hm) hs⟩
        | range _ _ =>
          obtain ⟨_, hw⟩ := scalar_of_match hx hm
          cases hw
      · rintro ⟨ss, he, hs⟩
        cases hs with
        | @cons _ s _ ss hm hs =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          cases hy with
          | one hy => exact ⟨(part_matches_means hx hy).mpr hm, ss, rfl, hs⟩

theorem keyEnd_means {v : Val} {w : Meaning.Value} (h : WrittenValue p request frames v w)
    {u : Val} (ho : compareVals v u ≠ none) :
    ∃ x s, keyEnd v = some x ∧ Meaning.scalar w = some s ∧ WrittenScalar x s := by
  cases h <;> first
    | exact absurd rfl ho
    | exact ⟨_, _, rfl, rfl, .number⟩
    | exact ⟨_, _, rfl, rfl, .ratio⟩
    | exact ⟨_, _, rfl, rfl, .date⟩
    | exact ⟨_, _, rfl, rfl, .time⟩

/-- A value as a part of a key. -/
theorem keyPart_means {v : Val} {w : Meaning.Value} (h : WrittenValue p request frames v w) :
    (∃ x x', keyPart v = some x ∧ Meaning.part w = some x' ∧ WrittenPart x x') ∨
      (keyPart v = none ∧ Meaning.part w = none) := by
  cases h with
  | range ha hb ho _ =>
    obtain ⟨x, s, h1, h2, h3⟩ := keyEnd_means ha (by rw [ho]; simp)
    obtain ⟨y, t, k1, k2, k3⟩ := keyEnd_means hb (by rw [compareVals_swap, ho]; simp)
    refine .inl ⟨.range x y, .range s t, ?_, ?_, .range h3 k3⟩
    · simp [keyPart, h1, k1]
    · simp [Meaning.part, h2, k2]
  | boolean => exact .inl ⟨_, _, rfl, rfl, .one .boolean⟩
  | text => exact .inl ⟨_, _, rfl, rfl, .one .text⟩
  | number => exact .inl ⟨_, _, rfl, rfl, .one .number⟩
  | ratio => exact .inl ⟨_, _, rfl, rfl, .one .ratio⟩
  | measure => exact .inl ⟨_, _, rfl, rfl, .one .number⟩
  | owned _ => exact .inl ⟨_, _, rfl, rfl, .one .number⟩
  | date _ => exact .inl ⟨_, _, rfl, rfl, .one .date⟩
  | time => exact .inl ⟨_, _, rfl, rfl, .one .time⟩
  | instance' _ => exact .inr ⟨rfl, rfl⟩
  | index _ _ _ => exact .inr ⟨rfl, rfl⟩
  | list _ _ => exact .inr ⟨rfl, rfl⟩

/-- Values as a key. -/
theorem keyParts_means {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    (∃ key key', vs.mapM keyPart = some key ∧ ws.mapM Meaning.part = some key' ∧
      List.Forall₂ WrittenPart key key') ∨
      (vs.mapM keyPart = none ∧ ws.mapM Meaning.part = none) := by
  induction h with
  | nil => exact .inl ⟨[], [], rfl, rfl, .nil⟩
  | cons hx _ ih =>
    rcases keyPart_means hx with ⟨x, x', h1, h2, h3⟩ | ⟨h1, h2⟩
    · rcases ih with ⟨key, key', k1, k2, k3⟩ | ⟨k1, k2⟩
      · exact .inl ⟨x :: key, x' :: key', by simp [h1, k1], by simp [h2, k2], .cons h3 k3⟩
      · exact .inr ⟨by simp [h1, k1], by simp [h2, k2]⟩
    · exact .inr ⟨by simp [h1], by simp [h2]⟩

/-! ## Entries -/

/-- An entry of an index as it is written. -/
def WrittenEntry (p : Program) (request : Request) (frames : List Frame)
    (e : Usize × List Val) (i : Meaning.Instance × List Meaning.Part) : Prop :=
  List.Forall₂ WrittenPart e.2 i.2 ∧ WrittenInstance p request frames e.1 i.1

theorem entries_written {es : List (Usize × List Val)}
    {is : List (Meaning.Instance × List Meaning.Part)}
    (h : WrittenValue p request frames (.index es) (.index is)) :
    List.Forall₂ (WrittenEntry p request frames) es is := by
  cases h with
  | index hl hk hi =>
    refine List.forall₂_iff_get.mpr ⟨hl, fun k h1 h2 => ?_⟩
    have e1 := List.getElem?_eq_getElem h1
    have e2 := List.getElem?_eq_getElem h2
    exact ⟨hk k _ _ e1 e2, hi k _ _ e1 e2⟩

theorem index_written {es : List (Usize × List Val)}
    {is : List (Meaning.Instance × List Meaning.Part)}
    (h : List.Forall₂ (WrittenEntry p request frames) es is) :
    WrittenValue p request frames (.index es) (.index is) := by
  have hg := List.forall₂_iff_get.mp h
  refine .index hg.1 ?_ ?_ <;> intro k e i he hi <;>
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp he <;>
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  · exact (hg.2 k h1 h2).1
  · exact (hg.2 k h1 h2).2

/-- The entries of written values. -/
theorem entries_means {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    List.Forall₂ (WrittenEntry p request frames) (vs.flatMap entriesOf)
      (ws.flatMap Meaning.entries) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.rel_append ?_ ih
    cases hx with
    | index hl hk hi => exact entries_written (.index hl hk hi)
    | _ => exact .nil

/-- Some entries have no ordering with a key. -/
theorem no_order_means {es : List (Usize × List Val)}
    {is : List (Meaning.Instance × List Meaning.Part)}
    (h : List.Forall₂ (WrittenEntry p request frames) es is) {key : List Val}
    {key' : List Meaning.Part} (hk : List.Forall₂ WrittenPart key key') :
    (∃ e ∈ es, compareKeys e.2 key = none) ↔ ¬ ∀ i ∈ is, Meaning.Comparable i.2 key' := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
    rw [not_and_or, ih, compareKeys_means hx.1 hk]

theorem unordered_means {es : List (Usize × List Val)}
    {is : List (Meaning.Instance × List Meaning.Part)}
    (h : List.Forall₂ (WrittenEntry p request frames) es is) :
    Unordered es ↔ ¬ Meaning.Sortable is := by
  have key : ∀ {xs ys}, List.Forall₂ (WrittenEntry p request frames) xs ys →
      ((∃ a ∈ xs, ∃ b ∈ es, compareKeys a.2 b.2 = none) ↔
        ¬ ∀ a ∈ ys, ∀ b ∈ is, Meaning.Comparable a.2 b.2) := by
    intro xs ys ha
    induction ha with
    | nil => simp
    | cons hx _ ih =>
      simp only [List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
      rw [not_and_or, ih]
      refine or_congr_left ?_
      clear ih
      induction h with
      | nil => simp
      | cons hy _ ih =>
        simp only [List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
        rw [not_and_or, ih,
          compareKeys_means hx.1 hy.1]
  exact key h

theorem distinct_means {es : List (Usize × List Val)}
    {is : List (Meaning.Instance × List Meaning.Part)}
    (h : List.Forall₂ (WrittenEntry p request frames) es is) :
    Specification.Distinct es ↔ Meaning.Distinct is := by
  unfold Specification.Distinct Meaning.Distinct
  induction h with
  | nil => simp
  | cons hx hs ih =>
    rw [List.pairwise_cons, List.pairwise_cons, ih]
    refine and_congr_left' ?_
    clear ih
    induction hs with
    | nil => simp
    | cons hy _ ih =>
      rw [List.forall_mem_cons, List.forall_mem_cons, ih, conflict_means hx.1 hy.1]

theorem empty_means {key : List Val} {key' : List Meaning.Part}
    (h : List.Forall₂ WrittenPart key key') :
    (∃ v ∈ key, EmptyRange v) ↔ ∃ x ∈ key', x.Empty := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [ih]
    refine or_congr_left ?_
    cases hx with
    | one hs =>
      refine ⟨?_, False.elim⟩
      rintro ⟨a, b, rfl, -⟩
      cases hs
    | range h1 h2 =>
      rw [EmptyRange, Meaning.Part.Empty, ← scalar_order_means h1 h2]
      constructor
      · rintro ⟨a, b, he, ho⟩
        cases he
        exact ho
      · exact fun ho => ⟨_, _, rfl, ho⟩

theorem entryOut_means {φ : Usize} {i : Meaning.Instance}
    (hi : WrittenInstance p request frames φ i) {key : List Val} {key' : List Meaning.Part}
    (h : List.Forall₂ WrittenPart key key') :
    WrittenOut p request frames (Specification.entryOut φ key) (Meaning.entryOut i key') := by
  classical
  have he := empty_means h
  unfold Specification.entryOut Meaning.entryOut
  by_cases hc : ∃ v ∈ key, EmptyRange v
  · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
    exact .computation .emptyKey
  · rw [ite_eq_right hc, ite_eq_right (hc ∘ he.mpr)]
    exact .value (index_written (.cons ⟨h, hi⟩ .nil))

theorem lookupOut_means {es : List (Usize × List Val)}
    {is : List (Meaning.Instance × List Meaning.Part)}
    (h : List.Forall₂ (WrittenEntry p request frames) es is) {key : List Val}
    {key' : List Meaning.Part} (hk : List.Forall₂ WrittenPart key key') :
    WrittenOut p request frames (Specification.lookupOut es key) (Meaning.lookupOut is key') := by
  classical
  have hn := no_order_means h hk
  unfold Specification.lookupOut Meaning.lookupOut
  by_cases hc : ∃ e ∈ es, compareKeys e.2 key = none
  · rw [ite_eq_left hc, ite_eq_right (hn.mp hc)]
    exact .computation .noOrdering
  · rw [ite_eq_right hc, ite_eq_left (not_not.mp (hc ∘ hn.mpr))]
    clear hn hc
    induction h with
    | nil => exact .computation .noMatch
    | @cons e i es is hx _ ih =>
      have hm := matches_means hx.1 hk
      by_cases hc : KeyMatches e.2 key
      · rw [List.find?_cons_of_pos (by simpa using hc),
          List.find?_cons_of_pos (by simpa using hm.mp hc)]
        exact .value (.instance' hx.2)
      · rw [List.find?_cons_of_neg (by simpa using hc),
          List.find?_cons_of_neg (by rw [decide_eq_true_eq]; exact hc ∘ hm.mpr)]
        exact ih

/-! ## Operators -/

/-- 7.10: `entry` and `lookup`. -/
theorem indices_means {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    match Specification.applyIndex (writtenOperator op) vs, Meaning.applyIndex op ws with
    | some o, some o' => WrittenOut p request frames o o'
    | none, none => True
    | _, _ => False := by
  by_cases he : op = .entry
  · subst he
    cases h with
    | nil => exact True.intro
    | cons hx hs =>
      cases hx with
      | instance' hi =>
        rcases keyParts_means hs with ⟨key, key', k1, k2, k3⟩ | ⟨k1, k2⟩
        · simp only [writtenOperator, Specification.applyIndex, Meaning.applyIndex, k1, k2,
            Option.map_some]
          exact entryOut_means hi k3
        · simp only [writtenOperator, Specification.applyIndex, Meaning.applyIndex, k1, k2,
            Option.map_none]
      | _ => exact True.intro
  by_cases hl : op = .lookup
  · subst hl
    cases h with
    | nil => exact True.intro
    | cons hx hs =>
      cases hx with
      | index h1 h2 h3 =>
        have hes := entries_written (.index h1 h2 h3)
        rcases keyParts_means hs with ⟨key, key', k1, k2, k3⟩ | ⟨k1, k2⟩
        · simp only [writtenOperator, Specification.applyIndex, Meaning.applyIndex, k1, k2,
            Option.map_some]
          exact lookupOut_means hes k3
        · simp only [writtenOperator, Specification.applyIndex, Meaning.applyIndex, k1, k2,
            Option.map_none]
      | _ => exact True.intro
  cases op <;> first
    | exact absurd rfl he
    | exact absurd rfl hl
    | (simp only [writtenOperator, Specification.applyIndex, Meaning.applyIndex])

/-- 7.10: `unique`. -/
theorem unique_means {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    WrittenOut p request frames (Specification.uniqueOut vs) (Meaning.uniqueOut ws) := by
  classical
  have hes := entries_means h
  have hn := unordered_means hes
  unfold Specification.uniqueOut Meaning.uniqueOut
  by_cases hc : Unordered (vs.flatMap entriesOf)
  · rw [ite_eq_right (hn.mp hc)]
    simp only [hc, ite_true]
    exact .computation .noOrdering
  · rw [ite_eq_left (not_not.mp (hc ∘ hn.mpr))]
    simp only [hc, ite_false, Meaning.holds, distinct_means hes]
    exact .value .boolean

/-- 7.10: `index`. -/
theorem index_means {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    WrittenOut p request frames (Specification.indexOut vs) (Meaning.indexOut ws) := by
  classical
  have hes := entries_means h
  have hn := unordered_means hes
  have hd := distinct_means hes
  unfold Specification.indexOut Meaning.indexOut
  by_cases hc : Unordered (vs.flatMap entriesOf)
  · rw [ite_eq_right (hn.mp hc)]
    simp only [hc, ite_true]
    exact .computation .noOrdering
  · rw [ite_eq_left (not_not.mp (hc ∘ hn.mpr))]
    by_cases hu : Specification.Distinct (vs.flatMap entriesOf)
    · rw [ite_eq_left (hd.mp hu)]
      simp only [hc, hu, ite_false, ite_true]
      exact .value (index_written hes)
    · rw [ite_eq_right (hu ∘ hd.mpr)]
      simp only [hc, hu, ite_false]
      exact .computation .duplicateKey

end Lemma.Proofs
