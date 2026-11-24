import Proofs.KeyOrders
import Proofs.Lists
import Proofs.Table

/-! Indices (`core/src/evaluation/indices.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

/-! ## The order of keys -/

theorem then_spec (a b : math.orders.Order) :
    math.orders.then a b ⦃ r => orderingOf r = (orderingOf a).then (orderingOf b) ⦄ := by
  unfold math.orders.then
  cases a <;> simp [orderingOf]

theorem compare_numbers_spec (a b : I64) :
    math.orders.compare_integers a b ⦃ r => orderingOf r = compare a.val b.val ⦄ := by
  unfold math.orders.compare_integers
  split_ifs with h1 h2
  · exact (spec_ok _).mpr (orderingOf_int (by simp only [OrderOf]; scalar_tac))
  · subst h2
    simp [orderingOf]
  · exact (spec_ok _).mpr (orderingOf_int (by simp only [OrderOf]; scalar_tac))

theorem compare_points_spec (a b : U32) :
    math.orders.compare_words a b ⦃ r => orderingOf r = compare a.val b.val ⦄ := by
  unfold math.orders.compare_words
  split_ifs with h1 h2
  · simp only [spec_ok, orderingOf]
    exact (compare_lt_iff_lt.mpr (by scalar_tac)).symm
  · subst h2
    simp [orderingOf]
  · simp only [spec_ok, orderingOf]
    exact (compare_gt_iff_gt.mpr (by scalar_tac)).symm

theorem compare_lengths_spec (a b : Usize) :
    math.orders.compare_lengths a b ⦃ r => orderingOf r = compare a.val b.val ⦄ := by
  unfold math.orders.compare_lengths
  split_ifs with h1 h2
  · simp only [spec_ok, orderingOf]
    exact (compare_lt_iff_lt.mpr (by scalar_tac)).symm
  · subst h2
    simp [orderingOf]
  · simp only [spec_ok, orderingOf]
    exact (compare_gt_iff_gt.mpr (by scalar_tac)).symm

theorem then_eq (a : Ordering) : Ordering.eq.then a = a := rfl

theorem then_assoc (a b c : Ordering) : (a.then b).then c = a.then (b.then c) := by
  cases a <;> rfl

/-- The order of texts up to a point. -/
def textFold (o : Ordering) (x : U32 × U32) : Ordering := o.then (compare x.1.val x.2.val)

/-- The order of texts, from the first points that differ, and then from their lengths. -/
theorem compareTexts_zip (a b : List U32) : compareTexts a b =
    ((a.zip b).foldl textFold Ordering.eq).then
      (compare a.length b.length) := by
  have key : ∀ (l : List (U32 × U32)) (o : Ordering),
      l.foldl textFold o =
        o.then (l.foldl textFold Ordering.eq) := by
    intro l
    induction l with
    | nil => intro o; cases o <;> rfl
    | cons z l ih =>
      intro o
      rw [List.foldl_cons, List.foldl_cons, ih, ih (textFold .eq z)]
      exact then_assoc _ _ _
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have : compare (0 : ℕ) (b.length + 1) = .lt := compare_lt_iff_lt.mpr (by omega)
      simp [compareTexts, this]
  | cons x a ih => cases b with
    | nil =>
      have : compare (a.length + 1) (0 : ℕ) = .gt := compare_gt_iff_gt.mpr (by omega)
      simp [compareTexts, this]
    | cons y b =>
      rw [compareTexts, ih b, List.zip_cons_cons, List.foldl_cons,
        key _ (textFold .eq (x, y)), then_assoc]
      have : textFold .eq (x, y) = compare x.val y.val := rfl
      rw [this]
      congr 2
      simp only [List.length_cons, compare, compareOfLessAndEq, Nat.add_lt_add_iff_right,
        Nat.add_right_cancel_iff]

theorem compare_texts_spec (a b : Slice U32) :
    evaluation.keys.compare_texts a b ⦃ r => orderingOf r = compareTexts a.val b.val ⦄ := by
  unfold evaluation.keys.compare_texts
  have hloop : evaluation.keys.compare_texts_loop a b .Equal 0#usize ⦃ r => orderingOf r =
      (a.val.zip b.val).foldl textFold Ordering.eq ⦄ := by
    unfold evaluation.keys.compare_texts_loop
    apply loop.spec_decr_nat
      (measure := fun (q : math.orders.Order × Usize) => a.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ a.val.length ∧ q.2.val ≤ b.val.length ∧ orderingOf q.1 =
        ((a.val.zip b.val).take q.2.val).foldl textFold Ordering.eq)
    · rintro ⟨o, i⟩ ⟨hia, hib, ho⟩
      unfold evaluation.keys.compare_texts_loop.body
      simp only at hia hib ho ⊢
      split_ifs with h1 h2
      · have ha : i.val < a.val.length := by scalar_tac
        have hb : i.val < b.val.length := by scalar_tac
        unfold evaluation.keys.compare_text_at
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step with compare_points_spec x y as ⟨p, hp⟩
        step with then_spec o p as ⟨q, hq⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        have hz : (a.val.zip b.val)[i.val]? = some (x, y) := by
          rw [List.getElem?_zip_eq_some]
          exact ⟨by rw [hx]; exact List.getElem?_eq_getElem _,
            by rw [hy]; exact List.getElem?_eq_getElem _⟩
        rw [hq, ho, hp, hi', take_next hz, List.foldl_append]
        rfl
      · simp only [spec_ok]
        rw [ho, List.take_of_length_le]
        rw [List.length_zip]
        scalar_tac
      · simp only [spec_ok]
        rw [ho, List.take_of_length_le]
        rw [List.length_zip]
        scalar_tac
    · refine ⟨by simp, by simp, ?_⟩
      simp [orderingOf]
  step with hloop as ⟨o, ho⟩
  step with compare_lengths_spec as ⟨p, hp⟩
  refine spec_mono (then_spec o p) fun r hr => ?_
  rw [hr, ho, hp, compareTexts_zip]
  simp

theorem compare_ends_spec {a b : End} {kind : KeyKind} (ha : EndIs a kind) (hb : EndIs b kind) :
    evaluation.keys.compare_ends a b ⦃ o => o.map orderingOf = compareVals (endVal a) (endVal b) ⦄ := by
  unfold evaluation.keys.compare_ends
  step with end_item_spec a as ⟨x, hx⟩
  step with end_item_spec b as ⟨y, hy⟩
  have hc : Comparable x y := by
    rw [hx, hy]
    cases ha with
    | number h => cases hb with
      | number h' => exact .number h h'
    | ratio h => cases hb with
      | ratio h' => exact .ratio h h'
    | date h => cases hb with
      | date h' => exact .date h h'
    | time h => cases hb with
      | time h' => exact .time
    | measure h => cases hb with
      | measure h' => exact .number h h'
  refine spec_mono (compare_items_spec hc) fun o ho => ?_
  rw [ho, hx, hy, item_endItem, item_endItem]

/-- Parts of keys of one kind: the second is of a range when the first is. -/
def SameKind (x y : KeyItem) : Prop := ∃ part part' : KeyPart, PartIs x part ∧ PartIs y part' ∧
  part'.kind = part.kind ∧ (part.range = false → part'.range = false)

theorem compare_parts_spec {x y : KeyItem} (h : SameKind x y) : evaluation.keys.compare_parts x y
    ⦃ o => o.map orderingOf = compareParts (partVal x) (partVal y) ⦄ := by
  obtain ⟨part, part', hx, hy, hk, hr⟩ := h
  unfold evaluation.keys.compare_parts
  cases hx with
  | @boolean a =>
    unfold evaluation.keys.boolean_part
    cases hy with
    | @boolean b =>
      unfold evaluation.keys.compare_booleans
      cases a <;> cases b <;> simp [partVal, compareParts, orderingOf] <;> decide
    | text => simp at hk
    | end' he => simp only at hk; subst hk; cases he
    | range => simp at hr
  | @text a _ =>
    unfold evaluation.keys.text_part
    cases hy with
    | @text b _ =>
      simp only
      step with compare_texts_spec as ⟨o, ho⟩
      simp [partVal, compareParts, ho]
    | boolean => simp at hk
    | end' he => simp only at hk; subst hk; cases he
    | range => simp at hr
  | @end' e _ he =>
    unfold evaluation.keys.end_part
    cases hy with
    | @end' e' _ he' =>
      simp only at hk
      subst hk
      unfold evaluation.keys.compare_keys_of
      have hends := compare_ends_spec he he'
      cases he with
      | time ht =>
        cases he' with
        | @time t' ht' =>
          simp only
          unfold evaluation.keys.compare_times
          step with compare_numbers_spec as ⟨o, ho⟩
          step with compare_numbers_spec as ⟨o', ho'⟩
          step with then_spec o o' as ⟨r, hr⟩
          simp [partVal, endVal, compareParts, hr, ho, ho']
      | number => cases he' with
        | number => exact hends
      | ratio => cases he' with
        | ratio => exact hends
      | date => cases he' with
        | date => exact hends
      | measure => cases he' with
        | measure => exact hends
    | boolean => simp only at hk; subst hk; cases he
    | text => simp only at hk; subst hk; cases he
    | range => simp at hr
  | @range a kind h1 h2 h3 =>
    obtain ⟨l, u⟩ := a
    simp only at h1 h2 h3
    unfold evaluation.keys.range_part
    cases hy with
    | @end' e' _ he' =>
      simp only at hk
      subst hk
      refine spec_mono (compare_ends_spec h1 he') fun o ho => ?_
      rw [ho]
      cases h1 <;> cases he' <;> rfl
    | @range b _ g1 g2 g3 =>
      simp only at hk
      subst hk
      exact compare_ends_spec h1 g1
    | boolean => simp only at hk; subst hk; cases h1
    | text => simp only at hk; subst hk; cases h1

theorem then_order_spec (a b : Option math.orders.Order) : evaluation.keys.then_order a b
    ⦃ r => r.map orderingOf = thenOrder (a.map orderingOf) (b.map orderingOf) ⦄ := by
  unfold evaluation.keys.then_order
  cases a with
  | none => simp [thenOrder]
  | some a =>
    unfold evaluation.keys.then_after
    cases b with
    | none => simp [thenOrder]
    | some b =>
      simp only
      step with then_spec a b as ⟨o, ho⟩
      simp [thenOrder, ho]

/-- Keys of one type, or values that are compared with one. -/
theorem isKey_sameKind {a b : List KeyItem} {K K' : List KeyPart} (ha : IsKey a K) (hb : IsKey b K')
    (hK : K' = K ∨ K' = scalars K) : List.Forall₂ SameKind a b := by
  induction ha generalizing b K' with
  | nil => rcases hK with rfl | rfl <;> cases hb <;> exact .nil
  | @cons x part a K hx ha ih =>
    rcases hK with rfl | rfl
    · cases hb with
      | cons hy hb => exact .cons ⟨_, _, hx, hy, rfl, id⟩ (ih hb (.inl rfl))
    · cases hb with
      | cons hy hb => exact .cons ⟨_, _, hx, hy, rfl, fun _ => rfl⟩ (ih hb (.inr rfl))

theorem compare_keys_spec (a b : Slice KeyItem) (h : List.Forall₂ SameKind a.val b.val) :
    evaluation.keys.compare_keys a b
      ⦃ o => o.map orderingOf = compareKeys (keyVal a.val) (keyVal b.val) ⦄ := by
  unfold evaluation.keys.compare_keys evaluation.keys.compare_keys_loop
  have hlen := h.length_eq
  refine spec_mono (build_loop_spec (Slice.len a) (fun o i => evaluation.keys.compare_at o a b i)
    (fun i o => o.map orderingOf = (((keyVal a.val).zip (keyVal b.val)).take i).foldl
      (fun o x => thenOrder o (compareParts x.1 x.2)) (some .eq)) (some .Equal) (by simp [orderingOf])
    (fun o i hi ho => ?_) (evaluation.keys.compare_keys_loop.body a b) fun _ _ => rfl) fun o ho => ?_
  · have ha : i.val < a.val.length := by simpa using hi
    have hb : i.val < b.val.length := by omega
    unfold evaluation.keys.compare_at
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxy : SameKind x y := by
      rw [hx, hy]
      exact (List.forall₂_iff_get.mp h).2 i.val ha hb
    step with compare_parts_spec hxy as ⟨p, hp⟩
    refine spec_mono (then_order_spec o p) fun r hr => ?_
    have hz : ((keyVal a.val).zip (keyVal b.val))[i.val]? = some (partVal x, partVal y) := by
      rw [List.getElem?_zip_eq_some]
      simp [keyVal, ha, hb, hx, hy]
    rw [hr, ho, hp, take_next hz, List.foldl_append]
    rfl
  · rw [ho]
    unfold compareKeys
    rw [List.take_of_length_le]
    simp [keyVal, ← hlen]

theorem is_same_spec (o : Option math.orders.Order) :
    evaluation.keys.is_same o ⦃ r => r = true ↔ o.map orderingOf = some .eq ⦄ := by
  unfold evaluation.keys.is_same
  cases o with
  | none => simp
  | some o => cases o <;> simp [orderingOf]

theorem is_before_spec (o : Option math.orders.Order) :
    evaluation.keys.is_before o ⦃ r => r = true ↔ o.map orderingOf = some .lt ⦄ := by
  unfold evaluation.keys.is_before
  cases o with
  | none => simp
  | some o => cases o <;> simp [orderingOf]

theorem is_after_spec (o : Option math.orders.Order) :
    evaluation.keys.is_after o ⦃ r => r = true ↔ o.map orderingOf = some .gt ⦄ := by
  unfold evaluation.keys.is_after
  cases o with
  | none => simp
  | some o => cases o <;> simp [orderingOf]

/-! ## Matches -/

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l l' : List α} {m m' : List β}
    (h : List.Forall₂ R l m) (h' : List.Forall₂ R l' m') : List.Forall₂ R (l ++ l') (m ++ m') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

theorem is_in_spec {x : evaluation.values.Range} {y : KeyItem} {kind : KeyKind} (h1 : EndIs x.lower kind)
    (h2 : EndIs x.upper kind)
    (h3 : compareVals (endVal x.lower) (endVal x.upper) = some .lt) (hy : PartIs y ⟨kind, false⟩) :
    evaluation.keys.is_in x y ⦃ r => r = true ↔ PartMatches (partVal (.Range x)) (partVal y) ⦄ := by
  unfold evaluation.keys.is_in
  cases hy with
  | boolean =>
    obtain ⟨l, u⟩ := x
    simp only at h1
    cases h1
  | text =>
    obtain ⟨l, u⟩ := x
    simp only at h1
    cases h1
  | @end' e _ he =>
    simp only
    step with compare_ends_spec h1 he as ⟨o, ho⟩
    step with is_after_spec o as ⟨b, hb⟩
    have hm : PartMatches (partVal (.Range x)) (partVal (.End e)) ↔
        ∃ l, compareVals (endVal x.lower) (endVal e) = some l ∧ l ≠ .gt ∧
          compareVals (endVal x.upper) (endVal e) = some .gt := Iff.rfl
    rw [hm]
    split_ifs with hbt
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨l, hl, hg, -⟩
      rw [← ho, hb.mp hbt] at hl
      exact hg (Option.some.inj hl).symm
    · step with compare_ends_spec h2 he as ⟨o', ho'⟩
      refine spec_mono (is_after_spec o') fun r hr => ?_
      rw [hr, ho']
      constructor
      · intro hu
        have hl := compareVals_laws (kind := kind)
        have hne : compareVals (endVal x.lower) (endVal e) ≠ none :=
          hl.ordered h2.point h1.point he.point
            (by rw [hl.flip h1.point h2.point h3]; simp) (by rw [hu]; simp)
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hne
        refine ⟨l, hl, ?_, hu⟩
        rintro rfl
        rw [← ho] at hl
        exact hbt (hb.mpr hl)
      · rintro ⟨-, -, -, hu⟩
        exact hu

theorem part_matches_spec {x y : KeyItem} {part : KeyPart} (hx : PartIs x part)
    (hy : PartIs y ⟨part.kind, false⟩) : evaluation.keys.part_matches x y
      ⦃ r => r = true ↔ PartMatches (partVal x) (partVal y) ⦄ := by
  have ha : SameKind x y := ⟨part, _, hx, hy, rfl, fun _ => rfl⟩
  have hsame : (∀ v, PartMatches (partVal x) v ↔ compareParts (partVal x) v = some .eq) →
      (do let o ← evaluation.keys.compare_parts x y
          evaluation.keys.is_same o) ⦃ r => r = true ↔ PartMatches (partVal x) (partVal y) ⦄ := by
    intro hm
    step with compare_parts_spec ha as ⟨o, ho⟩
    refine spec_mono (is_same_spec o) fun r hr => ?_
    rw [hr, ho, hm]
  unfold evaluation.keys.part_matches
  cases hx with
  | boolean => exact hsame fun _ => Iff.rfl
  | text => exact hsame fun _ => Iff.rfl
  | end' he => exact hsame fun _ => by cases he <;> exact Iff.rfl
  | range h1 h2 h3 => exact is_in_spec h1 h2 h3 hy

theorem forall₂_map_left {α β γ : Type} {R : γ → β → Prop} {f : α → γ} {l : List α} {m : List β} :
    List.Forall₂ R (l.map f) m ↔ List.Forall₂ (fun a b => R (f a) b) l m :=
  List.forall₂_map_left_iff

theorem scalars_get {K : List KeyPart} {i : Nat} (h : i < K.length) (h' : i < (scalars K).length) :
    (scalars K)[i] = ⟨K[i].kind, false⟩ := by simp [scalars]

theorem key_matches_spec (a v : Slice KeyItem) {K : List KeyPart} (ha : IsKey a.val K)
    (hv : IsKey v.val (scalars K)) : evaluation.keys.key_matches a v
      ⦃ r => r = true ↔ KeyMatches (keyVal a.val) (keyVal v.val) ⦄ := by
  unfold evaluation.keys.key_matches
  have hl1 := ha.length_eq
  have hl2 := hv.length_eq
  have hl3 : (scalars K).length = K.length := by simp [scalars]
  refine spec_mono (all_loop_spec (Slice.len a) (evaluation.keys.matches_at a v)
    (P := fun i => ∀ h : i < a.val.length, ∀ h' : i < v.val.length,
      PartMatches (partVal a.val[i]) (partVal v.val[i])) (fun i hi => ?_)) fun r hr => ?_
  · have hia : i.val < a.val.length := by simpa using hi
    have hiv : i.val < v.val.length := by omega
    unfold evaluation.keys.matches_at
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxp := (List.forall₂_iff_get.mp ha).2 i.val hia (by omega)
    have hyp := (List.forall₂_iff_get.mp hv).2 i.val hiv (by omega)
    simp only [List.get_eq_getElem] at hxp hyp
    rw [scalars_get (by omega), ← hy] at hyp
    rw [← hx] at hxp
    refine spec_mono (part_matches_spec hxp hyp) fun b hb => ?_
    rw [hb, hx, hy]
    exact ⟨fun h _ _ => h, fun h => h hia hiv⟩
  · rw [hr]
    unfold KeyMatches keyVal
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
    constructor
    · intro h
      exact ⟨by omega, fun i h1 h2 => h i (by simpa using h1) h1 h2⟩
    · intro h i _ h1 h2
      exact h.2 i h1 h2

theorem parts_meet_spec {x y : KeyItem} {part : KeyPart} (hx : PartIs x part)
    (hy : PartIs y part) : evaluation.keys.parts_meet x y
      ⦃ r => r = true ↔ PartReaches (partVal x) (point (partVal y)) ⦄ := by
  have ha : SameKind x y := ⟨part, part, hx, hy, rfl, id⟩
  have hsame : point (partVal y) = partVal y →
      (∀ v, PartReaches (partVal x) v ↔ compareParts (partVal x) v = some .eq) →
      (do let o ← evaluation.keys.compare_parts x y
          evaluation.keys.is_same o)
        ⦃ r => r = true ↔ PartReaches (partVal x) (point (partVal y)) ⦄ := by
    intro hp hm
    step with compare_parts_spec ha as ⟨o, ho⟩
    refine spec_mono (is_same_spec o) fun r hr => ?_
    rw [hr, ho, hm, hp]
  unfold evaluation.keys.parts_meet
  cases hx with
  | boolean =>
    cases hy with
    | boolean => exact hsame rfl fun _ => Iff.rfl
    | end' he => cases he
  | text =>
    cases hy with
    | text => exact hsame rfl fun _ => Iff.rfl
    | end' he => cases he
  | end' he =>
    cases hy with
    | end' he' => exact hsame (by cases he' <;> rfl) fun v => endVal_reaches _ v
    | boolean => cases he
    | text => cases he
  | range h1 h2 h3 =>
    cases hy with
    | range g1 g2 g3 =>
      simp only
      step with compare_ends_spec h2 g1 as ⟨o, ho⟩
      refine spec_mono (is_after_spec o) fun r hr => ?_
      rw [hr, ho]
      exact Iff.rfl

theorem keys_meet_spec (a b : Slice KeyItem) {K : List KeyPart} (ha : IsKey a.val K)
    (hb : IsKey b.val K) : evaluation.keys.keys_meet a b
      ⦃ r => r = true ↔ Reaches (keyVal a.val) (points b.val) ⦄ := by
  unfold evaluation.keys.keys_meet
  have hl1 := ha.length_eq
  have hl2 := hb.length_eq
  refine spec_mono (all_loop_spec (Slice.len a) (evaluation.keys.meet_at a b)
    (P := fun i => ∀ h : i < a.val.length, ∀ h' : i < b.val.length,
      PartReaches (partVal a.val[i]) (point (partVal b.val[i]))) (fun i hi => ?_)) fun r hr => ?_
  · have hia : i.val < a.val.length := by simpa using hi
    have hib : i.val < b.val.length := by omega
    unfold evaluation.keys.meet_at
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxp := (List.forall₂_iff_get.mp ha).2 i.val hia (by omega)
    have hyp := (List.forall₂_iff_get.mp hb).2 i.val hib (by omega)
    simp only [List.get_eq_getElem] at hxp hyp
    rw [← hx] at hxp
    rw [← hy] at hyp
    refine spec_mono (parts_meet_spec hxp hyp) fun q hq => ?_
    rw [hq, hx, hy]
    exact ⟨fun h _ _ => h, fun h => h hia hib⟩
  · rw [hr]
    unfold Reaches keyVal points
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
    constructor
    · intro h
      exact ⟨by omega, fun i h1 h2 => h i (by simpa using h1) h1 h2⟩
    · intro h i _ h1 h2
      exact h.2 i h1 h2

/-! ## Entries -/

/-- An end without its owner. -/
def unownedEnd : End → End
  | .Measure m => .Number m.magnitude
  | e => e

theorem unowned_spec (e : End) : evaluation.indices.unowned e ⦃ r => r = unownedEnd e ⦄ := by
  cases e <;> simp [evaluation.indices.unowned, unownedEnd, end_clone, rational_clone_eq]

theorem keyEnd_end (e : End) : keyEnd (endVal e) = some (endVal (unownedEnd e)) := by
  cases e <;> rfl

/-- The base of a value that is a part of a key. -/
inductive KeyOf : Item → KeyPart → Prop
  | boolean {b} : KeyOf (.Boolean b) ⟨.Boolean, false⟩
  | number {q} : Exact q → KeyOf (.Number q) ⟨.Number, false⟩
  | ratio {q} : Exact q → KeyOf (.Ratio q) ⟨.Ratio, false⟩
  | text {t} : IsText t.val → KeyOf (.Text t) ⟨.Text, false⟩
  | date {d} : Calendar.ValidDate d → KeyOf (.Date d) ⟨.Date, false⟩
  | time {t} : Calendar.ValidTime t → KeyOf (.Time t) ⟨.Time, false⟩
  | measure {q family} : Exact q → KeyOf (.Number q) ⟨.Measure family, false⟩
  | range {x : evaluation.values.Range} {kind o} : EndIs (unownedEnd x.lower) kind →
      EndIs (unownedEnd x.upper) kind →
      compareVals (endVal (unownedEnd x.lower)) (endVal (unownedEnd x.upper)) = some o → o ≠ .gt →
      KeyOf (.Range x) ⟨kind, true⟩

/-- A part of a key, or an empty range. -/
def Loose (x : KeyItem) (part : KeyPart) : Prop :=
  PartIs x part ∨ ∃ r : evaluation.values.Range, x = .Range r ∧ part.range = true ∧
    EndIs r.lower part.kind ∧ EndIs r.upper part.kind ∧
    compareVals (endVal r.lower) (endVal r.upper) = some .eq

theorem part_of_spec {i : Item} {part : KeyPart} (h : KeyOf i part) : evaluation.indices.part_of i
    ⦃ r => keyPart (item i) = some (partVal r) ∧ Loose r part ∧
      (part.range = false → PartIs r part) ⦄ := by
  have hp : ∀ {r : KeyItem} {part : KeyPart}, PartIs r part → Loose r part ∧
      (part.range = false → PartIs r part) := fun h => ⟨.inl h, fun _ => h⟩
  unfold evaluation.indices.part_of
  cases h with
  | boolean => exact (spec_ok _).mpr ⟨rfl, hp .boolean⟩
  | number h =>
    simp only [rational_clone_eq, Std.bind_ok, spec_ok]
    exact ⟨rfl, (hp (.end' (.number h))).1, fun _ => (hp (.end' (.number h))).2 rfl⟩
  | ratio h =>
    simp only [rational_clone_eq, Std.bind_ok, spec_ok]
    exact ⟨rfl, (hp (.end' (.ratio h))).1, fun _ => (hp (.end' (.ratio h))).2 rfl⟩
  | text h =>
    simp only [text_clone, Std.bind_ok, spec_ok]
    exact ⟨rfl, (hp (.text h)).1, fun _ => (hp (.text h)).2 rfl⟩
  | date h => exact (spec_ok _).mpr ⟨rfl, hp (.end' (.date h))⟩
  | time h => exact (spec_ok _).mpr ⟨rfl, hp (.end' (.time h))⟩
  | measure h =>
    simp only [rational_clone_eq, Std.bind_ok, spec_ok]
    exact ⟨rfl, (hp (.end' (.measure h))).1, fun _ => (hp (.end' (.measure h))).2 rfl⟩
  | @range x kind o h1 h2 ho hg =>
    unfold evaluation.indices.range_key
    simp only
    step with unowned_spec as ⟨l, hl⟩
    step with unowned_spec as ⟨u, hu⟩
    subst hl hu
    refine ⟨?_, ?_, by simp⟩
    · simp only [item, keyPart, keyEnd_end, partVal]
      rfl
    · cases o with
      | lt => exact .inl (.range h1 h2 ho)
      | eq => exact .inr ⟨_, rfl, rfl, h1, h2, ho⟩
      | gt => exact absurd rfl hg

/-- The values after the first are the bases of those of a key. -/
abbrev Keys (vs : List Value) (K : List KeyPart) : Prop :=
  List.Forall₂ (fun v part => ∃ i, v = .Item i ∧ KeyOf i part) vs K

theorem mapM_append_one {α β : Type} (f : α → Option β) {l : List α} {m : List β} {a : α} {b : β}
    (hl : l.mapM f = some m) (ha : f a = some b) : (l ++ [a]).mapM f = some (m ++ [b]) := by
  rw [List.mapM_append, hl]
  simp [ha]

theorem key_of_spec (vs : Slice Value) {first : Value} {rest : List Value}
    (hvs : vs.val = first :: rest) {K : List KeyPart} (hk : Keys rest K) :
    evaluation.indices.key_of vs ⦃ r => (rest.map val).mapM keyPart = some (keyVal r.val) ∧
      List.Forall₂ Loose r.val K ∧
      ((∀ part ∈ K, part.range = false) → IsKey r.val K) ⦄ := by
  have hcap := vs.property
  have hlen : vs.val.length = rest.length + 1 := by rw [hvs]; rfl
  have hkl := hk.length_eq
  unfold evaluation.indices.key_of evaluation.indices.key_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec KeyItem × Usize) => vs.val.length - q.2.val)
    (inv := fun q => 1 ≤ q.2.val ∧ q.2.val ≤ vs.val.length ∧
      q.1.val.length = q.2.val - 1 ∧
      ((rest.take (q.2.val - 1)).map val).mapM keyPart = some (keyVal q.1.val) ∧
      List.Forall₂ Loose q.1.val (K.take (q.2.val - 1)) ∧
      ((∀ part ∈ K, part.range = false) → IsKey q.1.val (K.take (q.2.val - 1))))
  · rintro ⟨key, i⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    unfold evaluation.indices.key_of_loop.body
    simp only at h1 h2 h3 h4 h5 h6 ⊢
    split_ifs with hc
    · have hi : i.val < vs.val.length := by scalar_tac
      unfold evaluation.indices.part_at
      step as ⟨v, hv⟩
      have hir : i.val - 1 < rest.length := by omega
      have hve : v = rest[i.val - 1] := by
        rw [hv]
        simp only [hvs]
        rw [List.getElem_cons]
        simp [show ¬ i.val = 0 by omega]
      have hp := (List.forall₂_iff_get.mp hk).2 (i.val - 1) hir (by omega)
      simp only [List.get_eq_getElem] at hp
      obtain ⟨x, hx, hxk⟩ := hp
      rw [← hve] at hx
      subst hx
      simp only
      step with part_of_spec hxk as ⟨r, hr1, hr2, hr3⟩
      unfold vectors.pushed
      have hroom : key.val.length < Usize.max := by omega
      step as ⟨key', hkey'⟩
      step as ⟨i', hi'⟩
      have e1 : i'.val - 1 = (i.val - 1) + 1 := by omega
      have hrest : rest[i.val - 1]? = some (.Item x) := by
        rw [List.getElem?_eq_getElem hir, ← hve]
      have hKg : K[i.val - 1]? = some K[i.val - 1] := List.getElem?_eq_getElem (by omega)
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hkey', List.length_append, List.length_singleton]
        omega
      · rw [e1, take_next hrest, List.map_append, hkey', keyVal, List.map_append]
        exact mapM_append_one keyPart h4 hr1
      · rw [e1, take_next hKg, hkey']
        exact forall₂_append' h5 (.cons hr2 .nil)
      · intro hall
        rw [e1, take_next hKg, hkey']
        exact forall₂_append' (h6 hall) (.cons (hr3 (hall _ (List.mem_of_getElem? hKg))) .nil)
    · have hi : i.val = vs.val.length := by scalar_tac
      simp only [spec_ok]
      have e1 : i.val - 1 = rest.length := by omega
      rw [e1] at h4 h5 h6
      rw [List.take_length] at h4
      rw [hkl, List.take_length] at h5 h6
      exact ⟨h4, h5, h6⟩
  · refine ⟨by simp, by simp [hlen], by simp, ?_, ?_, ?_⟩ <;> simp [keyVal]

theorem is_empty_part_spec {x : KeyItem} {part : KeyPart} (h : Loose x part) :
    evaluation.indices.is_empty_part x ⦃ r => r = true ↔ EmptyRange (partVal x) ⦄ := by
  have hends : ∀ {r : evaluation.values.Range} {kind : KeyKind}, EndIs r.lower kind → EndIs r.upper kind →
      (do let o ← evaluation.keys.compare_ends r.lower r.upper
          evaluation.keys.is_same o) ⦃ b => b = true ↔ EmptyRange (partVal (.Range r)) ⦄ := by
    intro r kind h1 h2
    step with compare_ends_spec h1 h2 as ⟨o, ho⟩
    refine spec_mono (is_same_spec o) fun b hb => ?_
    rw [hb, ho]
    constructor
    · intro h
      exact ⟨_, _, rfl, h⟩
    · rintro ⟨a, b, he, h⟩
      obtain ⟨rfl, rfl⟩ := Val.range.inj he
      exact h
  unfold evaluation.indices.is_empty_part
  rcases h with h | ⟨r, rfl, -, h1, h2, -⟩
  · cases h with
    | boolean => simp [partVal, EmptyRange]
    | text => simp [partVal, EmptyRange]
    | @end' e _ he => cases he <;> simp [partVal, EmptyRange, endVal]
    | range h1 h2 h3 => exact hends h1 h2
  · exact hends h1 h2

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {a : α} (ha : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem matches_nothing_spec (key : Slice KeyItem) {K : List KeyPart}
    (h : List.Forall₂ Loose key.val K) : evaluation.indices.matches_nothing key
      ⦃ r => r = true ↔ ∃ v ∈ keyVal key.val, EmptyRange v ⦄ := by
  unfold evaluation.indices.matches_nothing
  refine spec_mono (any_loop_spec (Slice.len key) (evaluation.indices.empty_at key)
    (P := fun i => ∃ x, key.val[i]? = some x ∧ EmptyRange (partVal x)) (fun i hi => ?_)) fun r hr => ?_
  · have hk : i.val < key.val.length := by simpa using hi
    unfold evaluation.indices.empty_at
    step as ⟨x, hx⟩
    obtain ⟨part, -, hl⟩ := forall₂_mem h (a := x) (by rw [hx]; exact List.getElem_mem _)
    refine spec_mono (is_empty_part_spec hl) fun b hb => ?_
    rw [hb, List.getElem?_eq_getElem hk, ← hx]
    simp
  · rw [hr]
    unfold keyVal
    constructor
    · rintro ⟨i, -, x, hx, he⟩
      exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hx), he⟩
    · rintro ⟨v, hv, he⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
      exact ⟨i, by simpa using hi, x, by rw [List.getElem?_eq_getElem hi, hxi], he⟩

/-- Entries whose keys are of one type. -/
def AllKeys (es : List KeyEntry) (K : List KeyPart) : Prop := ∀ e ∈ es, IsKey e.key.val K

theorem compareKeys_refl {a : List KeyItem} {K : List KeyPart} (h : IsKey a K) :
    compareKeys (keyVal a) (keyVal a) = some .eq := by
  rw [compareKeys_points h h (.inl rfl)]
  exact (keyOrder_laws K).refl _ h.points

/-- A key without an empty range. -/
theorem loose_keyed {key : List KeyItem} {K : List KeyPart} (h : List.Forall₂ Loose key K)
    (hne : ¬ ∃ v ∈ keyVal key, EmptyRange v) : IsKey key K := by
  induction h with
  | nil => exact .nil
  | @cons x part a K hx _ ih =>
    refine .cons ?_ (ih fun ⟨v, hv, he⟩ => hne ⟨v, List.mem_cons_of_mem _ hv, he⟩)
    rcases hx with hx | ⟨r, rfl, -, -, -, he⟩
    · exact hx
    · exact absurd ⟨_, List.mem_cons_self, _, _, rfl, he⟩ hne

/-- 7.10: `entry`. -/
theorem entry_spec {p : Program} {frames : List Frame} (vs : Slice Value) {row : Usize}
    {rest : List Value} (hvs : vs.val = .Item (.Instance row) :: rest) {T : IndexType}
    (hlen : 1 ≤ T.length.val) (hrow : ∃ frame d, frames[row.val]? = some frame ∧
      scopeAt p frame = some (.Definition d) ∧ d ∈ T.definitions.val) (hk : Keys rest T.key.val) :
    evaluation.indices.entry vs ⦃ o => applyIndex .Entry (vs.val.map val) = some (out o) ∧
      (o = .Veto (.Computation .EmptyKey) ∨ ∃ x : evaluation.values.Index, o = .Value (.Item (.Index x)) ∧
        IndexIs p frames x T) ⦄ := by
  unfold evaluation.indices.entry
  have h0 : 0 < vs.val.length := by rw [hvs]; simp
  step as ⟨v, hv⟩
  have hve : v = .Item (.Instance row) := by
    rw [hv]
    simp [hvs]
  subst hve
  simp only
  step with key_of_spec vs hvs hk as ⟨key, hkey, hloose, _⟩
  have happ : applyIndex .Entry (vs.val.map val) = some (entryOut row (keyVal key.val)) := by
    rw [hvs, List.map_cons]
    change ((rest.map val).mapM keyPart).map (entryOut row) = _
    rw [hkey]
    rfl
  unfold evaluation.indices.entry_of
  have hn := matches_nothing_spec (alloc.vec.Vec.deref key) (by simpa using hloose)
  step with hn as ⟨b, hb⟩
  rw [deref_val] at hb
  split_ifs with hbt
  · unfold evaluation.outcomes.veto
    rw [spec_ok, happ, entryOut, ite_eq_left (hb.mp hbt)]
    exact ⟨rfl, .inl rfl⟩
  · have hne : ¬ ∃ v ∈ keyVal key.val, EmptyRange v := fun h => hbt (hb.mpr h)
    have hkeyed : IsKey key.val T.key.val := loose_keyed hloose hne
    unfold vectors.pushed
    step as ⟨es, hes⟩
    step as ⟨order, horder⟩
    have hes : es.val = [⟨row, key⟩] := by simpa using hes
    have horder : order.val = [0#usize] := by simpa using horder
    simp only [evaluation.indices.index_item, spec_ok]
    refine ⟨?_, .inr ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [happ, entryOut, ite_eq_right hne]
      simp [out, val, item, hes, entryVal]
    · simpa [hes] using hlen
    · intro e he
      rw [hes, List.mem_singleton] at he
      subst he
      exact hrow
    · intro e he
      rw [hes, List.mem_singleton] at he
      subst he
      exact hkeyed
    · simp [hes, horder]
    · rw [hes, List.map_singleton]
      rintro ⟨a, ha, b, hb, hab⟩
      simp only [List.mem_singleton] at ha hb
      subst ha hb
      simp only [entryVal] at hab
      rw [compareKeys_refl hkeyed] at hab
      simp at hab
    · simp [hes, Distinct]
    · simp [horder]

/-! ## The entries of indices -/

theorem append_entries_spec (es : alloc.vec.Vec KeyEntry) (more : Slice KeyEntry)
    (h : es.val.length + more.val.length ≤ Usize.max) :
    evaluation.indices.append_entries es more ⦃ r => r.val = es.val ++ more.val ⦄ := by
  unfold evaluation.indices.append_entries evaluation.indices.append_entries_loop
  refine spec_mono (build_loop_spec (Slice.len more) (fun a i => evaluation.indices.append_entry a more i)
    (fun i a => a.val = es.val ++ more.val.take i) es (by simp) (fun a i hi ha => ?_)
    (evaluation.indices.append_entries_loop.body more) fun _ _ => rfl) fun r hr => ?_
  · have hm : i.val < more.val.length := by simpa using hi
    unfold evaluation.indices.append_entry
    step as ⟨x, hx⟩
    rw [key_entry_clone, Std.bind_ok]
    unfold vectors.pushed
    have hroom : a.val.length < Usize.max := by
      rw [ha, List.length_append, List.length_take]
      omega
    step as ⟨r, hr⟩
    have hg : more.val[i.val]? = some x := by rw [hx]; exact List.getElem?_eq_getElem _
    rw [hr, ha, take_next hg, List.append_assoc]
  · rw [hr]
    simp

/-- The values are indices of at most one entry, of a kind. -/
def Entries (vs : List Value) (Q : KeyEntry → Prop) : Prop :=
  ∀ v ∈ vs, ∃ x : evaluation.values.Index, v = .Item (.Index x) ∧ x.entries.val.length ≤ 1 ∧
    ∀ e ∈ x.entries.val, Q e

theorem entries_of_spec (vs : Slice Value) {Q : KeyEntry → Prop} (h : Entries vs.val Q) :
    evaluation.indices.entries_of vs ⦃ r => r.val.map entryVal = (vs.val.map val).flatMap entriesOf ∧
      r.val.length ≤ vs.val.length ∧ ∀ e ∈ r.val, Q e ⦄ := by
  have hcap := vs.property
  unfold evaluation.indices.entries_of evaluation.indices.entries_of_loop
  refine spec_mono (build_loop_spec (Slice.len vs) (fun a i => evaluation.indices.append_index a vs i)
    (fun i a => a.val.map entryVal = ((vs.val.take i).map val).flatMap entriesOf ∧
      a.val.length ≤ i ∧ ∀ e ∈ a.val, Q e) (alloc.vec.Vec.new KeyEntry) (by simp)
    (fun a i hi ha => ?_) (evaluation.indices.entries_of_loop.body vs) fun _ _ => rfl) fun r hr => ?_
  · have hv : i.val < vs.val.length := by simpa using hi
    obtain ⟨h1, h2, h3⟩ := ha
    unfold evaluation.indices.append_index
    step as ⟨v, hve⟩
    obtain ⟨x, hx, hlen, hQ⟩ := h v (by rw [hve]; exact List.getElem_mem _)
    have hg : vs.val[i.val]? = some v := by rw [hve]; exact List.getElem?_eq_getElem _
    subst hx
    simp only
    refine spec_mono (append_entries_spec a (alloc.vec.Vec.deref x.entries)
      (by rw [deref_val]; omega)) fun r hr => ?_
    rw [deref_val] at hr
    refine ⟨?_, ?_, ?_⟩
    · rw [hr, List.map_append, h1, take_next hg, List.map_append, List.flatMap_append]
      simp [val, item, entriesOf]
    · rw [hr, List.length_append]
      omega
    · intro e he
      rw [hr, List.mem_append] at he
      rcases he with he | he
      · exact h3 e he
      · exact hQ e he
  · simpa using hr

theorem keys_entries (es : List KeyEntry) :
    (es.map entryVal).map (·.2) = es.map fun e => keyVal e.key.val := by
  rw [List.map_map]
  rfl

theorem compare_entries {es : List KeyEntry} {K : List KeyPart} (hk : AllKeys es K) {a b : KeyEntry}
    (ha : a ∈ es) (hb : b ∈ es) :
    evaluation.keys.compare_keys (alloc.vec.Vec.deref a.key) (alloc.vec.Vec.deref b.key)
      ⦃ o => o.map orderingOf = keyOrder K (points a.key.val) (points b.key.val) ⦄ := by
  refine spec_mono (compare_keys_spec _ _ ?_) fun o ho => ?_
  · rw [deref_val, deref_val]
    exact isKey_sameKind (hk a ha) (hk b hb) (.inl rfl)
  · rw [ho, deref_val, deref_val, compareKeys_points (hk a ha) (hk b hb) (.inl rfl)]

theorem unordered_entries {es : List KeyEntry} {K : List KeyPart} (hk : AllKeys es K) :
    Unordered (es.map entryVal) ↔ ∃ a ∈ es, ∃ b ∈ es,
      keyOrder K (points a.key.val) (points b.key.val) = none := by
  unfold Unordered
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    refine ⟨a, ha, b, hb, ?_⟩
    rw [← compareKeys_points (hk a ha) (hk b hb) (.inl rfl)]
    exact h
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, ?_⟩
    rw [← compareKeys_points (hk a ha) (hk b hb) (.inl rfl)] at h
    exact h

theorem have_order_entries_spec (es : Slice KeyEntry) {K : List KeyPart} (hk : AllKeys es.val K) :
    evaluation.indices.have_order es ⦃ r => r = true ↔ ¬ Unordered (es.val.map entryVal) ⦄ := by
  have hl := keyOrder_laws K
  unfold evaluation.indices.have_order
  refine spec_mono (all_loop_spec (Slice.len es) (evaluation.indices.has_order es)
    (P := fun i => ∀ a b, es.val[0]? = some a → es.val[i]? = some b →
      keyOrder K (points a.key.val) (points b.key.val) ≠ none) (fun i hi => ?_)) fun r hr => ?_
  · have he : i.val < es.val.length := by simpa using hi
    have h0 : 0 < es.val.length := by omega
    unfold evaluation.indices.has_order
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hag : es.val[0]? = some a := by rw [ha]; exact List.getElem?_eq_getElem _
    have hbg : es.val[i.val]? = some b := by rw [hb]; exact List.getElem?_eq_getElem _
    step with compare_entries hk (List.mem_of_getElem? hag) (List.mem_of_getElem? hbg) as ⟨o, ho⟩
    rw [hag, hbg]
    simp only [Option.some.injEq, forall_eq', forall_apply_eq_imp_iff, ← ho]
    cases o <;> simp
  · rw [hr, unordered_entries hk]
    constructor
    · rintro h ⟨a, ha, b, hb, hab⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have h0 : 0 < es.val.length := by omega
      have hf := hk _ (List.getElem_mem h0)
      exact hl.ordered hf.points (hk _ ha).points (hk _ hb).points
        (h i (by simpa using hi) _ _ (List.getElem?_eq_getElem h0) (List.getElem?_eq_getElem hi))
        (h j (by simpa using hj) _ _ (List.getElem?_eq_getElem h0) (List.getElem?_eq_getElem hj))
        hab
    · intro h i _ a b ha hb hab
      exact h ⟨a, List.mem_of_getElem? ha, b, List.mem_of_getElem? hb, hab⟩

/-! ## Sorting entries -/

/-- The key at a position. -/
def keyAtPos (es : List KeyEntry) (i : Nat) : List Val :=
  match es[i]? with
  | some e => points e.key.val
  | none => []

theorem keyAtPos_of {es : List KeyEntry} {i : Nat} {e : KeyEntry} (h : es[i]? = some e) :
    keyAtPos es i = points e.key.val := by
  simp [keyAtPos, h]

theorem keyAtPos_is {es : List KeyEntry} {K : List KeyPart} (hk : AllKeys es K) {i : Nat}
    (h : i < es.length) : List.Forall₂ PointIs (keyAtPos es i) K := by
  rw [keyAtPos_of (List.getElem?_eq_getElem h)]
  exact (hk _ (List.getElem_mem h)).points

open Classical in
/-- How many keys are before that at a position. -/
noncomputable def placeOf (es : List KeyEntry) (K : List KeyPart) (i : Nat) : ℚ :=
  (((Finset.range es.length).filter fun j =>
    keyOrder K (keyAtPos es j) (keyAtPos es i) = some .lt).card : ℚ)

theorem order_some {es : List KeyEntry} {K : List KeyPart} (hk : AllKeys es K)
    (ho : ¬ Unordered (es.map entryVal)) {i j : Nat} (hi : i < es.length) (hj : j < es.length) :
    ∃ o, keyOrder K (keyAtPos es i) (keyAtPos es j) = some o := by
  rw [unordered_entries hk] at ho
  refine Option.ne_none_iff_exists'.mp fun hn => ho ⟨_, List.getElem_mem hi, _, List.getElem_mem hj, ?_⟩
  rw [keyAtPos_of (List.getElem?_eq_getElem hi), keyAtPos_of (List.getElem?_eq_getElem hj)] at hn
  exact hn

theorem place_lt {es : List KeyEntry} {K : List KeyPart} (hk : AllKeys es K)
    (ho : ¬ Unordered (es.map entryVal)) {i j : Nat} (hi : i < es.length) (hj : j < es.length) :
    keyOrder K (keyAtPos es i) (keyAtPos es j) = some .lt ↔ placeOf es K i < placeOf es K j := by
  classical
  have hl := keyOrder_laws K
  have hki := keyAtPos_is hk hi
  have hkj := keyAtPos_is hk hj
  obtain ⟨o, hij⟩ := order_some hk ho hi hj
  have hsub : ∀ {a b : Nat}, a < es.length → b < es.length → ∀ {q}, q ≠ .gt →
      keyOrder K (keyAtPos es a) (keyAtPos es b) = some q →
      ((Finset.range es.length).filter fun j =>
        keyOrder K (keyAtPos es j) (keyAtPos es a) = some .lt) ⊆
      (Finset.range es.length).filter fun j =>
        keyOrder K (keyAtPos es j) (keyAtPos es b) = some .lt := by
    intro a b ha hb q hq hab m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
    exact ⟨hm.1, hl.before' (keyAtPos_is hk hm.1) (keyAtPos_is hk ha) (keyAtPos_is hk hb) hm.2 hab hq⟩
  unfold placeOf
  rw [Nat.cast_lt]
  constructor
  · intro h
    refine Finset.card_lt_card ⟨hsub hi hj (by simp) h, fun hs => ?_⟩
    have hm := hs (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩)
    rw [Finset.mem_filter, hl.refl _ hki] at hm
    simp at hm
  · intro h
    by_contra hn
    have hji := hl.flip hki hkj hij
    have hq : o.swap ≠ .gt := by
      cases o with
      | lt => exact absurd hij hn
      | eq => simp
      | gt => simp
    exact absurd (Finset.card_le_card (hsub hj hi hq hji)) (by omega)

theorem precedes_spec (es : Slice KeyEntry) {K : List KeyPart} (hk : AllKeys es.val K) (i j : Usize)
    (hi : i.val < es.val.length) (hj : j.val < es.val.length) : evaluation.keys.precedes es i j
      ⦃ r => r = true ↔
        keyOrder K (keyAtPos es.val i.val) (keyAtPos es.val j.val) = some .lt ⦄ := by
  unfold evaluation.keys.precedes
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hag : es.val[i.val]? = some a := by rw [ha]; exact List.getElem?_eq_getElem _
  have hbg : es.val[j.val]? = some b := by rw [hb]; exact List.getElem?_eq_getElem _
  step with compare_entries hk (List.mem_of_getElem? hag) (List.mem_of_getElem? hbg) as ⟨o, ho⟩
  refine spec_mono (is_before_spec o) fun r hr => ?_
  rw [hr, ho, keyAtPos_of hag, keyAtPos_of hbg]

theorem sort_entries_spec (es : Slice KeyEntry) {K : List KeyPart} (hk : AllKeys es.val K)
    (ho : ¬ Unordered (es.val.map entryVal)) : evaluation.sorting.sort_indices (.Entries es)
      ⦃ r => (r.val.map (·.val)).Perm (List.range es.val.length) ∧
        r.val.Pairwise (Earlier (placeOf es.val K)) ⦄ := by
  refine sort_spec ⟨by simp [evaluation.sorting.count], fun i j hi hj => ?_⟩ es.property
  unfold evaluation.sorting.is_first
  refine spec_mono (precedes_spec es hk i j hi hj) fun r hr => ?_
  rw [hr, place_lt hk ho hi hj]

/-! ## Conflicts -/

/-- Positions in the order of their keys. -/
structure Sorted (es : List KeyEntry) (K : List KeyPart) (order : List Usize) : Prop where
  keyed : AllKeys es K
  ordered : ¬ Unordered (es.map entryVal)
  positions : (order.map (·.val)).Perm (List.range es.length)
  earlier : order.Pairwise (Earlier (placeOf es K))

section

variable {es : List KeyEntry} {K : List KeyPart} {order : List Usize}

theorem Sorted.lt (h : Sorted es K order) {j : Usize} (hj : j ∈ order) : j.val < es.length :=
  List.mem_range.mp (h.positions.mem_iff.mp (List.mem_map_of_mem hj))

/-- A position is not after a later one. -/
theorem Sorted.le (h : Sorted es K order) {m n : Nat} (hm : m < order.length) (hn : n < order.length)
    (hmn : m ≤ n) : ∃ o, keyOrder K (keyAtPos es order[m].val) (keyAtPos es order[n].val) = some o ∧
      o ≠ .gt := by
  have hl := keyOrder_laws K
  have h1 := h.lt (List.getElem_mem hm)
  have h2 := h.lt (List.getElem_mem hn)
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · exact ⟨.eq, hl.refl _ (keyAtPos_is h.keyed h1), by simp⟩
  · obtain ⟨o, ho⟩ := order_some h.keyed h.ordered h1 h2
    refine ⟨o, ho, ?_⟩
    rintro rfl
    have hgt := hl.flip (keyAtPos_is h.keyed h1) (keyAtPos_is h.keyed h2) ho
    have := (place_lt h.keyed h.ordered h2 h1).mp hgt
    have he := List.pairwise_iff_getElem.mp h.earlier m n hm hn hlt
    rcases he with he | ⟨he, -⟩
    · exact absurd (this.trans he) (lt_irrefl _)
    · rw [he] at this
      exact lt_irrefl _ this

/-- The entries at two positions in the order conflict. -/
def ConflictAt (es : List KeyEntry) (order : List Usize) (m n : Nat) : Prop :=
  ∀ i j a b, order[m]? = some i → order[n]? = some j → es[i.val]? = some a → es[j.val]? = some b →
    Conflict (keyVal a.key.val) (keyVal b.key.val)

theorem Sorted.entry (h : Sorted es K order) {m : Nat} (hm : m < order.length) :
    ∃ i a, order[m]? = some i ∧ es[i.val]? = some a ∧ IsKey a.key.val K ∧
      keyAtPos es i.val = points a.key.val ∧ order[m] = i := by
  have h1 := h.lt (List.getElem_mem hm)
  exact ⟨order[m], es[order[m].val], List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h1,
    h.keyed _ (List.getElem_mem h1), keyAtPos_of (List.getElem?_eq_getElem h1), rfl⟩

theorem conflictAt_iff {m n : Nat} {i j : Usize} {a b : KeyEntry} (h1 : order[m]? = some i)
    (h2 : order[n]? = some j) (h3 : es[i.val]? = some a) (h4 : es[j.val]? = some b) :
    ConflictAt es order m n ↔ Conflict (keyVal a.key.val) (keyVal b.key.val) := by
  constructor
  · intro h
    exact h i j a b h1 h2 h3 h4
  · intro h i' j' a' b' h1' h2' h3' h4'
    rw [h1] at h1'
    rw [h2] at h2'
    obtain rfl := Option.some.inj h1'
    obtain rfl := Option.some.inj h2'
    rw [h3] at h3'
    rw [h4] at h4'
    obtain rfl := Option.some.inj h3'
    obtain rfl := Option.some.inj h4'
    exact h

/-- An entry that conflicts with a later one conflicts with the next. -/
theorem Sorted.next (h : Sorted es K order) (hlast : RangeLast K) {m n : Nat}
    (hn : n < order.length) (hmn : m < n) (hc : ConflictAt es order m n) :
    ConflictAt es order m (m + 1) := by
  obtain ⟨i, a, hi, ha, hka, hpa, hoi⟩ := h.entry (m := m) (by omega)
  obtain ⟨j, b, hj, hb, hkb, hpb, hoj⟩ := h.entry (m := m + 1) (by omega)
  obtain ⟨k, c, hk, hc', hkc, hpc, hok⟩ := h.entry hn
  obtain ⟨o, hab, ho⟩ := h.le (m := m) (n := m + 1) (by omega) (by omega) (by omega)
  obtain ⟨o', hbc, ho'⟩ := h.le (m := m + 1) (n := n) (by omega) hn (by omega)
  obtain ⟨o'', hac, ho''⟩ := h.le (m := m) (n := n) (by omega) hn (by omega)
  rw [hoi, hoj, hpa, hpb] at hab
  rw [hoj, hok, hpb, hpc] at hbc
  rw [hoi, hok, hpa, hpc] at hac
  rw [conflictAt_iff hi hk ha hc', conflict_iff hlast hka hkc hac ho''] at hc
  rw [conflictAt_iff hi hj ha hb, conflict_iff hlast hka hkb hab ho]
  exact reaches_between hlast hka hkb hkc.points hab hbc ho ho' hc

theorem pairwise_perm {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l m : List α}
    (h : l.Perm m) : l.Pairwise R ↔ m.Pairwise R :=
  h.pairwise_iff fun {a b} => hs a b

/-- The entries are distinct when none conflicts with the next. -/
theorem Sorted.distinct_iff (h : Sorted es K order) (hlast : RangeLast K) :
    Distinct (es.map entryVal) ↔ ∀ m, m + 1 < order.length → ¬ ConflictAt es order m (m + 1) := by
  have hkeys : Distinct (es.map entryVal) ↔ (order.map fun i =>
      match es[i.val]? with
      | some e => keyVal e.key.val
      | none => []).Pairwise fun a b => ¬ Conflict a b := by
    unfold Distinct
    rw [List.pairwise_map]
    have e1 : es.Pairwise (fun a b => ¬ Conflict (entryVal a).2 (entryVal b).2) ↔
        ((List.range es.length).map fun i => match es[i]? with
          | some e => keyVal e.key.val
          | none => []).Pairwise fun a b => ¬ Conflict a b := by
      have : ((List.range es.length).map fun i => match es[i]? with
          | some e => keyVal e.key.val
          | none => []) = es.map fun e => (entryVal e).2 := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_range] at h1
          simp [h1, entryVal]
      rw [this, List.pairwise_map]
    rw [e1]
    refine pairwise_perm (fun a b hab hba => hab (Proofs.Conflict.symm hba)) ?_
    have := (h.positions.map fun i : Nat => match es[i]? with
      | some e => keyVal e.key.val
      | none => []).symm
    rw [List.map_map] at this
    exact this
  have hat : ∀ {m n : Nat}, m < order.length → n < order.length →
      ((¬ Conflict ((order.map fun i : Usize => match es[i.val]? with
          | some e => keyVal e.key.val
          | none => [])[m]!) ((order.map fun i : Usize => match es[i.val]? with
          | some e => keyVal e.key.val
          | none => [])[n]!)) ↔ ¬ ConflictAt es order m n) := by
    intro m n hm hn
    obtain ⟨i, a, hi, ha, -, -, hoi⟩ := h.entry hm
    obtain ⟨j, b, hj, hb, -, -, hoj⟩ := h.entry hn
    rw [conflictAt_iff hi hj ha hb]
    simp [hi, hj, ha, hb]
  rw [hkeys, List.pairwise_iff_getElem]
  constructor
  · intro hd m hm
    have := hd m (m + 1) (by simp; omega) (by simpa using hm) (by omega)
    rw [← hat (by omega) hm]
    simpa [List.getElem!_eq_getElem?_getD, hm, show m < order.length by omega] using this
  · intro hd m n hm hn hmn
    simp only [List.length_map] at hm hn
    have hc : ¬ ConflictAt es order m n := fun hc =>
      hd m (by omega) (h.next hlast hn hmn hc)
    rw [← hat hm hn] at hc
    simpa [List.getElem!_eq_getElem?_getD, hm, hn] using hc

/-- The keys of distinct entries ascend. -/
theorem Sorted.ascending (h : Sorted es K order) (hlast : RangeLast K)
    (hd : Distinct (es.map entryVal)) : order.Pairwise fun i j => ∀ a b, es[i.val]? = some a →
      es[j.val]? = some b → compareKeys (keyVal a.key.val) (keyVal b.key.val) = some .lt := by
  rw [List.pairwise_iff_getElem]
  intro m n hm hn hmn a b ha hb
  obtain ⟨o, hab, ho⟩ := h.le hm hn (by omega)
  have hka := h.keyed a (List.mem_of_getElem? ha)
  have hkb := h.keyed b (List.mem_of_getElem? hb)
  rw [keyAtPos_of ha, keyAtPos_of hb] at hab
  rw [compareKeys_points hka hkb (.inl rfl), hab]
  cases o with
  | lt => rfl
  | gt => exact absurd rfl ho
  | eq =>
    have hc := conflict_equal hlast hka hkb hab
    have hc' := (conflictAt_iff (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hn) ha hb).mpr hc
    exact absurd (h.next hlast hn hmn hc') ((h.distinct_iff hlast).mp hd m (by omega))

end

theorem conflicts_at_spec (es : Slice KeyEntry) (order : Slice Usize) {K : List KeyPart}
    (h : Sorted es.val K order.val) (hlast : RangeLast K) (m : Usize)
    (hm : m.val + 1 < order.val.length) : evaluation.indices.conflicts_at es order m
      ⦃ r => r = true ↔ ConflictAt es.val order.val m.val (m.val + 1) ⦄ := by
  have hcap := order.property
  obtain ⟨i, a, hi, ha, hka, hpa, hoi⟩ := h.entry (m := m.val) (by omega)
  obtain ⟨j, b, hj, hb, hkb, hpb, hoj⟩ := h.entry (m := m.val + 1) hm
  obtain ⟨o, hab, ho⟩ := h.le (m := m.val) (n := m.val + 1) (by omega) hm (by omega)
  rw [hoi, hoj, hpa, hpb] at hab
  have hil := (List.getElem?_eq_some_iff.mp ha).1
  have hjl := (List.getElem?_eq_some_iff.mp hb).1
  unfold evaluation.indices.conflicts_at
  step as ⟨i', hi'⟩
  obtain rfl : i' = i := by rw [hi', hoi]
  step as ⟨a', ha'⟩
  obtain rfl : a' = a := by rw [ha']; exact (List.getElem?_eq_some_iff.mp ha).2
  step as ⟨m', hm'⟩
  have hml : m'.val < order.val.length := by omega
  step as ⟨j', hj'⟩
  obtain rfl : j' = j := by rw [hj', ← hoj]; congr 1
  step as ⟨b', hb'⟩
  obtain rfl : b' = b := by rw [hb']; exact (List.getElem?_eq_some_iff.mp hb).2
  refine spec_mono (keys_meet_spec _ _ (by rw [deref_val]; exact hka)
    (by rw [deref_val]; exact hkb)) fun r hr => ?_
  rw [hr, deref_val, deref_val, conflictAt_iff hi hj ha hb, conflict_iff hlast hka hkb hab ho]

theorem has_conflict_spec (es : Slice KeyEntry) (order : Slice Usize) {K : List KeyPart}
    (h : Sorted es.val K order.val) (hlast : RangeLast K) : evaluation.indices.has_conflict es order
      ⦃ r => r = true ↔ ¬ Distinct (es.val.map entryVal) ⦄ := by
  rw [h.distinct_iff hlast]
  unfold evaluation.indices.has_conflict evaluation.indices.has_conflict_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => order.val.length - q.2.val)
    (inv := fun q => (q.2.val < order.val.length ∨ q.2.val = 0) ∧
      (q.1 = true ↔ ∃ m, m < q.2.val ∧ m + 1 < order.val.length ∧
        ConflictAt es.val order.val m (m + 1)))
  · rintro ⟨any, i⟩ ⟨hi, ha⟩
    have hcap := order.property
    unfold evaluation.indices.has_conflict_loop.body
    simp only at hi ha ⊢
    have hroom : i.val < Usize.max := by scalar_tac
    step as ⟨i', hi'⟩
    split_ifs with hc hany
    · simp only [spec_ok]
      rw [ha]
      constructor
      · rintro ⟨m, -, h1, h2⟩ hn
        exact hn m h1 h2
      · intro hn
        exact ha.mp hany
    · have hm : i.val + 1 < order.val.length := by scalar_tac
      step with conflicts_at_spec es order h hlast i hm as ⟨b, hb⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb]
      constructor
      · intro hcon
        exact ⟨i.val, by omega, hm, hcon⟩
      · rintro ⟨m, h1, h2, h3⟩
        rcases Nat.lt_or_ge m i.val with hl | hl
        · exact absurd (ha.mpr ⟨m, hl, h2, h3⟩) hany
        · obtain rfl : m = i.val := by omega
          exact h3
    · have hm : ¬ i.val + 1 < order.val.length := by scalar_tac
      simp only [spec_ok]
      rw [ha]
      constructor
      · rintro ⟨m, -, h1, h2⟩ hn
        exact hn m h1 h2
      · intro hn
        by_contra hno
        exact hn fun m hm' hcon => hno ⟨m, by omega, hm', hcon⟩
  · exact ⟨by simp, by simp⟩

/-! ## `index` and `unique` -/

/-- 7.10: `index`. -/
theorem index_spec {p : Program} {frames : List Frame} {T : IndexType}
    (hlast : RangeLast T.key.val) (vs : Slice Value) (hlen : vs.val.length ≤ T.length.val)
    (h : Entries vs.val fun e => (∃ frame d, frames[e.row.val]? = some frame ∧
      scopeAt p frame = some (.Definition d) ∧ d ∈ T.definitions.val) ∧ IsKey e.key.val T.key.val) :
    evaluation.indices.index vs ⦃ o => out o = indexOut (vs.val.map val) ∧
      (o = .Veto (.Computation .NoOrdering) ∨ o = .Veto (.Computation .DuplicateKey) ∨
        ∃ x : evaluation.values.Index, o = .Value (.Item (.Index x)) ∧ IndexIs p frames x T) ⦄ := by
  classical
  unfold evaluation.indices.index
  step with entries_of_spec vs h as ⟨es, hes, hel, heq⟩
  have hk : AllKeys es.val T.key.val := fun e he => (heq e he).2
  unfold evaluation.indices.ordered_index
  have ho := have_order_entries_spec (alloc.vec.Vec.deref es) (K := T.key.val)
    (by rw [deref_val]; exact hk)
  step with ho as ⟨b, hb⟩
  rw [deref_val] at hb
  have hi : indexOut (vs.val.map val) = if Unordered (es.val.map entryVal) then
      Out.veto (.computation .NoOrdering)
      else if Distinct (es.val.map entryVal) then Out.value (.index (es.val.map entryVal))
      else Out.veto (.computation .DuplicateKey) := by
    unfold indexOut
    simp only [← hes]
  split_ifs with hbt
  · have hord := hb.mp hbt
    have hsort := sort_entries_spec (alloc.vec.Vec.deref es) (K := T.key.val)
      (by rw [deref_val]; exact hk) (by rw [deref_val]; exact hord)
    step with hsort as ⟨order, h1, h2⟩
    rw [deref_val] at h1 h2
    have hs : Sorted es.val T.key.val order.val := ⟨hk, hord, h1, h2⟩
    unfold evaluation.indices.index_of
    have hc := has_conflict_spec (alloc.vec.Vec.deref es) (alloc.vec.Vec.deref order)
      (K := T.key.val) (by rw [deref_val, deref_val]; exact hs) hlast
    step with hc as ⟨c, hc⟩
    rw [deref_val] at hc
    rw [ite_eq_right hord] at hi
    split_ifs with hct
    · have hnd := hc.mp hct
      unfold evaluation.outcomes.veto
      rw [spec_ok, hi, ite_eq_right hnd]
      exact ⟨rfl, .inr (.inl rfl)⟩
    · have hd : Distinct (es.val.map entryVal) := not_not.mp fun hn => hct (hc.mpr hn)
      unfold evaluation.indices.index_item
      rw [spec_ok, hi, ite_eq_left hd]
      refine ⟨rfl, .inr (.inr ⟨_, rfl, ?_⟩)⟩
      exact ⟨by simp only; omega, fun e he => (heq e he).1, hk, h1, hord, hd,
        hs.ascending hlast hd⟩
  · have hn : Unordered (es.val.map entryVal) := not_not.mp fun hn => hbt (hb.mpr hn)
    unfold evaluation.outcomes.veto
    rw [spec_ok, hi, ite_eq_left hn]
    exact ⟨rfl, .inl rfl⟩

/-- 7.10: `unique`. -/
theorem unique_spec {K : List KeyPart} (hlast : RangeLast K) (vs : Slice Value)
    (h : Entries vs.val fun e => IsKey e.key.val K) :
    evaluation.indices.unique vs ⦃ o => out o = uniqueOut (vs.val.map val) ∧
      (o = .Veto (.Computation .NoOrdering) ∨ ∃ b, o = .Value (.Item (.Boolean b))) ⦄ := by
  classical
  unfold evaluation.indices.unique
  step with entries_of_spec vs h as ⟨es, hes, hel, heq⟩
  have hk : AllKeys es.val K := heq
  unfold evaluation.indices.unique_entries
  have ho := have_order_entries_spec (alloc.vec.Vec.deref es) (K := K)
    (by rw [deref_val]; exact hk)
  step with ho as ⟨b, hb⟩
  rw [deref_val] at hb
  have hi : uniqueOut (vs.val.map val) = if Unordered (es.val.map entryVal) then
      Out.veto (.computation .NoOrdering)
      else Out.value (.boolean (decide (Distinct (es.val.map entryVal)))) := by
    unfold uniqueOut
    simp only [← hes]
  split_ifs with hbt
  · have hord := hb.mp hbt
    have hsort := sort_entries_spec (alloc.vec.Vec.deref es) (K := K)
      (by rw [deref_val]; exact hk) (by rw [deref_val]; exact hord)
    step with hsort as ⟨order, h1, h2⟩
    rw [deref_val] at h1 h2
    have hs : Sorted es.val K order.val := ⟨hk, hord, h1, h2⟩
    have hc := has_conflict_spec (alloc.vec.Vec.deref es) (alloc.vec.Vec.deref order)
      (K := K) (by rw [deref_val, deref_val]; exact hs) hlast
    step with hc as ⟨c, hc⟩
    rw [deref_val] at hc
    rw [ite_eq_right hord] at hi
    unfold evaluation.outcomes.boolean
    rw [spec_ok, hi]
    refine ⟨?_, .inr ⟨_, rfl⟩⟩
    have hce : (!c) = decide (Distinct (es.val.map entryVal)) := by
      cases c with
      | true => simpa using hc.mp rfl
      | false =>
        have : Distinct (es.val.map entryVal) := not_not.mp fun hn => by simpa using hc.mpr hn
        simpa using this
    simp [out, val, item, ← hce]
  · have hn : Unordered (es.val.map entryVal) := not_not.mp fun hn => hbt (hb.mpr hn)
    unfold evaluation.outcomes.veto
    rw [spec_ok, hi, ite_eq_left hn]
    exact ⟨rfl, .inl rfl⟩

/-! ## `lookup` -/

theorem index_sorted {p : Program} {frames : List Frame} {x : evaluation.values.Index} {T : IndexType}
    (h : IndexIs p frames x T) : Sorted x.entries.val T.key.val x.order.val where
  keyed := h.keys
  ordered := h.comparable
  positions := h.positions
  earlier := by
    refine h.ascending.imp_of_mem fun {i j} hi hj hlt => .inl ?_
    have hil : i.val < x.entries.val.length :=
      List.mem_range.mp (h.positions.mem_iff.mp (List.mem_map_of_mem hi))
    have hjl : j.val < x.entries.val.length :=
      List.mem_range.mp (h.positions.mem_iff.mp (List.mem_map_of_mem hj))
    have ha := List.getElem?_eq_getElem hil
    have hb := List.getElem?_eq_getElem hjl
    refine (place_lt h.keys h.comparable hil hjl).mp ?_
    rw [keyAtPos_of ha, keyAtPos_of hb, ← compareKeys_points (h.keys _ (List.getElem_mem hil))
      (h.keys _ (List.getElem_mem hjl)) (.inl rfl)]
    exact hlt _ _ ha hb

section

variable {p : Program} {frames : List Frame} {x : evaluation.values.Index} {T : IndexType}
  {v : alloc.vec.Vec KeyItem}

/-- What is known where an index is searched for values. -/
structure Searching (p : Program) (frames : List Frame) (x : evaluation.values.Index) (T : IndexType)
    (v : List KeyItem) : Prop where
  index : IndexIs p frames x T
  last : RangeLast T.key.val
  values : IsKey v (scalars T.key.val)
  comparable : ∀ e ∈ x.entries.val, keyOrder T.key.val (points e.key.val) (points v) ≠ none

theorem Searching.pointsOf {v : List KeyItem} (h : Searching p frames x T v) {e : KeyEntry}
    (he : e ∈ x.entries.val) : List.Forall₂ PointIs (points v) T.key.val :=
  value_points (h.index.keys e he) h.values

/-- The order of the entry at a position and the values. -/
noncomputable def orderAt (x : evaluation.values.Index) (T : IndexType) (v : List KeyItem) (m : Nat) :
    Option Ordering :=
  match x.order.val[m]? with
  | some i => keyOrder T.key.val (keyAtPos x.entries.val i.val) (points v)
  | none => none

theorem Searching.orderAt_of {v : List KeyItem} (h : Searching p frames x T v) {m : Nat}
    (hm : m < x.order.val.length) : ∃ e o, x.entries.val[x.order.val[m].val]? = some e ∧
      IsKey e.key.val T.key.val ∧ orderAt x T v m = some o ∧
      keyOrder T.key.val (points e.key.val) (points v) = some o ∧
      keyAtPos x.entries.val x.order.val[m].val = points e.key.val := by
  obtain ⟨i, e, hi, he, hk, hp, hoi⟩ := (index_sorted h.index).entry hm
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (h.comparable e (List.mem_of_getElem? he))
  subst hoi
  refine ⟨e, o, he, hk, ?_, ho, hp⟩
  unfold orderAt
  rw [hi]
  simp only
  rw [hp, ho]

theorem Searching.monotone {v : List KeyItem} (h : Searching p frames x T v) {m n : Nat}
    (hn : n < x.order.val.length) (hmn : m ≤ n) (hg : orderAt x T v n ≠ some .gt) :
    orderAt x T v m ≠ some .gt := by
  have hl := keyOrder_laws T.key.val
  have hm : m < x.order.val.length := by omega
  obtain ⟨a, o, ha, hka, ho, hao, hpa⟩ := h.orderAt_of hm
  obtain ⟨b, o', hb, hkb, ho', hbo, hpb⟩ := h.orderAt_of hn
  obtain ⟨q, hq, hqg⟩ := (index_sorted h.index).le hm hn hmn
  rw [hpa, hpb] at hq
  have hv := h.pointsOf (List.mem_of_getElem? ha)
  obtain ⟨r, hr, hrg⟩ := hl.trans _ _ _ _ _ hka.points hkb.points hv hq hbo
  rw [hao] at hr
  obtain rfl := Option.some.inj hr
  rw [ho'] at hg
  rw [ho]
  exact fun he => hrg hqg (fun hc => hg (by rw [hc])) (Option.some.inj he)

theorem search_next_spec (h : Searching p frames x T v.val) (s : evaluation.indices.Search)
    (hlh : s.low.val < s.high.val) (hh : s.high.val ≤ x.order.val.length) :
    evaluation.indices.search_next x (alloc.vec.Vec.deref v) s ⦃ s' =>
      s.low.val ≤ s'.low.val ∧ s'.low.val ≤ s'.high.val ∧ s'.high.val ≤ s.high.val ∧
      s'.high.val - s'.low.val < s.high.val - s.low.val ∧
      ((∀ m, m < s.low.val → orderAt x T v.val m ≠ some .gt) →
        ∀ m, m < s'.low.val → orderAt x T v.val m ≠ some .gt) ∧
      ((∀ m, s.high.val ≤ m → m < x.order.val.length → orderAt x T v.val m = some .gt) →
        ∀ m, s'.high.val ≤ m → m < x.order.val.length → orderAt x T v.val m = some .gt) ⦄ := by
  unfold evaluation.indices.search_next
  have hcap := x.order.property
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨middle, hm⟩
  have hml : middle.val < x.order.val.length := by scalar_tac
  have hlo : s.low.val ≤ middle.val := by scalar_tac
  have hmh : middle.val < s.high.val := by scalar_tac
  obtain ⟨e, o, he, hk, ho, heo, hpe⟩ := h.orderAt_of hml
  step as ⟨i2, hi2⟩
  have hi2 : i2 = x.order.val[middle.val] := hi2
  have hel := (List.getElem?_eq_some_iff.mp he).1
  rw [← hi2] at he hel
  step as ⟨e', he'⟩
  obtain rfl : e' = e := by rw [he']; exact (List.getElem?_eq_some_iff.mp he).2
  have hc := compare_keys_spec (alloc.vec.Vec.deref e'.key) (alloc.vec.Vec.deref v)
    (by rw [deref_val, deref_val]; exact isKey_sameKind hk h.values (.inr rfl))
  step with hc as ⟨c, hc⟩
  rw [deref_val, deref_val, compareKeys_points hk h.values (.inr rfl), heo] at hc
  step with is_after_spec c as ⟨b, hb⟩
  rw [hc, ← ho] at hb
  split_ifs with hbt
  · simp only [spec_ok]
    refine ⟨le_refl _, hlo, by omega, by omega, fun h => h, fun hg m h1 h2 => ?_⟩
    by_contra hn
    exact h.monotone h2 h1 hn (hb.mp hbt)
  · step as ⟨i3, hi3⟩
    refine ⟨by omega, by omega, le_refl _, by omega, fun hg m h1 => ?_, fun h => h⟩
    exact h.monotone hml (by omega) fun hc => hbt (hb.mpr hc)

theorem search_spec (h : Searching p frames x T v.val) :
    evaluation.indices.search x (alloc.vec.Vec.deref v) ⦃ c => c.val ≤ x.order.val.length ∧
      (∀ m, m < c.val → orderAt x T v.val m ≠ some .gt) ∧
      ∀ m, c.val ≤ m → m < x.order.val.length → orderAt x T v.val m = some .gt ⦄ := by
  unfold evaluation.indices.search evaluation.indices.search_loop
  apply loop.spec_decr_nat (measure := fun (s : evaluation.indices.Search) => s.high.val - s.low.val)
    (inv := fun s => s.low.val ≤ s.high.val ∧ s.high.val ≤ x.order.val.length ∧
      (∀ m, m < s.low.val → orderAt x T v.val m ≠ some .gt) ∧
      ∀ m, s.high.val ≤ m → m < x.order.val.length → orderAt x T v.val m = some .gt)
  · rintro s ⟨h1, h2, h3, h4⟩
    unfold evaluation.indices.search_loop.body
    split_ifs with hc
    · have hlt : s.low.val < s.high.val := by scalar_tac
      step with search_next_spec h s hlt h2 as ⟨s', g1, g2, g3, g4, g5, g6⟩
      exact ⟨g2, by omega, g5 h3, g6 h4, g4⟩
    · have he : s.low.val = s.high.val := by scalar_tac
      simp only [spec_ok]
      exact ⟨by omega, h3, fun m hm => h4 m (by omega)⟩
  · exact ⟨by simp, by simp, by simp, fun m h1 h2 => by simp at h1; omega⟩

theorem Searching.matches (h : Searching p frames x T v.val) {e : KeyEntry}
    (he : e ∈ x.entries.val) : KeyMatches (keyVal e.key.val) (keyVal v.val) ↔
      (∃ o, keyOrder T.key.val (points e.key.val) (points v.val) = some o ∧ o ≠ .gt) ∧
        Reaches (keyVal e.key.val) (points v.val) := by
  have hv : keyVal v.val = points v.val := by
    unfold keyVal points
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨part, hp, hy⟩ := forall₂_mem h.values hy
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
    generalize hq : (⟨q.kind, false⟩ : KeyPart) = r at hy
    cases hy with
    | boolean => rfl
    | text => rfl
    | end' he => cases he <;> rfl
    | range => simp at hq
  rw [hv]
  exact matches_iff h.last (h.index.keys e he) (h.pointsOf he)

/-- The entries that match values are the last that is not after them. -/
theorem Searching.only (h : Searching p frames x T v.val) {c : Usize}
    (h1 : ∀ m, m < c.val → orderAt x T v.val m ≠ some .gt)
    (h2 : ∀ m, c.val ≤ m → m < x.order.val.length → orderAt x T v.val m = some .gt)
    {e : KeyEntry} (he : e ∈ x.entries.val) (hm : KeyMatches (keyVal e.key.val) (keyVal v.val)) :
    0 < c.val ∧ ∀ hl : c.val - 1 < x.order.val.length,
      x.entries.val[x.order.val[c.val - 1].val]? = some e := by
  have hl := keyOrder_laws T.key.val
  have hs := index_sorted h.index
  -- the position of the entry in the order
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
  have hmem : k ∈ x.order.val.map (·.val) := hs.positions.mem_iff.mpr (List.mem_range.mpr hk)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨m, hmo, rfl⟩ := List.getElem_of_mem hi
  have hem : x.entries.val[x.order.val[m].val]? = some e := by
    rw [List.getElem?_eq_getElem hk, hke]
  obtain ⟨⟨o, ho, hog⟩, hr⟩ := (h.matches he).mp hm
  obtain ⟨e', o', he', -, hoa, heo, -⟩ := h.orderAt_of hmo
  rw [hem] at he'
  obtain rfl := Option.some.inj he'
  rw [ho] at heo
  obtain rfl := Option.some.inj heo
  have hmc : m < c.val := by
    by_contra hn
    have := h2 m (by omega) hmo
    rw [hoa] at this
    exact hog (Option.some.inj this)
  refine ⟨by omega, fun hcl => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hmc) with heq | hlt
  · subst heq
    exact hem
  · -- an entry between the one that matches and the values conflicts with it
    exfalso
    obtain ⟨b, q, hb, hkb, hqa, hbq, hpb⟩ := h.orderAt_of hcl
    have hqg : q ≠ .gt := fun hq => h1 (c.val - 1) (by omega) (by rw [hqa, hq])
    obtain ⟨r, hr', hrg⟩ := hs.le hmo hcl (by omega)
    rw [keyAtPos_of hem, hpb] at hr'
    have hka := h.index.keys e he
    have hreach := reaches_between h.last hka hkb (h.pointsOf he) hr' hbq hrg hqg hr
    have hcon := (conflict_iff h.last hka hkb hr' hrg).mpr hreach
    have hat := (conflictAt_iff (List.getElem?_eq_getElem hmo) (List.getElem?_eq_getElem hcl)
      hem hb).mpr hcon
    exact (hs.distinct_iff h.last).mp h.index.distinct m (by omega)
      (hs.next h.last hcl hlt hat)

theorem find_entries (es : List KeyEntry) (P : List Val → Prop) [DecidablePred P] :
    (es.map entryVal).find? (fun e => decide (P e.2)) =
      (es.find? fun e => decide (P (keyVal e.key.val))).map entryVal := by
  rw [List.find?_map]
  rfl

theorem find_entry_spec (h : IndexIs p frames x T) (hlast : RangeLast T.key.val)
    (hv : IsKey v.val (scalars T.key.val)) : evaluation.indices.find_entry x (alloc.vec.Vec.deref v)
      ⦃ o => out o = lookupOut (x.entries.val.map entryVal) (keyVal v.val) ∧
        (o = .Veto (.Computation .NoOrdering) ∨ o = .Veto (.Computation .NoMatch) ∨
          ∃ e ∈ x.entries.val, o = .Value (.Item (.Instance e.row))) ⦄ := by
  classical
  have hl := keyOrder_laws T.key.val
  have hcmp : ∀ e ∈ x.entries.val, compareKeys (keyVal e.key.val) (keyVal v.val) =
      keyOrder T.key.val (points e.key.val) (points v.val) :=
    fun e he => compareKeys_points (h.keys e he) hv (.inr rfl)
  unfold evaluation.indices.find_entry
  step with alloc.vec.Vec.is_empty.spec as ⟨b, hb⟩
  split_ifs with hbt
  · have hnil : x.entries.val = [] := by simpa [hbt] using hb
    unfold evaluation.outcomes.veto
    rw [spec_ok, hnil]
    refine ⟨?_, .inr (.inl rfl)⟩
    simp [out, why, lookupOut]
  · have hne : x.entries.val ≠ [] := by
      intro hnil
      simp [hnil] at hb
      exact hbt hb
    have h0 : 0 < x.entries.val.length := List.length_pos_of_ne_nil hne
    step as ⟨e0, he0⟩
    have hm0 : e0 ∈ x.entries.val := by rw [he0]; exact List.getElem_mem _
    have hc := compare_keys_spec (alloc.vec.Vec.deref e0.key) (alloc.vec.Vec.deref v)
      (by rw [deref_val, deref_val]; exact isKey_sameKind (h.keys _ hm0) hv (.inr rfl))
    step with hc as ⟨c, hc⟩
    rw [deref_val, deref_val, hcmp e0 hm0] at hc
    have hvp := value_points (h.keys e0 hm0) hv
    have hex : (∃ e ∈ x.entries.val.map entryVal, compareKeys e.2 (keyVal v.val) = none) ↔
        ∃ e ∈ x.entries.val, keyOrder T.key.val (points e.key.val) (points v.val) = none := by
      constructor
      · rintro ⟨y, hy, hn⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        exact ⟨e, he, by rw [← hcmp e he]; exact hn⟩
      · rintro ⟨e, he, hn⟩
        exact ⟨_, List.mem_map_of_mem he, by rw [← hcmp e he] at hn; exact hn⟩
    cases c with
    | none =>
      simp only [Option.isNone_none, ite_true, evaluation.outcomes.veto, spec_ok]
      have : ∃ e ∈ x.entries.val.map entryVal, compareKeys e.2 (keyVal v.val) = none :=
        hex.mpr ⟨e0, hm0, hc.symm⟩
      unfold lookupOut
      rw [ite_eq_left this]
      exact ⟨rfl, .inl (by trivial)⟩
    | some o0 =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      have hsome : ∀ e ∈ x.entries.val,
          keyOrder T.key.val (points e.key.val) (points v.val) ≠ none := by
        intro e he
        have h1 : keyOrder T.key.val (points e0.key.val) (points e.key.val) ≠ none := by
          intro hn
          exact h.comparable ((unordered_entries h.keys).mpr ⟨e0, hm0, e, he, hn⟩)
        exact hl.ordered (IsKey.points (h.keys e0 hm0)) (IsKey.points (h.keys e he)) hvp h1
          (by rw [← hc]; simp)
      have hs : Searching p frames x T v.val := ⟨h, hlast, hv, hsome⟩
      have hnone : ¬ ∃ e ∈ x.entries.val.map entryVal, compareKeys e.2 (keyVal v.val) = none := by
        rw [hex]
        rintro ⟨e, he, hn⟩
        exact hsome e he hn
      have hlo : lookupOut (x.entries.val.map entryVal) (keyVal v.val) =
          (match (x.entries.val.map entryVal).find? fun e =>
              decide (KeyMatches e.2 (keyVal v.val)) with
            | some e => Out.value (.instance e.1)
            | none => .veto (.computation .NoMatch)) := by
        unfold lookupOut
        rw [ite_eq_right hnone]
        congr!
      rw [hlo]
      step with search_spec hs as ⟨c, g1, g2, g3⟩
      unfold evaluation.indices.find_last
      have hempty : (∀ e ∈ x.entries.val, ¬ KeyMatches (keyVal e.key.val) (keyVal v.val)) →
          (match (x.entries.val.map entryVal).find? fun e =>
              decide (KeyMatches e.2 (keyVal v.val)) with
            | some e => Out.value (.instance e.1)
            | none => .veto (.computation .NoMatch)) = .veto (.computation .NoMatch) := by
        intro hall
        have : (x.entries.val.map entryVal).find? (fun e =>
            decide (KeyMatches e.2 (keyVal v.val))) = none := by
          rw [List.find?_eq_none]
          intro y hy
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
          intro hd
          exact hall e he (of_decide_eq_true hd)
        rw [this]
      split_ifs with hc0
      · unfold evaluation.outcomes.veto
        rw [spec_ok, hempty]
        · exact ⟨rfl, .inr (.inl rfl)⟩
        · intro e he hm
          have := (hs.only g2 g3 he hm).1
          have : c.val = 0 := by rw [hc0]; rfl
          omega
      · have hcpos : 0 < c.val := by scalar_tac
        step as ⟨i, hi⟩
        have hil : i.val < x.order.val.length := by omega
        obtain ⟨e, o, he, hk, -, -, -⟩ := hs.orderAt_of hil
        step as ⟨i1, hi1⟩
        have hi1 : i1 = x.order.val[i.val] := hi1
        rw [← hi1] at he
        have hel := (List.getElem?_eq_some_iff.mp he).1
        step as ⟨e', he'⟩
        obtain rfl : e' = e := by rw [he']; exact (List.getElem?_eq_some_iff.mp he).2
        have hme : e' ∈ x.entries.val := List.mem_of_getElem? he
        unfold evaluation.indices.found
        have hm := key_matches_spec (alloc.vec.Vec.deref e'.key) (alloc.vec.Vec.deref v)
          (by rw [deref_val]; exact hk) (by rw [deref_val]; exact hv)
        step with hm as ⟨b', hb'⟩
        rw [deref_val, deref_val] at hb'
        -- what matches is this entry
        have honly : ∀ f ∈ x.entries.val, KeyMatches (keyVal f.key.val) (keyVal v.val) → f = e' := by
          intro f hf hfm
          have h3 := (hs.only g2 g3 hf hfm).2 (by omega)
          have hidx : x.order.val[c.val - 1] = i1 := by
            rw [hi1]
            congr 1
            omega
          rw [hidx, he] at h3
          exact (Option.some.inj h3).symm
        split_ifs with hbt'
        · rw [spec_ok]
          have hmatch := hb'.mp hbt'
          refine ⟨?_, .inr (.inr ⟨e', hme, rfl⟩)⟩
          have hfind : ∃ f, (x.entries.val.map entryVal).find? (fun e =>
              decide (KeyMatches e.2 (keyVal v.val))) = some (entryVal f) ∧ f = e' := by
            rw [find_entries x.entries.val fun k => KeyMatches k (keyVal v.val)]
            cases hf : x.entries.val.find? (fun e =>
                decide (KeyMatches (keyVal e.key.val) (keyVal v.val))) with
            | none =>
              rw [List.find?_eq_none] at hf
              exact absurd hmatch (by simpa using hf e' hme)
            | some f =>
              refine ⟨f, rfl, honly f (List.mem_of_find?_eq_some hf) ?_⟩
              simpa using List.find?_some hf
          obtain ⟨f, hf, rfl⟩ := hfind
          rw [hf]
          rfl
        · unfold evaluation.outcomes.veto
          rw [spec_ok, hempty]
          · exact ⟨rfl, .inr (.inl rfl)⟩
          · intro f hf hfm
            obtain rfl := honly f hf hfm
            exact hbt' (hb'.mpr hfm)

end

/-- 7.10: `lookup`. -/
theorem lookup_spec {p : Program} {frames : List Frame} (vs : Slice Value) {x : evaluation.values.Index}
    {rest : List Value} (hvs : vs.val = .Item (.Index x) :: rest) {T : IndexType}
    (hx : IndexIs p frames x T) (hlast : RangeLast T.key.val)
    (hk : Keys rest (scalars T.key.val)) :
    evaluation.indices.lookup vs ⦃ o => applyIndex .Lookup (vs.val.map val) = some (out o) ∧
      (o = .Veto (.Computation .NoOrdering) ∨ o = .Veto (.Computation .NoMatch) ∨
        ∃ e ∈ x.entries.val, o = .Value (.Item (.Instance e.row))) ⦄ := by
  unfold evaluation.indices.lookup
  have h0 : 0 < vs.val.length := by rw [hvs]; simp
  step as ⟨v, hv⟩
  have hve : v = .Item (.Index x) := by
    rw [hv]
    simp [hvs]
  subst hve
  simp only
  step with key_of_spec vs hvs hk as ⟨key, hkey, _, hscalar⟩
  have hkv : IsKey key.val (scalars T.key.val) := hscalar (by simp [scalars])
  refine spec_mono (find_entry_spec hx hlast hkv) fun o ho => ⟨?_, ho.2⟩
  rw [hvs, List.map_cons]
  change ((rest.map val).mapM keyPart).map (lookupOut (x.entries.val.map entryVal)) = _
  rw [hkey, Option.map_some, ho.1]

end Lemma.Proofs
