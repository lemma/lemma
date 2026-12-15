module

public import Proofs.Query.RustLists2KeyedSets

/-! Part C8 of goal 5, run 6: **the rep forms of `unique` and `index` over the places the Rust looks
up**, a prefix of the places of `KeyLook` (finding of run 5).

`choice_of` looks up the key places of an instance in order, up to and with the first whose set is
empty (`reps_in_order`); places after it need not be given. `keysUpto A ps` are those places, and
`KeyLookP` the places looked up for an element: its place, and per instance it may be the key
places up to and with the first empty one. Exact records at these places decide the same as exact
records at every place of `KeyLook` (`keys_rep'`): an empty place looked up makes the choice
incomplete whatever comes after it, and a complete choice looks up all its key places.

The originals (`keys_rep`, `keyed_list_*` of RustLists2KeyedSets.lean) are kept; the versions here
carry a prime. `keyed_list_none'` needs no exact record at all: one element that may not be keyed
leaves no run. -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide

/-! ## The key places looked up -/

/-- The key places up to and with the first whose set is empty. -/
def keysUpto (A : Place → ARep) : List Place → List Place
  | [] => []
  | p :: ps => p :: (if (A p).isEmptyB then [] else keysUpto A ps)

theorem keysUpto_sub {A : Place → ARep} : ∀ {ps : List Place} {p : Place}, p ∈ keysUpto A ps → p ∈ ps
  | [], _, h => by simp [keysUpto] at h
  | q :: ps, p, h => by
    simp only [keysUpto, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · split at h
      · simp at h
      · exact List.mem_cons_of_mem _ (keysUpto_sub h)

theorem keysUpto_full {A : Place → ARep} :
    ∀ {ps : List Place}, (ps.all fun p => !(A p).isEmptyB) = true → keysUpto A ps = ps
  | [], _ => rfl
  | q :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [keysUpto, h.1, Bool.false_eq_true, ↓reduceIte, keysUpto_full h.2]

theorem isEmptyB_of_values {r : ARep} {u : Value} (h : u ∈ r.values) : r.isEmptyB = false := by
  cases r with
  | top p => rfl
  | single x => rfl
  | plain f p =>
    simp only [ARep.values, List.mem_append, List.mem_map] at h
    simp only [ARep.isEmptyB, AParts.isEmpty, Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false, List.isEmpty_eq_false_iff, ne_eq]
    right
    rcases h with (h | ⟨j, hj, -⟩) | h
    · left; left; exact List.ne_nil_of_mem h
    · left; right; exact List.ne_nil_of_mem hj
    · right; exact List.ne_nil_of_mem h

/-- A key place with a value of its set is looked up when every one before it has one. -/
theorem keysUpto_mem_of {A : Place → ARep} {ps : List Place} {vs : List Value}
    (hF : List.Forall₂ (fun p u => u ∈ (A p).values) ps vs) {q : Place} (hq : q ∈ ps) :
    q ∈ keysUpto A ps := by
  induction hF with
  | nil => simp at hq
  | @cons a u ps' vs' hu _ ih =>
    simp only [keysUpto, isEmptyB_of_values hu, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
    rcases List.mem_cons.mp hq with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

variable {w : World}

/-- **A choice is complete** (every key place has an outcome) exactly when no key place looked up
is empty, given exact records at the places looked up. -/
theorem keysUpto_all {B : Place → ARec} :
    ∀ {ps : List Place}, (∀ p ∈ keysUpto (repOf B) ps, ARec.Rep w p (B p)) →
      ((ps.all fun p => !(repOf B p).isEmptyB) = true ↔ ∀ p ∈ ps, ∃ x, MayOut w p x)
  | [], _ => by simp
  | q :: ps, hR => by
    have hq := hR q (by simp [keysUpto])
    have he := rep_isEmpty hq
    simp only [List.all_cons, Bool.and_eq_true, List.forall_mem_cons]
    cases hb : (repOf B q).isEmptyB with
    | true =>
      have : ¬ ∃ o, MayOut w q o := he.mp hb
      simp only [Bool.not_true, Bool.false_eq_true, false_and, false_iff, not_and]
      exact fun h => absurd h this
    | false =>
      have hq' : ∃ o, MayOut w q o := by
        by_contra hn
        have := he.mpr hn
        rw [hb] at this
        cases this
      have ih := keysUpto_all (ps := ps) (fun p hp => hR p (by
        simp only [keysUpto, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        exact Or.inr hp))
      simp only [Bool.not_false, true_and, ih, hq', true_and]

/-- The places the Rust looks up for an element (`element_keys`, `choice_of`): its place, and the
key places of every instance it may be, up to and with the first whose set is empty. -/
def KeyLookP (w : World) (A : Place → ARec) (t : Thunk) (r : Place) : Prop :=
  r ∈ t.reads ∨ ∃ j ps, ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧
    r ∈ keysUpto (repOf A) ps

theorem keyLookP_keyLook {A : Place → ARec} {t : Thunk} {r : Place} (h : KeyLookP w A t r) :
    KeyLook w t r := by
  rcases h with h | ⟨j, ps, hf, hp, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, ps, hf, hp, keysUpto_sub hr⟩

/-! ## The rep forms over the places looked up -/

section Elem

variable {A : Place → ARec} {t : Thunk} (hRt : ∀ r, KeyLookP w A t r → ARec.Rep w r (A r))
include hRt

theorem elemInsts_iff' (j : Instance) :
    j ∈ elemInsts (repOf A) t ↔ ForceOut w t (.val (.inst j)) := by
  cases t with
  | ready u =>
    rw [forceOut_ready_iff]
    cases u <;> simp [elemInsts]
  | pending e Ψ =>
    rw [forceOut_pending_iff]
    exact ((hRt _ (Or.inl (List.mem_singleton_self _))).insts j).symm

theorem elemViolation_iff' :
    elemViolation (repOf A) t = true ↔ ∃ o, ForceOut w t o ∧ o.NoValue := by
  cases t with
  | ready u =>
    simp only [elemViolation, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro o ho hn
    rw [forceOut_ready_iff] at ho
    exact hn u ho
  | pending e Ψ =>
    simp only [elemViolation, forceOut_pending_iff]
    exact rep_mayViolation (hRt _ (Or.inl (List.mem_singleton_self _)))

theorem elemTop_iff' : elemTop (repOf A) t = true ↔ ∃ r ∈ t.reads, MayBePresent w r := by
  cases t with
  | ready u => simp [elemTop, Thunk.reads]
  | pending e Ψ =>
    simp only [elemTop, Thunk.reads, List.mem_singleton, exists_eq_left]
    exact rep_isTop (hRt _ (Or.inl (List.mem_singleton_self _)))

/-- A complete choice looks up all its key places. -/
theorem keyLookP_all {j : Instance} (hj : ForceOut w t (.val (.inst j))) {ps : List Place}
    (hp : keyPlaces w.ctx.prog j = some ps) (hall : ∀ p ∈ ps, ∃ x, MayOut w p x) :
    ∀ p ∈ ps, ARec.Rep w p (A p) := by
  have hR' : ∀ p ∈ keysUpto (repOf A) ps, ARec.Rep w p (A p) :=
    fun p hq => hRt p (Or.inr ⟨j, ps, hj, hp, hq⟩)
  have hfull := keysUpto_full ((keysUpto_all hR').mpr hall)
  intro p hq
  exact hR' p (by rw [hfull]; exact hq)

theorem keyChoice_iff' {j : Instance} (hj : ForceOut w t (.val (.inst j))) (k : List ARep → Bool) :
    keyChoice w.ctx.prog (repOf A) j k = true ↔ ∃ ps, keyPlaces w.ctx.prog j = some ps ∧
      (∀ p ∈ ps, ∃ x, MayOut w p x) ∧ k (ps.map (repOf A)) = true := by
  unfold keyChoice
  split
  · next ps hk =>
    have hall := keysUpto_all (w := w) (B := A) (ps := ps)
      (fun p hq => hRt p (Or.inr ⟨j, ps, hj, hk, hq⟩))
    rw [Bool.and_eq_true, hall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ps, hk, h1, h2⟩
    · rintro ⟨ps', hps', h1, h2⟩
      rw [hk] at hps'
      cases hps'
      exact ⟨h1, h2⟩
  · next hk =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro ps hps
    rw [hk] at hps
    cases hps

end Elem

variable {A : Place → ARec} {ts : List Thunk}
  (hR : ∀ t ∈ ts, ∀ r, KeyLookP w A t r → ARec.Rep w r (A r))
include hR

/-- **`run.every`** over the places looked up. -/
theorem keysEvery_iff' : keysEvery w.ctx.prog (repOf A) ts = true ↔ ∀ t ∈ ts, KeyOK w t := by
  unfold keysEvery
  rw [List.all_eq_true]
  refine forall₂_congr fun t ht => ?_
  have hRt := hR t ht
  rw [Bool.or_eq_true, elemViolation_iff' hRt, List.any_eq_true]
  unfold KeyOK
  apply or_congr_right
  constructor
  · rintro ⟨j, hj, hc⟩
    have hf := (elemInsts_iff' hRt j).mp hj
    obtain ⟨ps, hp, hall, -⟩ := (keyChoice_iff' hRt hf _).mp hc
    exact ⟨j, ps, hf, hp, hall⟩
  · rintro ⟨j, ps, hf, hp, hall⟩
    exact ⟨j, (elemInsts_iff' hRt j).mpr hf, (keyChoice_iff' hRt hf _).mpr ⟨ps, hp, hall, rfl⟩⟩

/-- **`run.any_top`** over the places looked up. -/
theorem keysAnyTop_iff' : keysAnyTop w.ctx.prog (repOf A) ts = true ↔
    ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ MayBePresent w r := by
  unfold keysAnyTop
  rw [List.any_eq_true]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hRt := hR t ht
  rw [Bool.or_eq_true, elemTop_iff' hRt, List.any_eq_true]
  constructor
  · rintro (⟨r, hr, hm⟩ | ⟨j, hj, hc⟩)
    · exact ⟨r, Or.inl hr, hm⟩
    · have hf := (elemInsts_iff' hRt j).mp hj
      obtain ⟨ps, hp, hall, hk⟩ := (keyChoice_iff' hRt hf _).mp hc
      obtain ⟨p, hp', hm⟩ := (any_isTop (keyLookP_all hRt hf hp hall)).mp hk
      exact ⟨p, Or.inr ⟨j, ps, hf, hp, hall, hp'⟩, hm⟩
  · rintro ⟨r, hr | ⟨j, ps, hf, hp, hall, hr⟩, hm⟩
    · exact Or.inl ⟨r, hr, hm⟩
    · refine Or.inr ⟨j, (elemInsts_iff' hRt j).mpr hf,
        (keyChoice_iff' hRt hf _).mpr ⟨ps, hp, hall, ?_⟩⟩
      exact (any_isTop (keyLookP_all hRt hf hp hall)).mpr ⟨r, hr, hm⟩

/-- **`run.any_violation`** over the places looked up. -/
theorem keysAnyViolation_iff' : keysAnyViolation w.ctx.prog (repOf A) ts = true ↔
    ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ ∃ y, MayOut w r y ∧ y.NoValue := by
  unfold keysAnyViolation
  rw [List.any_eq_true]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hRt := hR t ht
  rw [Bool.or_eq_true, elemViolation_iff' hRt, forceOut_noValue_iff, List.any_eq_true]
  constructor
  · rintro (⟨r, hr, hm⟩ | ⟨j, hj, hc⟩)
    · exact ⟨r, Or.inl hr, hm⟩
    · have hf := (elemInsts_iff' hRt j).mp hj
      obtain ⟨ps, hp, hall, hk⟩ := (keyChoice_iff' hRt hf _).mp hc
      obtain ⟨p, hp', hm⟩ := (any_mayViolation (keyLookP_all hRt hf hp hall)).mp hk
      exact ⟨p, Or.inr ⟨j, ps, hf, hp, hall, hp'⟩, hm⟩
  · rintro ⟨r, hr | ⟨j, ps, hf, hp, hall, hr⟩, hm⟩
    · exact Or.inl ⟨r, hr, hm⟩
    · refine Or.inr ⟨j, (elemInsts_iff' hRt j).mpr hf,
        (keyChoice_iff' hRt hf _).mpr ⟨ps, hp, hall, ?_⟩⟩
      exact (any_mayViolation (keyLookP_all hRt hf hp hall)).mpr ⟨r, hr, hm⟩

/-- **A row by the sets** over the places looked up. -/
theorem keyRow_rep' (htop : keysAnyTop w.ctx.prog (repOf A) ts = false) {t : Thunk} (ht : t ∈ ts)
    (r : Instance × List Value) :
    KeyRow w t r ↔ r.1 ∈ elemInsts (repOf A) t ∧ ∃ ps, keyPlaces w.ctx.prog r.1 = some ps ∧
      List.Forall₂ (fun p u => u ∈ (repOf A p).values) ps r.2 := by
  have hRt := hR t ht
  constructor
  · rintro ⟨hf, ps, hp, hF⟩
    have hall : ∀ q ∈ ps, ∃ x, MayOut w q x := fun q hq => by
      obtain ⟨u', hu'⟩ := f2_left hF q hq
      exact ⟨_, hu'⟩
    have hRall := keyLookP_all hRt hf hp hall
    refine ⟨(elemInsts_iff' hRt _).mpr hf, ps, hp, f2_imp_mem hF fun p hp' u hu => ?_⟩
    have hRp := hRall p hp'
    have hnt : (A p).rep.isTop = false := by
      cases hb : (A p).rep.isTop
      · rfl
      · have := (keysAnyTop_iff' hR).mpr
          ⟨t, ht, p, Or.inr ⟨_, ps, hf, hp, hall, hp'⟩, (rep_isTop hRp).mp hb⟩
        rw [htop] at this
        cases this
    exact (rep_values hRp hnt u).mpr hu
  · rintro ⟨hj, ps, hp, hF⟩
    have hf := (elemInsts_iff' hRt _).mp hj
    have hall : ∀ q ∈ ps, ∃ x, MayOut w q x := fun q hq => by
      obtain ⟨u', hu'⟩ := f2_left hF q hq
      have hq' := keysUpto_mem_of hF hq
      exact ⟨_, (rep_values (hRt q (Or.inr ⟨_, ps, hf, hp, hq'⟩)) (values_notTop hu') u').mp hu'⟩
    have hRall := keyLookP_all hRt hf hp hall
    refine ⟨hf, ps, hp, f2_imp_mem hF fun p hp' u hu => ?_⟩
    exact (rep_values (hRall p hp') (values_notTop hu) u).mp hu

omit hR in
/-- **`unique` and `index` by the sets** over the places the Rust looks up (`keys_rep` with
`KeyLookP` for `KeyLook`). -/
theorem keys_rep' {Φ : Frame} {x l : Expr} {b : Bool} {v : Value}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hR : ∀ t ∈ ts, ∀ r, KeyLookP w A t r → ARec.Rep w r (A r)) :
    ((∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔
      keysEvery w.ctx.prog (repOf A) ts = true) ∧
    ((∃ o, (∃ M rs, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent) ↔
      keysEvery w.ctx.prog (repOf A) ts = true ∧ keysAnyTop w.ctx.prog (repOf A) ts = true) ∧
    (keysAnyTop w.ctx.prog (repOf A) ts = false →
      ((∃ rk os, KeysW w ts rk os ∧ ∃ y ∈ os, y.NoValue) ↔
        keysEvery w.ctx.prog (repOf A) ts = true ∧
          keysAnyViolation w.ctx.prog (repOf A) ts = true) ∧
      ∀ o, (∃ rows, List.Forall₂ (KeyRow w) ts rows ∧ keyedOut w.ctx Φ b (FKeyed.flat rows) = some o) ↔
        ∃ rows, List.Forall₂ (fun t (r : Instance × List Value) =>
            r.1 ∈ elemInsts (repOf A) t ∧ ∃ ps, keyPlaces w.ctx.prog r.1 = some ps ∧
              List.Forall₂ (fun p u => u ∈ (repOf A p).values) ps r.2) ts rows ∧
          keyedOut w.ctx Φ b (FKeyed.flat rows) = some o) := by
  refine ⟨?_, ?_, fun htop => ⟨?_, fun o => ?_⟩⟩
  · rw [keysEvery_iff' hR, ← keysW_exists]
    constructor
    · rintro ⟨M, rs, o, hA, hV⟩
      obtain ⟨rk, os, hK, -⟩ := keys_inv hx hpin hv hA hV
      exact ⟨rk, os, hK⟩
    · rintro ⟨rk, os, hK⟩
      obtain ⟨o, ho⟩ := keysW_strict_some (Φ := Φ) (b := b) hK
      obtain ⟨M, hA, hV⟩ := keys_run hx hpin hv hK ho
      exact ⟨M, _, o, hA, hV⟩
  · rw [keys_present hx hpin hv, keysEvery_iff' hR, keysAnyTop_iff' hR]
  · rw [keysW_noValue_iff Outcome.NoValue (fun y hy => hy), keysEvery_iff' hR,
      keysAnyViolation_iff' hR]
  · constructor
    · rintro ⟨rows, hrows, ho⟩
      exact ⟨rows, f2_imp_mem hrows fun t ht r h => (keyRow_rep' hR htop ht r).mp h, ho⟩
    · rintro ⟨rows, hrows, ho⟩
      exact ⟨rows, f2_imp_mem hrows fun t ht r h => (keyRow_rep' hR htop ht r).mpr h, ho⟩

omit hR in
/-- **No run** when an element may not be keyed (`run.every` false after a prefix): no exact
record needed. -/
theorem keyed_list_none' {Φ : Frame} {x l : Expr} {b : Bool} {v : Value}
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    {t : Thunk} (ht : t ∈ ts) (hk : ¬ KeyOK w t) :
    (∀ o, ¬ StepOut w ⟨Φ, x⟩ o) ∧ ∀ ρ, ¬ ∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  have hno : ∀ M rs o, ¬ (AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) := by
    rintro M rs o ⟨hA, hV⟩
    obtain ⟨rk, os, hK, -⟩ := keys_inv hxb hpin hv hA hV
    exact hk ((keysW_exists ts).mp ⟨rk, os, hK⟩ t ht)
  exact ⟨fun o ⟨M, rs, hA, hV⟩ => hno M rs o ⟨hA, hV⟩,
    fun ρ ⟨M, rs, o, hA, hV, _⟩ => hno M rs o ⟨hA, hV⟩⟩

section List

variable {b : Bool} {v : Value} {Φ : Frame} {x l : Expr}
  (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
  (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
include hxb hpin hv

/-- **The reads** over the places looked up. -/
theorem keyed_list_reads' (ρ : Place) :
    (∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      keysEvery w.ctx.prog (repOf A) ts = true ∧ (ρ = ⟨Φ, l⟩ ∨ ∃ t ∈ ts, KeyReadAt w t ρ) := by
  rw [keys_reads hxb hpin hv ρ, keysEvery_iff' hR]

/-- **A `present` source** over the places looked up. -/
theorem keyed_list_present' :
    (∃ o, StepOut w ⟨Φ, x⟩ o ∧ o.HasPresent) ↔
      keysEvery w.ctx.prog (repOf A) ts = true ∧ keysAnyTop w.ctx.prog (repOf A) ts = true := by
  have h := (keys_rep' hxb hpin hv hR).2.1
  constructor
  · rintro ⟨o, ⟨M, rs, hA, hV⟩, hp⟩
    exact h.mp ⟨o, ⟨M, rs, hA, hV⟩, hp⟩
  · intro h'
    obtain ⟨o, ⟨M, rs, hA, hV⟩, hp⟩ := h.mpr h'
    exact ⟨o, ⟨M, rs, hA, hV⟩, hp⟩

/-- **The outcomes** over the places looked up. -/
theorem keyed_list_rows' (hT : keysAnyTop w.ctx.prog (repOf A) ts = false) (o : Outcome) :
    StepOut w ⟨Φ, x⟩ o ↔
      (keysAnyViolation w.ctx.prog (repOf A) ts = true ∧ StepOut w ⟨Φ, x⟩ o ∧ o.NoValue) ∨
        KOut w.ctx Φ b (repOf A) ts o := by
  obtain ⟨-, -, h3⟩ := keys_rep' hxb hpin hv hR
  obtain ⟨hviol, hrows⟩ := h3 hT
  have hout := keys_outcomes hxb hpin hv o
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨rk, os, hK, ho⟩ := hout.mp ⟨M, rs, hA, hV⟩
    rcases AbsStep.strict_split ho with ⟨vs, rfl, hf⟩ | ⟨hn, ⟨y, hy, hyn⟩, -⟩
    · obtain ⟨rows, hr, rfl⟩ := keysW_vals hK vs rfl
      exact Or.inr ((hrows o).mp ⟨rows, hr, hf⟩)
    · exact Or.inl ⟨(hviol.mp ⟨rk, os, hK, y, hy, hyn⟩).2, ⟨M, rs, hA, hV⟩, hn⟩
  · rintro (⟨-, h, -⟩ | h)
    · exact h
    · obtain ⟨rows, hr, hf⟩ := (hrows o).mpr h
      obtain ⟨rk, hK⟩ := keysW_of_rows hr
      obtain ⟨M, rs, hA, hV⟩ := hout.mpr ⟨rk, _, hK, by rw [(strictLike_strict [] _).vals]; exact hf⟩
      exact ⟨M, rs, hA, hV⟩

/-- **The final violation** over the places looked up. -/
theorem keyed_final_exact' (hE : keysEvery w.ctx.prog (repOf A) ts = true)
    (hT : keysAnyTop w.ctx.prog (repOf A) ts = false)
    (hV : keysAnyViolation w.ctx.prog (repOf A) ts = true) :
    Exact (Clo (fun o => StepOut w ⟨Φ, x⟩ o ∧ o.NoValue)) (.plain true AParts.empty) := by
  obtain ⟨-, -, h3⟩ := keys_rep' hxb hpin hv hR
  have hnp : ∀ o, StepOut w ⟨Φ, x⟩ o → ¬ o.HasPresent := fun o ho hp => by
    have := ((keyed_list_present' hR hxb hpin hv).mp ⟨o, ho, hp⟩).2
    rw [hT] at this
    cases this
  have hnv : ∀ v, ¬ (StepOut w ⟨Φ, x⟩ (.val v) ∧ (Outcome.val v).NoValue) := fun v h => h.2 v rfl
  refine mkPlain ?_ (fun v _ => hnv v) ⟨fun _ => rfl, fun _ => ?_⟩ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, -, hr⟩)
    · exact hnp o ho.1 hp
    · rcases hr with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩
      · exact hnv u h₁
      · exact hnv u h₂
  · obtain ⟨rk, os, hK, y, hy, hyn⟩ := ((h3 hT).1).mpr ⟨hE, hV⟩
    have hall : ¬ os.all Outcome.IsVal = true := by
      intro hall
      have := List.all_eq_true.mp hall y hy
      cases y with
      | val u => exact hyn u rfl
      | violation => simp [Outcome.IsVal] at this
    obtain ⟨o, ho, hn, -⟩ := strict_noVal (f := keyedOut w.ctx Φ b) hall
    obtain ⟨M, rs, hA, hV'⟩ := (keys_outcomes hxb hpin hv o).mpr ⟨rk, os, hK, ho⟩
    exact ⟨o, ⟨⟨M, rs, hA, hV'⟩, hn⟩, hn⟩
  · intro u _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv u
  · intro u hu
    simp [AParts.empty] at hu
  · intro j
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv _
  · intro u _ _ _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv u
  · intro u hu
    simp [AParts.empty] at hu

end List

end Lemma.Link.QueryLists
