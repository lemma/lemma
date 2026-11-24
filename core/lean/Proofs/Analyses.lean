import Proofs.Keys

/-! The combinators of analyses (`core/src/evaluation/analyses.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer Specification

theorem slice_clone {T : Type} {c : T → Result T} (h : ∀ x, c x = ok x) (s : Slice T) :
    Slice.clone c s = ok s := by
  have := Slice.clone_spec (clone := c) (s := s) (fun x _ => h x)
  cases hr : Slice.clone c s <;> simp_all

theorem vec_clone {T : Type} {c : core.clone.Clone T} (h : ∀ x, c.clone x = ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone c v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rw [slice_clone h]
  simp

theorem keys_clone (v : alloc.vec.Vec Place) :
    alloc.vec.CloneVec.clone Place.Insts.CoreCloneClone v = ok v := vec_clone key_clone v

theorem reason_clone (r : Reason) : Reason.Insts.CoreCloneClone.clone r = ok r := by
  cases r <;> simp [Reason.Insts.CoreCloneClone.clone, keys_clone,
    Message.Insts.CoreCloneClone.clone, Place.Insts.CoreCloneClone.clone, lift]

@[step]
theorem keys_clone_spec (v : alloc.vec.Vec Place) :
    alloc.vec.CloneVec.clone Place.Insts.CoreCloneClone v ⦃ r => r = v ⦄ := by simp [keys_clone]

theorem natural_clone_eq (n : math.naturals.Natural) : math.naturals.Natural.Insts.CoreCloneClone.clone n = ok n := by
  simp [math.naturals.Natural.Insts.CoreCloneClone.clone, vec_clone, core.clone.impls.CloneU32.clone]

theorem rational_clone_eq (r : math.rationals.Rational) :
    math.rationals.Rational.Insts.CoreCloneClone.clone r = ok r := by
  simp [math.rationals.Rational.Insts.CoreCloneClone.clone, natural_clone_eq, lift]

theorem measure_clone (m : Measure) : Measure.Insts.CoreCloneClone.clone m = ok m := by
  simp [Measure.Insts.CoreCloneClone.clone, rational_clone_eq]

theorem text_clone (t : alloc.vec.Vec U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 t = ok t := vec_clone (fun _ => rfl) t

theorem end_clone (e : End) : End.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> simp [End.Insts.CoreCloneClone.clone, rational_clone_eq, measure_clone,
    math.calendar.Date.Insts.CoreCloneClone.clone, math.calendar.Time.Insts.CoreCloneClone.clone]

theorem range_clone (x : evaluation.values.Range) : evaluation.values.Range.Insts.CoreCloneClone.clone x = ok x := by
  simp [evaluation.values.Range.Insts.CoreCloneClone.clone, end_clone]

theorem key_item_clone (x : KeyItem) : KeyItem.Insts.CoreCloneClone.clone x = ok x := by
  cases x <;> simp [KeyItem.Insts.CoreCloneClone.clone, lift, text_clone, end_clone, range_clone]

theorem key_entry_clone (x : KeyEntry) : KeyEntry.Insts.CoreCloneClone.clone x = ok x := by
  simp [KeyEntry.Insts.CoreCloneClone.clone, lift, vec_clone (c := KeyItem.Insts.CoreCloneClone) key_item_clone]

theorem index_clone (x : evaluation.values.Index) : evaluation.values.Index.Insts.CoreCloneClone.clone x = ok x := by
  simp [evaluation.values.Index.Insts.CoreCloneClone.clone, vec_clone (c := KeyEntry.Insts.CoreCloneClone) key_entry_clone, vec_clone]

theorem item_clone (v : Item) : Item.Insts.CoreCloneClone.clone v = ok v := by
  cases v <;> simp [Item.Insts.CoreCloneClone.clone, rational_clone_eq, measure_clone, lift,
    text_clone, range_clone, index_clone, math.calendar.Date.Insts.CoreCloneClone.clone,
    math.calendar.Time.Insts.CoreCloneClone.clone]

theorem element_clone (v : Element) : Element.Insts.CoreCloneClone.clone v = ok v := by
  cases v <;> simp [Element.Insts.CoreCloneClone.clone, item_clone,
    Place.Insts.CoreCloneClone.clone]

theorem elements_clone (v : alloc.vec.Vec Element) :
    alloc.vec.CloneVec.clone Element.Insts.CoreCloneClone v = ok v := vec_clone element_clone v

theorem value_clone (v : Value) : Value.Insts.CoreCloneClone.clone v = ok v := by
  cases v <;> simp [Value.Insts.CoreCloneClone.clone, item_clone, elements_clone]

@[step]
theorem item_clone_spec (v : Item) :
    Item.Insts.CoreCloneClone.clone v ⦃ v' => v' = v ⦄ := by simp [item_clone]

@[step]
theorem element_clone_spec (v : Element) :
    Element.Insts.CoreCloneClone.clone v ⦃ v' => v' = v ⦄ := by simp [element_clone]

@[step]
theorem value_clone_spec (v : Value) :
    Value.Insts.CoreCloneClone.clone v ⦃ v' => v' = v ⦄ := by simp [value_clone]

@[step]
theorem rational_clone_spec (r : math.rationals.Rational) :
    math.rationals.Rational.Insts.CoreCloneClone.clone r ⦃ r' => r' = r ⦄ := by simp [rational_clone_eq]

theorem outcome_clone (o : Outcome) : Outcome.Insts.CoreCloneClone.clone o = ok o := by
  cases o <;> simp [Outcome.Insts.CoreCloneClone.clone, reason_clone, value_clone]

theorem analysis_clone (a : Analysis) : Analysis.Insts.CoreCloneClone.clone a = ok a := by
  simp [Analysis.Insts.CoreCloneClone.clone, outcome_clone, keys_clone]

@[step]
theorem reason_clone_spec (r : Reason) :
    Reason.Insts.CoreCloneClone.clone r ⦃ r' => r' = r ⦄ := by simp [reason_clone]

@[step]
theorem outcome_clone_spec (o : Outcome) :
    Outcome.Insts.CoreCloneClone.clone o ⦃ o' => o' = o ⦄ := by simp [outcome_clone]

@[step]
theorem analysis_clone_spec (a : Analysis) :
    Analysis.Insts.CoreCloneClone.clone a ⦃ a' => a' = a ⦄ := by simp [analysis_clone]

/-- The keys of an outcome are from a set, and a veto for missing data has some. -/
def WfOutcome (U : Universe) (o : Outcome) : Prop :=
  ∀ ks, o = .Veto (.Missing ks) → Bounded U ks.val ∧ ks.val ≠ []

/-- The keys of an analysis are from a set. -/
structure Wf (U : Universe) (a : Analysis) : Prop where
  openKeys : Bounded U a.«open».val
  asked : Bounded U a.asked.val
  outcome : WfOutcome U a.outcome

theorem Bounded.nil (U : Universe) : Bounded U [] := ⟨by simp [Ascending], by simp⟩

theorem Bounded.one {U : Universe} {k : Place} (h : k ∈ U) : Bounded U [k] :=
  ⟨by simp [Ascending], by simpa using h⟩

theorem keys_nil : keys (alloc.vec.Vec.new Place) = ∅ := by
  ext k; simp [keys]

theorem keys_eq_empty (v : alloc.vec.Vec Place) : keys v = ∅ ↔ v.length = 0 := by
  simp only [keys, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  rw [← List.eq_nil_iff_forall_not_mem]
  simp

@[step]
theorem settled_spec (U : Universe) (v : Value) :
    evaluation.analyses.settled v ⦃ a => reading a = settledValue (val v) ∧ Wf U a ∧ a.outcome = .Value v ⦄ := by
  unfold evaluation.analyses.settled
  simp only [spec_ok]
  refine ⟨by simp [reading, settledValue, out, keys_nil], ⟨?_, ?_, ?_⟩, trivial⟩
  · simpa using Bounded.nil U
  · simpa using Bounded.nil U
  · intro ks h; simp at h

@[step]
theorem fixed_spec (U : Universe) (r : Reason) (h : WfOutcome U (.Veto r)) :
    evaluation.analyses.fixed r ⦃ a => reading a = fixed (why r) ∧ Wf U a ∧ a.outcome = .Veto r ⦄ := by
  unfold evaluation.analyses.fixed
  simp only [spec_ok]
  refine ⟨by simp [reading, fixed, out, keys_nil], ⟨?_, ?_, h⟩, trivial⟩
  · simpa using Bounded.nil U
  · simpa using Bounded.nil U

@[step]
theorem unprovided_spec (U : Universe) (k : Place) (h : k ∈ U) :
    evaluation.analyses.unprovided k ⦃ a => reading a = ⟨.veto (.missing {k}), {k}, {k}⟩ ∧ Wf U a ∧
      ∃ w, a.outcome = .Veto w ⦄ := by
  unfold evaluation.analyses.unprovided
  step as ⟨v, hv⟩
  have hk : keys v = {k} := by ext x; simp [keys, hv]
  have hb : Bounded U v.val := hv ▸ Bounded.one h
  refine ⟨by simp [reading, out, why, hk], ⟨hb, hb, ?_⟩, _, rfl⟩
  intro ks he
  simp only [Outcome.Veto.injEq, Reason.Missing.injEq] at he
  subst he
  exact ⟨hb, by simp [hv]⟩

@[step]
theorem analysis_spec (U : Universe) (o : Outcome) (K A : alloc.vec.Vec Place)
    (ho : WfOutcome U o) (hK : Bounded U K.val) (hA : Bounded U A.val) :
    evaluation.analyses.analysis o K A ⦃ a => reading a = Specification.analysis (out o) (keys K) (keys A) ∧
      Wf U a ∧ a.outcome = o ⦄ := by
  unfold evaluation.analyses.analysis
  split <;> simp only [spec_ok]
  · refine ⟨by simp [reading, Specification.analysis, out, keys_nil], ⟨hK, ?_, ho⟩, trivial⟩
    simpa using Bounded.nil U
  · exact ⟨by simp [reading, Specification.analysis, out], ⟨hK, hA, ho⟩, trivial⟩

@[step]
theorem is_settled_spec (a : Analysis) :
    evaluation.analyses.is_settled a ⦃ b => b = true ↔ (reading a).Settled ⦄ := by
  unfold evaluation.analyses.is_settled
  step*
  simp_all [Reading.Settled, reading, keys_eq_empty]

@[step]
theorem is_hard_spec (a : Analysis) :
    evaluation.analyses.is_hard a ⦃ b => b = true ↔ (reading a).hard ≠ none ⦄ := by
  unfold evaluation.analyses.is_hard
  obtain ⟨o, K, A⟩ := a
  cases o with
  | Value v => simp [reading, out, Reading.hard]
  | Veto r => cases r <;> simp [reading, out, why, Reading.hard]

@[step]
theorem is_definitive_spec (a : Analysis) :
    evaluation.analyses.is_definitive a ⦃ b => b = true ↔ (reading a).Definitive ⦄ := by
  unfold evaluation.analyses.is_definitive
  step*
  all_goals simp_all [Reading.Definitive]

@[step]
theorem can_yield_spec (a : Analysis) :
    evaluation.analyses.can_yield a ⦃ b => b = true ↔ (reading a).CanYield ⦄ := by
  unfold evaluation.analyses.can_yield
  obtain ⟨o, K, A⟩ := a
  cases o with
  | Value v => simp [reading, out, Reading.CanYield, Reading.isValue]
  | Veto r =>
    step*
    simp_all [reading, out, Reading.CanYield, Reading.isValue, keys_eq_empty]

/-- An outcome that is a boolean or a veto. -/
def IsBoolean (o : Outcome) : Prop := ∀ v, o = .Value v → ∃ b, v = .Item (.Boolean b)

/-- The state of a strict operator after its operands so far. -/
structure StrictState (U : Universe) (ops : List Reading) (s : evaluation.analyses.Strict) : Prop where
  hard : s.hard.map why = (ops.filterMap Reading.hard).head?
  soft : ∀ ks, s.hard ≠ some (.Missing ks)
  missing : s.missing = true ↔ ∃ a ∈ ops, a.isMissing
  keys : Specification.keys s.keys = union (ops.map Reading.missing)
  values : s.values.val.map val = ops.filterMap Reading.value?
  openKeys : Specification.keys s.«open» = union (ops.map Reading.openKeys)
  asked : Specification.keys s.asked = union (ops.map Reading.askOrOpen)
  definitive : s.definitive = true ↔ ∃ a ∈ ops, a.Definitive
  keysB : Bounded U s.keys.val
  openB : Bounded U s.«open».val
  askedB : Bounded U s.asked.val
  named : s.missing = true → s.keys.val ≠ []

/-- The value of an analysis. -/
def raw (a : Analysis) : Option Value :=
  match a.outcome with
  | .Value v => some v
  | .Veto _ => none

/-- The state of a strict operator after its operands so far: what it is for the readings of the
operands, and their values. -/
structure Stricts (U : Universe) (xs : List Analysis) (s : evaluation.analyses.Strict) : Prop where
  raws : s.values.val = xs.filterMap raw
  state : StrictState U (xs.map reading) s

theorem union_append (l : List (Set Place)) (s : Set Place) :
    union (l ++ [s]) = union l ∪ s := by
  ext k; simp [union, or_and_right, exists_or]

theorem keys_union {a b r : alloc.vec.Vec Place}
    (h : ∀ k, k ∈ r.val ↔ k ∈ a.val ∨ k ∈ b.val) : keys r = keys a ∪ keys b := by
  ext k; simp [keys, h]

@[step]
theorem strict_spec (U : Universe) : evaluation.analyses.strict ⦃ s => Stricts U [] s ⦄ := by
  unfold evaluation.analyses.strict
  simp only [spec_ok]
  refine ⟨by simp, ?_⟩
  constructor <;> simp [keys_nil, union, Bounded.nil]

@[step]
theorem keep_first_spec (first : Option Reason) (r : Reason) :
    evaluation.analyses.keep_first first r ⦃ o => o = some (first.getD r) ⦄ := by
  unfold evaluation.analyses.keep_first
  cases first <;> simp

theorem head_append {α : Type} (l : List α) (a : α) :
    (l ++ [a]).head? = some (l.head?.getD a) := by cases l <;> simp

@[step]
theorem strict_add_spec (U : Universe) (hU : U.card ≤ Usize.max) (xs : List Analysis)
    (s : evaluation.analyses.Strict) (a : Analysis) (hxs : Stricts U xs s) (ha : Wf U a)
    (hl : xs.length < Usize.max) :
    evaluation.analyses.strict_add s a ⦃ r => Stricts U (xs ++ [a]) r ⦄ := by
  unfold evaluation.analyses.strict_add
  obtain ⟨hraws, h⟩ := hxs
  have finish : ∀ r, r.values.val = (xs ++ [a]).filterMap raw →
      StrictState U (xs.map reading ++ [reading a]) r → Stricts U (xs ++ [a]) r :=
    fun r h1 h2 => ⟨h1, by simpa using h2⟩
  have hl' : (xs.map reading).length < Usize.max := by simpa using hl
  generalize hops : xs.map reading = ops at h finish hl'
  have hlen : s.values.length ≤ ops.length := by
    have := congrArg List.length h.values
    rw [List.length_map] at this
    have h2 := List.length_filterMap_le Reading.value? ops
    simp at this ⊢
    omega
  have hB1 : Bounded U (alloc.vec.Vec.deref s.«open»).val := by simpa using h.openB
  have hB2 : Bounded U (alloc.vec.Vec.deref a.«open»).val := by simpa using ha.openKeys
  have hB3 : Bounded U (alloc.vec.Vec.deref s.asked).val := by simpa using h.askedB
  have hB4 : Bounded U (alloc.vec.Vec.deref a.asked).val := by simpa using ha.asked
  have hB5 : Bounded U (alloc.vec.Vec.deref s.keys).val := by simpa using h.keysB
  step as ⟨v, hv, hvm⟩
  step as ⟨b, hb⟩
  have hd : (if s.definitive = true then ok true else ok b) ⦃ b1 =>
      b1 = true ↔ ∃ x ∈ ops ++ [reading a], x.Definitive ⦄ := by
    have hsd := h.definitive
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      ← hsd, ← hb]
    split_ifs with hs <;> simp [hs]
  step with hd as ⟨b1, hb1⟩
  have hopen : keys v = union ((ops ++ [reading a]).map Reading.openKeys) := by
    rw [List.map_append, List.map_singleton, union_append, ← h.openKeys,
      keys_union (a := s.«open») (b := a.«open») (by simpa using hvm)]
    rfl
  obtain ⟨o, K, A⟩ := a
  cases o with
  | Value value =>
    step as ⟨v1, hv1, hv1m⟩
    step as ⟨value', hvalue'⟩
    step as ⟨v2, hv2⟩
    refine finish _ (by simp [hv2, hraws, raw, hvalue']) ⟨?_, h.soft, ?_, ?_, ?_, hopen, ?_, hb1, h.keysB, hv, hv1,
      h.named⟩
    · simpa [reading, out, Reading.hard] using h.hard
    · simpa [reading, out, Reading.isMissing] using h.missing
    · simpa [reading, out, Reading.missing, union] using h.keys
    · simp [reading, out, Reading.value?, hv2, h.values, hvalue']
    · rw [List.map_append, List.map_singleton, union_append, ← h.asked,
        keys_union (a := s.asked) (b := K) (by simpa using hv1m)]
      rfl
  | Veto r =>
    simp only
    unfold evaluation.analyses.strict_veto
    step as ⟨v1, hv1, hv1m⟩
    have hasked : keys v1 = union ((ops ++ [reading ⟨.Veto r, K, A⟩]).map
        Reading.askOrOpen) := by
      rw [List.map_append, List.map_singleton, union_append, ← h.asked,
        keys_union (a := s.asked) (b := A) (by simpa using hv1m)]
      rfl
    cases r with
    | Missing ks =>
      have hB6 : Bounded U (alloc.vec.Vec.deref ks).val := by
        simpa using (ha.outcome ks rfl).1
      step as ⟨v2, hv2, hv2m⟩
      refine finish _ (by simp [hraws, raw, List.filterMap_cons])
        ⟨?_, h.soft, ?_, ?_, ?_, hopen, hasked, hb1, hv2, hv, hv1, fun _ => ?_⟩
      · simpa [reading, out, why, Reading.hard] using h.hard
      · simp [reading, out, why, Reading.isMissing]
      · rw [List.map_append, List.map_singleton, union_append, ← h.keys,
          keys_union (a := s.keys) (b := ks) (by simpa using hv2m)]
        rfl
      · simpa [reading, out, Reading.value?, List.filterMap_cons] using h.values
      · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (ha.outcome ks rfl).2
        have : k ∈ v2.val := (hv2m k).mpr (.inr (by simpa using hk))
        exact List.ne_nil_of_mem this
    | Computation m =>
      step as ⟨r, hr⟩
      step as ⟨f, hf⟩
      refine finish _ (by simp [hraws, raw, List.filterMap_cons])
        ⟨?_, ?_, ?_, ?_, ?_, hopen, hasked, hb1, h.keysB, hv, hv1, h.named⟩
      · have := h.hard
        rw [List.filterMap_append, show [reading _].filterMap Reading.hard = [why r] by
          simp [reading, out, why, Reading.hard, hr], head_append, ← h.hard, hf]
        cases s.hard <;> rfl
      · rw [hf, hr]
        have := h.soft
        cases hs : s.hard <;> simp_all
      · simpa [reading, out, why, Reading.isMissing] using h.missing
      · simpa [reading, out, why, Reading.missing, union] using h.keys
      · simpa [reading, out, Reading.value?, List.filterMap_cons] using h.values
    | InvalidData k m =>
      step as ⟨r, hr⟩
      step as ⟨f, hf⟩
      refine finish _ (by simp [hraws, raw, List.filterMap_cons])
        ⟨?_, ?_, ?_, ?_, ?_, hopen, hasked, hb1, h.keysB, hv, hv1, h.named⟩
      · have := h.hard
        rw [List.filterMap_append, show [reading _].filterMap Reading.hard = [why r] by
          simp [reading, out, why, Reading.hard, hr], head_append, ← h.hard, hf]
        cases s.hard <;> rfl
      · rw [hf, hr]
        have := h.soft
        cases hs : s.hard <;> simp_all
      · simpa [reading, out, why, Reading.isMissing] using h.missing
      · simpa [reading, out, why, Reading.missing, union] using h.keys
      · simpa [reading, out, Reading.value?, List.filterMap_cons] using h.values
    | User m =>
      step as ⟨r, hr⟩
      step as ⟨f, hf⟩
      refine finish _ (by simp [hraws, raw, List.filterMap_cons])
        ⟨?_, ?_, ?_, ?_, ?_, hopen, hasked, hb1, h.keysB, hv, hv1, h.named⟩
      · have := h.hard
        rw [List.filterMap_append, show [reading _].filterMap Reading.hard = [why r] by
          simp [reading, out, why, Reading.hard, hr], head_append, ← h.hard, hf]
        cases s.hard <;> rfl
      · rw [hf, hr]
        have := h.soft
        cases hs : s.hard <;> simp_all
      · simpa [reading, out, why, Reading.isMissing] using h.missing
      · simpa [reading, out, why, Reading.missing, union] using h.keys
      · simpa [reading, out, Reading.value?, List.filterMap_cons] using h.values

theorem cannotYield_asked (a : Analysis) (h : ¬ (reading a).CanYield) :
    (reading a).askedKeys = ∅ := by
  simp only [Reading.CanYield, not_or, ne_eq, not_not] at h
  exact h.2

@[step]
theorem branch_outcome_spec (U : Universe) (c b d : Analysis) (hc : Wf U c) (hb : Wf U b)
    (hd : Wf U d) :
    evaluation.analyses.branch_outcome c b d ⦃ o => WfOutcome U o ∧
      ((∃ r, o = .Veto r) ∨ o = b.outcome ∨ o = d.outcome) ∧
      out o = (match (reading c).outcome with
        | .value (.boolean true) => (reading b).outcome
        | .value _ => (reading d).outcome
        | .veto r => .veto r) ⦄ := by
  unfold evaluation.analyses.branch_outcome
  obtain ⟨o, K, A⟩ := c
  cases o with
  | Value v =>
    cases v with
    | Item v =>
      cases v with
      | Boolean v =>
        cases v
        · simpa [outcome_clone, reading, out, val, item] using hd.outcome
        · simpa [outcome_clone, reading, out, val, item] using hb.outcome
      | Number r => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Instance i => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Ratio r => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Measure m => simpa [outcome_clone, reading, out, val, item, measureVal] using hd.outcome
      | Text t => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Date d => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Time t => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Range x => simpa [outcome_clone, reading, out, val, item] using hd.outcome
      | Index x => simpa [outcome_clone, reading, out, val, item] using hd.outcome
    | List es => simpa [outcome_clone, reading, out, val] using hd.outcome
  | Veto r => simpa [reason_clone, reading, out] using hc.outcome

open Classical in
@[step]
theorem branch_asked_spec (U : Universe) (hU : U.card ≤ Usize.max) (c b d : Analysis)
    (hc : Wf U c) (hb : Wf U b) (hd : Wf U d) :
    evaluation.analyses.branch_asked c b d ⦃ A => Bounded U A.val ∧ keys A =
      if (reading b).CanYield ∨ (reading d).CanYield then
        (reading c).openKeys ∪ (if (reading b).CanYield then (reading b).askedKeys else ∅)
          ∪ (if (reading d).CanYield then (reading d).askedKeys else ∅)
      else ∅ ⦄ := by
  have hB : ∀ a, (if (reading a).CanYield then (reading a).askedKeys else ∅)
      = keys a.asked := by
    intro a
    split_ifs with h
    · rfl
    · exact (cannotYield_asked a h).symm
  have hB1 : Bounded U (alloc.vec.Vec.deref c.«open»).val := by simpa using hc.openKeys
  have hB2 : Bounded U (alloc.vec.Vec.deref b.asked).val := by simpa using hb.asked
  have hB3 : Bounded U (alloc.vec.Vec.deref d.asked).val := by simpa using hd.asked
  unfold evaluation.analyses.branch_asked
  rw [hB, hB]
  step as ⟨b1, hb1⟩
  have go : (do
      let v ← evaluation.key_sets.union (alloc.vec.Vec.deref c.«open») (alloc.vec.Vec.deref b.asked)
      evaluation.key_sets.union (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref d.asked)) ⦃ A =>
        Bounded U A.val ∧ keys A = (reading c).openKeys ∪ keys b.asked ∪ keys d.asked ⦄ := by
    step as ⟨v, hv, hvm⟩
    have hB4 : Bounded U (alloc.vec.Vec.deref v).val := by simpa using hv
    step as ⟨v1, hv1, hv1m⟩
    refine ⟨hv1, ?_⟩
    rw [keys_union (a := v) (b := d.asked) (by simpa using hv1m),
      keys_union (a := c.«open») (b := b.asked) (by simpa using hvm)]
    rfl
  split_ifs with h1 h2 h2
  · exact go
  · exact absurd (Or.inl (hb1.mp h1)) h2
  · step as ⟨b2, hb2⟩
    split_ifs with h3
    · exact go
    · exfalso; simp_all
  · step as ⟨b2, hb2⟩
    split_ifs with h3
    · exfalso; simp_all
    · simp only [spec_ok]
      exact ⟨by simpa using Bounded.nil U, keys_nil⟩

/-- 10.2: a branch whose condition is not settled. -/
@[step]
theorem branch_spec (U : Universe) (hU : U.card ≤ Usize.max) (c b d : Analysis)
    (hc : Wf U c) (hb : Wf U b) (hd : Wf U d) (hs : ¬ (reading c).Settled) :
    evaluation.analyses.branch c b d ⦃ r => reading r = Specification.branch (reading c) (reading b) (reading d) ∧
      Wf U r ∧ ((∃ w, r.outcome = .Veto w) ∨ r.outcome = b.outcome ∨ r.outcome = d.outcome) ⦄ := by
  have hB1 : Bounded U (alloc.vec.Vec.deref c.«open»).val := by simpa using hc.openKeys
  have hB2 : Bounded U (alloc.vec.Vec.deref b.«open»).val := by simpa using hb.openKeys
  have hB3 : Bounded U (alloc.vec.Vec.deref d.«open»).val := by simpa using hd.openKeys
  unfold evaluation.analyses.branch
  step as ⟨o, ho, hos, hoe⟩
  step as ⟨v, hv, hvm⟩
  have hB4 : Bounded U (alloc.vec.Vec.deref v).val := by simpa using hv
  step as ⟨v1, hv1, hv1m⟩
  step as ⟨A, hA, hAe⟩
  step as ⟨r, hr, hrw, hro⟩
  refine ⟨?_, hrw, hro ▸ hos⟩
  rw [hr, Specification.branch, ite_eq_right hs, hoe, hAe,
    keys_union (a := v) (b := d.«open») (by simpa using hv1m),
    keys_union (a := c.«open») (b := b.«open») (by simpa using hvm)]
  rfl

@[step]
theorem is_boolean_spec (o : Outcome) (b : Bool) :
    evaluation.analyses.is_boolean o b ⦃ r => r = true ↔ out o = .value (.boolean b) ⦄ := by
  unfold evaluation.analyses.is_boolean
  cases o with
  | Value v =>
    cases v with
    | Item v => cases v <;> simp [out, val, item, measureVal]
    | List es => simp [out, val]
  | Veto r => simp [out]

/-- The analysis of the entry at an index. -/
def readingAt (entries : List Entry) (i : Nat) : Reading :=
  match entries[i]? with
  | some e => reading e.analysis
  | none => fixed (.missing ∅)

/-- The analyses of the entries that are read. -/
def readingsOf (entries : List Entry) (reads : List Read) : List Reading :=
  reads.map fun r => readingAt entries r.entry.val

theorem readingAt_eq {es : List Entry} {i : Nat} {e : Entry} (h : es[i]? = some e) :
    readingAt es i = reading e.analysis := by
  unfold readingAt; rw [h]

/-- Every read is of an entry. -/
def InRange (entries : List Entry) (reads : List Read) : Prop :=
  ∀ r ∈ reads, r.entry.val < entries.length

/-- The analysis of the entry at an index. -/
def analysisOf (entries : List Entry) (i : Nat) : Analysis :=
  match entries[i]? with
  | some e => e.analysis
  | none => ⟨.Veto (.Missing (alloc.vec.Vec.new Place)), alloc.vec.Vec.new Place,
      alloc.vec.Vec.new Place⟩

theorem analysisOf_eq {es : List Entry} {i : Nat} {e : Entry} (h : es[i]? = some e) :
    analysisOf es i = e.analysis := by
  unfold analysisOf; rw [h]

/-- The analyses of the entries that are read. -/
def analysesOf (entries : List Entry) (reads : List Read) : List Analysis :=
  reads.map fun r => analysisOf entries r.entry.val

theorem analysesOf_reading {es : List Entry} {rs : List Read} (h : InRange es rs) :
    (analysesOf es rs).map reading = readingsOf es rs := by
  simp only [analysesOf, readingsOf, List.map_map]
  apply List.map_congr_left
  intro r hr
  have := List.getElem?_eq_getElem (h r hr)
  simp only [Function.comp]
  rw [analysisOf_eq this, readingAt_eq this]

theorem strict_all_spec (U : Universe) (hU : U.card ≤ Usize.max) (es : Slice Entry)
    (rs : Slice Read) (hr : InRange es.val rs.val) (hw : ∀ e ∈ es.val, Wf U e.analysis) :
    evaluation.analyses.strict_all es rs ⦃ s => Stricts U (analysesOf es.val rs.val) s ⦄ := by
  unfold evaluation.analyses.strict_all
  have hs := strict_spec U
  step with hs as ⟨s0, hs0⟩
  unfold evaluation.analyses.strict_all_loop
  apply loop.spec_decr_nat
    (measure := fun (q : evaluation.analyses.Strict × Usize) => rs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rs.val.length ∧
      Stricts U (analysesOf es.val (rs.val.take q.2.val)) q.1)
  · rintro ⟨s, i⟩ ⟨hi, h⟩
    unfold evaluation.analyses.strict_all_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < rs.val.length := by scalar_tac
      step as ⟨r, hre⟩
      have hm : r ∈ rs.val := hre ▸ List.getElem_mem hi'
      have hl := hr r hm
      step as ⟨e, he⟩
      have hwe : Wf U e.analysis := he ▸ hw _ (List.getElem_mem hl)
      have hlen : (analysesOf es.val (rs.val.take i.val)).length < Usize.max := by
        simp only [analysesOf, List.length_map, List.length_take]
        scalar_tac
      have hadd := strict_add_spec U hU _ s e.analysis h hwe hlen
      step with hadd as ⟨s', hs'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.take_succ_eq_append_getElem hi']
      simp only [analysesOf, List.map_append, List.map_cons, List.map_nil]
      rw [← hre, analysisOf_eq (e := e) (by rw [List.getElem?_eq_getElem hl, he])]
      exact hs'
    · have : i.val = rs.val.length := by scalar_tac
      simpa [this] using h
  · exact ⟨by simp, by simpa [analysesOf] using hs0⟩

/-- The state of a junction after its operands so far. -/
structure Junctions (U : Universe) (β : Bool) (ops : List Reading) (j : evaluation.analyses.Junction) :
    Prop where
  absorbed : j.absorbed = true ↔ ∃ a ∈ ops, a.Absorbs β
  settled : j.settled = true ↔ ∃ a ∈ ops, a.Decides β
  veto : j.veto.map why = (ops.filterMap Reading.why?).head?
  openKeys : Specification.keys j.«open» = union (ops.map Reading.openKeys)
  openB : Bounded U j.«open».val
  wf : ∀ r, j.veto = some r → WfOutcome U (.Veto r)

theorem junction_veto_spec (U : Universe) (first : Option Reason) (o : Outcome)
    (hf : ∀ r, first = some r → WfOutcome U (.Veto r)) (ho : WfOutcome U o) :
    evaluation.analyses.junction_veto first o ⦃ r => (∀ x, r = some x → WfOutcome U (.Veto x)) ∧
      r.map why = match first.map why with
        | some w => some w
        | none => match out o with | .value _ => none | .veto w => some w ⦄ := by
  unfold evaluation.analyses.junction_veto
  cases o with
  | Value v =>
    simp only [spec_ok, out]
    exact ⟨hf, by cases first <;> rfl⟩
  | Veto r =>
    simp only
    step as ⟨r', hr'⟩
    step as ⟨f, hfe⟩
    subst hr'
    cases first with
    | none =>
      simp only [hfe, Option.getD_none, out, Option.map_some, Option.map_none]
      exact ⟨by simpa using ho, trivial⟩
    | some x =>
      simp only [hfe, Option.getD_some, Option.map_some]
      exact ⟨by simpa using hf x rfl, trivial⟩

theorem junction_add_spec (U : Universe) (hU : U.card ≤ Usize.max) (β : Bool)
    (ops : List Reading) (j : evaluation.analyses.Junction) (a : Analysis) (h : Junctions U β ops j)
    (ha : Wf U a) :
    evaluation.analyses.junction_add j β a ⦃ r => Junctions U β (ops ++ [reading a]) r ⦄ := by
  unfold evaluation.analyses.junction_add
  step as ⟨ab, hab⟩
  step as ⟨st, hst⟩
  have hout : out a.outcome = (reading a).outcome := rfl
  rw [hout] at hab
  simp only [or_eq, and_eq]
  have hjv := junction_veto_spec U j.veto a.outcome h.wf ha.outcome
  step with hjv as ⟨o, how, hoe⟩
  have hB1 : Bounded U (alloc.vec.Vec.deref j.«open»).val := by simpa using h.openB
  have hB2 : Bounded U (alloc.vec.Vec.deref a.«open»).val := by simpa using ha.openKeys
  step as ⟨v, hv, hvm⟩
  refine ⟨?_, ?_, ?_, ?_, hv, how⟩
  · simp only [Bool.or_eq_true, h.absorbed, hab, List.mem_append, List.mem_singleton,
      or_and_right, exists_or, exists_eq_left, Reading.Absorbs]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, h.settled, hab, hst, List.mem_append,
      List.mem_singleton, or_and_right, exists_or, exists_eq_left, Reading.Decides,
      Reading.Absorbs]
    rw [and_comm (a := (reading a).outcome = _)]
  · rw [hoe, h.veto, hout, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, Reading.why?]
    cases hfm : ops.filterMap Reading.why? with
    | nil => cases (reading a).outcome <;> simp
    | cons w l => simp
  · rw [List.map_append, List.map_singleton, union_append, ← h.openKeys,
      keys_union (a := j.«open») (b := a.«open») (by simpa using hvm)]
    rfl

theorem junction_start_spec (U : Universe) (β : Bool) :
    evaluation.analyses.junction ⦃ j => Junctions U β [] j ⦄ := by
  unfold evaluation.analyses.junction
  simp only [spec_ok]
  exact ⟨by simp, by simp, by simp, by simp [keys_nil, union], by simpa using Bounded.nil U,
    by simp⟩

theorem junction_all_spec (U : Universe) (hU : U.card ≤ Usize.max) (β : Bool) (es : Slice Entry)
    (rs : Slice Read) (hr : InRange es.val rs.val) (hw : ∀ e ∈ es.val, Wf U e.analysis) :
    evaluation.analyses.junction_all β es rs ⦃ j => Junctions U β (readingsOf es.val rs.val) j ⦄ := by
  unfold evaluation.analyses.junction_all
  have hs := junction_start_spec U β
  step with hs as ⟨j0, hj0⟩
  unfold evaluation.analyses.junction_all_loop
  apply loop.spec_decr_nat
    (measure := fun (q : evaluation.analyses.Junction × Usize) => rs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rs.val.length ∧
      Junctions U β (readingsOf es.val (rs.val.take q.2.val)) q.1)
  · rintro ⟨j, i⟩ ⟨hi, h⟩
    unfold evaluation.analyses.junction_all_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < rs.val.length := by scalar_tac
      step as ⟨r, hre⟩
      have hm : r ∈ rs.val := hre ▸ List.getElem_mem hi'
      have hl := hr r hm
      step as ⟨e, he⟩
      have hwe : Wf U e.analysis := he ▸ hw _ (List.getElem_mem hl)
      have hadd := junction_add_spec U hU β _ j e.analysis h hwe
      step with hadd as ⟨s', hs'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.take_succ_eq_append_getElem hi']
      simp only [readingsOf, List.map_append, List.map_cons, List.map_nil]
      rw [← hre, readingAt_eq (e := e) (by rw [List.getElem?_eq_getElem hl, he])]
      exact hs'
    · have : i.val = rs.val.length := by scalar_tac
      simpa [this] using h
  · exact ⟨by simp, by simpa [readingsOf] using hj0⟩

theorem junction_analysis_spec (U : Universe) (hU : U.card ≤ Usize.max) (β : Bool)
    (es : Slice Entry) (rs : Slice Read) (hr : InRange es.val rs.val)
    (hw : ∀ e ∈ es.val, Wf U e.analysis)
    (hread : readUntil (Reading.Decides β) (readingsOf es.val rs.val) = readingsOf es.val rs.val) :
    evaluation.analyses.junction_analysis β es rs ⦃ a => Wf U a ∧ IsBoolean a.outcome ∧
      reading a = Specification.junction β (readingsOf es.val rs.val) ⦄ := by
  classical
  unfold evaluation.analyses.junction_analysis
  have hall := junction_all_spec U hU β es rs hr hw
  step with hall as ⟨j, hj⟩
  have hout : evaluation.analyses.junction_outcome β j.absorbed j.veto ⦃ o => WfOutcome U o ∧
      IsBoolean o ∧ out o = junctionOut β (readingsOf es.val rs.val) ⦄ := by
    unfold evaluation.analyses.junction_outcome junctionOut evaluation.outcomes.boolean
    split_ifs with h1 h2 h2
    · simp [out, val, item, WfOutcome, IsBoolean]
    · exact absurd (hj.absorbed.mp h1) h2
    · exact absurd (hj.absorbed.mpr h2) h1
    · rw [← hj.veto]
      cases hv : j.veto with
      | none => simp [out, val, item, WfOutcome, IsBoolean]
      | some r => simpa [out, IsBoolean] using hj.wf r hv
  step with hout as ⟨o, how, hob, hoe⟩
  have hne : Bounded U (alloc.vec.Vec.new Place).val := by simpa using Bounded.nil U
  split_ifs with hs
  · have hset := hj.settled.mp hs
    have hab : ∃ a ∈ readingsOf es.val rs.val, a.Absorbs β := by
      obtain ⟨a, ha, -, h⟩ := hset; exact ⟨a, ha, h⟩
    have hana := analysis_spec U o (alloc.vec.Vec.new Place) (alloc.vec.Vec.new Place) how hne hne
    step with hana as ⟨r, hr', hrw, hro⟩
    refine ⟨hrw, hro ▸ hob, ?_⟩
    rw [hr', hoe, Specification.junction, hread, ite_eq_left hset, junctionOut, ite_eq_left hab, keys_nil]
    rfl
  · have hset : ¬ ∃ a ∈ readingsOf es.val rs.val, a.Decides β :=
      fun h => hs (hj.settled.mpr h)
    step as ⟨K, hK⟩
    subst hK
    have hana := analysis_spec U o j.«open» j.«open» how hj.openB hj.openB
    step with hana as ⟨r, hr', hrw, hro⟩
    refine ⟨hrw, hro ▸ hob, ?_⟩
    rw [hr', hoe, Specification.junction, hread, ite_eq_right hset, hj.openKeys]

@[step]
theorem is_value_spec (o : Outcome) :
    evaluation.analyses.is_value o ⦃ b => b = true ↔ ∃ v, out o = .value v ⦄ := by
  unfold evaluation.analyses.is_value
  cases o <;> simp [out]

@[step]
theorem is_untrue_spec (o : Outcome) :
    evaluation.analyses.is_untrue o ⦃ b => b = true ↔ ∃ v, out o = .value v ∧ v ≠ .boolean true ⦄ := by
  unfold evaluation.analyses.is_untrue
  cases o with
  | Value v =>
    cases v with
    | Item v => cases v <;> simp [out, val, item, measureVal]
    | List es => simp [out, val]
  | Veto r => simp [out]

theorem probe_spec (U : Universe) (a : Analysis) (ha : Wf U a) :
    evaluation.analyses.probe a ⦃ r => Wf U r ∧ IsBoolean r.outcome ∧ reading r = Specification.probe (reading a) ⦄ := by
  unfold evaluation.analyses.probe evaluation.outcomes.boolean
  have hne : Bounded U (alloc.vec.Vec.new Place).val := by simpa using Bounded.nil U
  step as ⟨b, hb⟩
  step as ⟨K, hK⟩
  subst hK
  refine ⟨⟨ha.openKeys, hne, by intro ks h; simp at h⟩, by simp [IsBoolean], ?_⟩
  cases ho : a.outcome with
  | Value v =>
    have : b = true := hb.mpr ⟨_, by rw [ho]; rfl⟩
    simp [reading, out, val, item, keys_nil, Specification.probe, ho, this]
  | Veto r =>
    have : b = false := by
      rw [← Bool.not_eq_true, hb, ho]
      simp [out]
    simp [reading, out, val, item, keys_nil, Specification.probe, ho, this]

@[step]
theorem dependent_spec (U : Universe) (hU : U.card ≤ Usize.max) (a b : Analysis) (ha : Wf U a)
    (hb : Wf U b) :
    evaluation.analyses.dependent a b ⦃ r => Wf U r ∧ r.outcome = b.outcome ∧
      reading r = Specification.dependent (reading a) (reading b) ⦄ := by
  unfold evaluation.analyses.dependent
  step as ⟨o, ho⟩
  have hB1 : Bounded U (alloc.vec.Vec.deref a.«open»).val := by simpa using ha.openKeys
  have hB2 : Bounded U (alloc.vec.Vec.deref b.«open»).val := by simpa using hb.openKeys
  have hB3 : Bounded U (alloc.vec.Vec.deref b.asked).val := by simpa using hb.asked
  step as ⟨K, hK, hKm⟩
  step as ⟨A, hA, hAm⟩
  subst ho
  have hana := analysis_spec U b.outcome K A hb.outcome hK hA
  step with hana as ⟨r, hr, hrw, hro⟩
  refine ⟨hrw, hro, ?_⟩
  have h1 := keys_union (a := a.«open») (b := b.«open») (r := K) (by simpa using hKm)
  have h2 := keys_union (a := a.«open») (b := b.asked) (r := A) (by simpa using hAm)
  rw [hr, h1, h2]
  rfl

open Classical in
/-- The check of a predicate (7.8). -/
noncomputable def checkA (r : Reason) (a : Analysis) : Analysis :=
  if out a.outcome = .value (.boolean false) then ⟨.Veto r, a.«open», a.«open»⟩ else a

theorem checkA_reading (r : Reason) (a : Analysis) :
    reading (checkA r a) = check (why r) (reading a) := by
  unfold checkA check
  by_cases h : out a.outcome = .value (.boolean false)
  · have h' : (reading a).outcome = .value (.boolean false) := h
    rw [ite_eq_left h, ite_eq_left h']
    rfl
  · have h' : ¬ (reading a).outcome = .value (.boolean false) := h
    rw [ite_eq_right h, ite_eq_right h']

theorem checkA_wf {U : Universe} {r : Reason} {a : Analysis} (hr : WfOutcome U (.Veto r))
    (ha : Wf U a) : Wf U (checkA r a) := by
  unfold checkA
  split_ifs
  · exact ⟨ha.openKeys, ha.openKeys, hr⟩
  · exact ha

@[step]
theorem checked_spec (a : Analysis) (r : Reason) :
    evaluation.analyses.check a r ⦃ x => x = checkA r a ⦄ := by
  unfold evaluation.analyses.check checkA
  step as ⟨b, hb⟩
  by_cases h : b = true
  · rw [ite_eq_left h, ite_eq_left (hb.mp h)]
    step as ⟨r', hr'⟩
    step as ⟨K, hK⟩
    rw [hr', hK]
  · rw [ite_eq_right h, ite_eq_right (fun hx => h (hb.mpr hx))]
    step as ⟨x, hx⟩
    exact hx

/-- The reason of a predicate that is false (7.8). -/
def refusalA (place : Place) (provided : Bool) (message : Usize) : Reason :=
  if provided then .InvalidData place message else .Computation (.Program message)

theorem refusalA_why (place : Place) (provided : Bool) (message : Usize) :
    why (refusalA place provided message) = Specification.refusal place provided message := by
  cases provided <;> rfl

theorem refusalA_wf (U : Universe) (place : Place) (provided : Bool) (message : Usize) :
    WfOutcome U (.Veto (refusalA place provided message)) := by
  intro ks h
  cases provided <;> simp [refusalA] at h

@[step]
theorem refusal_spec (place : Place) (provided : Bool) (message : Usize) :
    evaluation.analyses.refusal place provided message ⦃ r => r = refusalA place provided message ⦄ := by
  unfold evaluation.analyses.refusal refusalA
  cases provided <;> simp

/-- The checks of the predicates that are read. -/
noncomputable def checksOf (entries : List Entry) (reads : List Read)
    (predicates : List ir.program.Predicate) (place : Place) (provided : Bool) : List Analysis :=
  (analysesOf entries reads).zipWith
    (fun a (c : ir.program.Predicate) => checkA (refusalA place provided c.message) a) predicates

theorem check_all_spec (U : Universe) (hU : U.card ≤ Usize.max) (es : Slice Entry)
    (rs : Slice Read) (cs : Slice ir.program.Predicate) (place : Place) (provided : Bool)
    (hl : rs.val.length ≤ cs.val.length)
    (hr : InRange es.val rs.val) (hw : ∀ e ∈ es.val, Wf U e.analysis) :
    evaluation.analyses.check_all es rs cs place provided
      ⦃ s => Stricts U (checksOf es.val rs.val cs.val place provided) s ⦄ := by
  unfold evaluation.analyses.check_all
  have hs := strict_spec U
  step with hs as ⟨s0, hs0⟩
  unfold evaluation.analyses.check_all_loop
  apply loop.spec_decr_nat
    (measure := fun (q : evaluation.analyses.Strict × Usize) => rs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rs.val.length ∧
      Stricts U (checksOf es.val (rs.val.take q.2.val) (cs.val.take q.2.val) place provided) q.1)
  · rintro ⟨s, i⟩ ⟨hi, h⟩
    unfold evaluation.analyses.check_all_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < rs.val.length := by scalar_tac
      have hic : i.val < cs.val.length := by omega
      step as ⟨c, hce⟩
      step as ⟨reason, hreason⟩
      step as ⟨r, hre⟩
      have hm : r ∈ rs.val := hre ▸ List.getElem_mem hi'
      have hlr := hr r hm
      step as ⟨e, he⟩
      step as ⟨a, ha⟩
      have hwe : Wf U a := by
        rw [ha, hreason]
        exact checkA_wf (refusalA_wf U place provided c.message) (he ▸ hw _ (List.getElem_mem hlr))
      have hlen : (checksOf es.val (rs.val.take i.val) (cs.val.take i.val) place provided).length
          < Usize.max := by
        simp only [checksOf, List.length_zipWith, analysesOf, List.length_map, List.length_take]
        scalar_tac
      have hadd := strict_add_spec U hU _ s a h hwe hlen
      step with hadd as ⟨s', hs'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hlz : (analysesOf es.val (rs.val.take i.val)).length = (cs.val.take i.val).length := by
        simp only [analysesOf, List.length_map, List.length_take]; omega
      rw [hi'', List.take_succ_eq_append_getElem hi', List.take_succ_eq_append_getElem hic]
      simp only [checksOf, analysesOf, List.map_append, List.map_cons, List.map_nil] at hlz ⊢
      rw [List.zipWith_append hlz]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left]
      rw [← hre, ← hce, analysisOf_eq (e := e) (by rw [List.getElem?_eq_getElem hlr, he]),
        ← hreason, ← ha]
      exact hs'
    · have : i.val = rs.val.length := by scalar_tac
      simp only [spec_ok]
      rw [this, List.take_length] at h
      have hz : checksOf es.val rs.val (cs.val.take rs.val.length) place provided =
          checksOf es.val rs.val cs.val place provided := by
        have hlen : (analysesOf es.val rs.val).length = rs.val.length := by simp [analysesOf]
        unfold checksOf
        conv_rhs => rw [List.zipWith_eq_zipWith_take_min, hlen, Nat.min_eq_left hl,
          ← hlen, List.take_length, hlen]
      rw [hz] at h
      exact h
  · exact ⟨by simp, by simpa [checksOf, analysesOf] using hs0⟩

end Lemma.Proofs
