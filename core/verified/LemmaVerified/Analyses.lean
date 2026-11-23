import LemmaVerified.Keys

/-! The combinators of analyses (`core/src/analyses.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers Rules

theorem slice_clone {T : Type} {c : T → Result T} (h : ∀ x, c x = ok x) (s : Slice T) :
    Slice.clone c s = ok s := by
  have := Slice.clone_spec (clone := c) (s := s) (fun x _ => h x)
  cases hr : Slice.clone c s <;> simp_all

theorem vec_clone {T : Type} {c : core.clone.Clone T} (h : ∀ x, c.clone x = ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone c v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rw [slice_clone h]
  simp

theorem keys_clone (v : alloc.vec.Vec Key) :
    alloc.vec.CloneVec.clone Key.Insts.CoreCloneClone v = ok v := vec_clone key_clone v

theorem reason_clone (r : Reason) : Reason.Insts.CoreCloneClone.clone r = ok r := by
  cases r <;> simp [Reason.Insts.CoreCloneClone.clone, keys_clone,
    Message.Insts.CoreCloneClone.clone, lift]

theorem outcome_clone (o : Outcome) : Outcome.Insts.CoreCloneClone.clone o = ok o := by
  cases o <;> simp [Outcome.Insts.CoreCloneClone.clone, reason_clone,
    Value.Insts.CoreCloneClone.clone]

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

/-- The keys of an outcome are from a set. -/
def WfOutcome (U : Universe) (o : Outcome) : Prop :=
  ∀ ks, o = .Veto (.Missing ks) → Bounded U ks.val

/-- The keys of an analysis are from a set. -/
structure Wf (U : Universe) (a : Analysis) : Prop where
  openKeys : Bounded U a.«open».val
  asked : Bounded U a.asked.val
  outcome : WfOutcome U a.outcome

theorem Bounded.nil (U : Universe) : Bounded U [] := ⟨by simp [Ascending], by simp⟩

theorem Bounded.one {U : Universe} {k : Key} (h : k ∈ U) : Bounded U [k] :=
  ⟨by simp [Ascending], by simpa using h⟩

theorem keys_nil : keys (alloc.vec.Vec.new Key) = ∅ := by
  ext k; simp [keys]

theorem keys_eq_empty (v : alloc.vec.Vec Key) : keys v = ∅ ↔ v.length = 0 := by
  simp only [keys, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  rw [← List.eq_nil_iff_forall_not_mem]
  simp

@[step]
theorem settled_spec (U : Universe) (v : Value) :
    analyses.settled v ⦃ a => reading a = settledValue v ∧ Wf U a ⦄ := by
  unfold analyses.settled
  simp only [spec_ok]
  refine ⟨by simp [reading, settledValue, out, keys_nil], ?_, ?_, ?_⟩
  · simpa using Bounded.nil U
  · simpa using Bounded.nil U
  · intro ks h; simp at h

@[step]
theorem fixed_spec (U : Universe) (r : Reason) (h : WfOutcome U (.Veto r)) :
    analyses.fixed r ⦃ a => reading a = fixed (why r) ∧ Wf U a ⦄ := by
  unfold analyses.fixed
  simp only [spec_ok]
  refine ⟨by simp [reading, fixed, out, keys_nil], ?_, ?_, h⟩
  · simpa using Bounded.nil U
  · simpa using Bounded.nil U

@[step]
theorem unprovided_spec (U : Universe) (k : Key) (h : k ∈ U) :
    analyses.unprovided k ⦃ a => reading a = ⟨.veto (.missing {k}), {k}, {k}⟩ ∧ Wf U a ⦄ := by
  unfold analyses.unprovided
  step as ⟨v, hv⟩
  have hk : keys v = {k} := by ext x; simp [keys, hv]
  have hb : Bounded U v.val := hv ▸ Bounded.one h
  refine ⟨by simp [reading, out, why, hk], hb, hb, ?_⟩
  intro ks he
  simp only [Outcome.Veto.injEq, Reason.Missing.injEq] at he
  exact he ▸ hb

@[step]
theorem analysis_spec (U : Universe) (o : Outcome) (K A : alloc.vec.Vec Key)
    (ho : WfOutcome U o) (hK : Bounded U K.val) (hA : Bounded U A.val) :
    analyses.analysis o K A ⦃ a => reading a = Rules.analysis (out o) (keys K) (keys A) ∧
      Wf U a ⦄ := by
  unfold analyses.analysis
  split <;> simp only [spec_ok]
  · refine ⟨by simp [reading, Rules.analysis, out, keys_nil], hK, ?_, ho⟩
    simpa using Bounded.nil U
  · exact ⟨by simp [reading, Rules.analysis, out], hK, hA, ho⟩

@[step]
theorem is_settled_spec (a : Analysis) :
    analyses.is_settled a ⦃ b => b = true ↔ (reading a).Settled ⦄ := by
  unfold analyses.is_settled
  step*
  simp_all [Reading.Settled, reading, keys_eq_empty]

@[step]
theorem is_hard_spec (a : Analysis) :
    analyses.is_hard a ⦃ b => b = true ↔ (reading a).hard ≠ none ⦄ := by
  unfold analyses.is_hard
  obtain ⟨o, K, A⟩ := a
  cases o with
  | Value v => simp [reading, out, Reading.hard]
  | Veto r => cases r <;> simp [reading, out, why, Reading.hard]

@[step]
theorem is_definitive_spec (a : Analysis) :
    analyses.is_definitive a ⦃ b => b = true ↔ (reading a).Definitive ⦄ := by
  unfold analyses.is_definitive
  step*
  all_goals simp_all [Reading.Definitive]

@[step]
theorem can_yield_spec (a : Analysis) :
    analyses.can_yield a ⦃ b => b = true ↔ (reading a).CanYield ⦄ := by
  unfold analyses.can_yield
  obtain ⟨o, K, A⟩ := a
  cases o with
  | Value v => simp [reading, out, Reading.CanYield, Reading.isValue]
  | Veto r =>
    step*
    simp_all [reading, out, Reading.CanYield, Reading.isValue, keys_eq_empty]

/-- The state of a strict operator after its operands so far. -/
structure Stricts (U : Universe) (ops : List Reading) (s : analyses.Strict) : Prop where
  hard : s.hard.map why = (ops.filterMap Reading.hard).head?
  soft : ∀ ks, s.hard ≠ some (.Missing ks)
  missing : s.missing = true ↔ ∃ a ∈ ops, a.isMissing
  keys : Rules.keys s.keys = union (ops.map Reading.missing)
  values : s.values.val = ops.filterMap Reading.value?
  openKeys : Rules.keys s.«open» = union (ops.map Reading.openKeys)
  asked : Rules.keys s.asked = union (ops.map Reading.askOrOpen)
  definitive : s.definitive = true ↔ ∃ a ∈ ops, a.Definitive
  keysB : Bounded U s.keys.val
  openB : Bounded U s.«open».val
  askedB : Bounded U s.asked.val

theorem union_append (l : List (Set Key)) (s : Set Key) :
    union (l ++ [s]) = union l ∪ s := by
  ext k; simp [union, or_and_right, exists_or]

theorem keys_union {a b r : alloc.vec.Vec Key}
    (h : ∀ k, k ∈ r.val ↔ k ∈ a.val ∨ k ∈ b.val) : keys r = keys a ∪ keys b := by
  ext k; simp [keys, h]

@[step]
theorem strict_spec (U : Universe) : analyses.strict ⦃ s => Stricts U [] s ⦄ := by
  unfold analyses.strict
  simp only [spec_ok]
  constructor <;> simp [keys_nil, union, Bounded.nil]

@[step]
theorem keep_first_spec (first : Option Reason) (r : Reason) :
    analyses.keep_first first r ⦃ o => o = some (first.getD r) ⦄ := by
  unfold analyses.keep_first
  cases first <;> simp

theorem head_append {α : Type} (l : List α) (a : α) :
    (l ++ [a]).head? = some (l.head?.getD a) := by cases l <;> simp

@[step]
theorem strict_add_spec (U : Universe) (hU : U.card ≤ Usize.max) (ops : List Reading)
    (s : analyses.Strict) (a : Analysis) (h : Stricts U ops s) (ha : Wf U a)
    (hl : ops.length < Usize.max) :
    analyses.strict_add s a ⦃ r => Stricts U (ops ++ [reading a]) r ⦄ := by
  unfold analyses.strict_add
  have hlen : s.values.length ≤ ops.length := by
    have := congrArg List.length h.values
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
  have hd : (if b = true then ok true else ok s.definitive) ⦃ b1 =>
      b1 = true ↔ ∃ x ∈ ops ++ [reading a], x.Definitive ⦄ := by
    have := h.definitive
    split_ifs with hb'
    · simp only [spec_ok, List.mem_append, List.mem_singleton, true_iff]
      exact ⟨_, Or.inr rfl, hb.mp hb'⟩
    · have hn : ¬ (reading a).Definitive := fun hx => hb' (hb.mpr hx)
      simp only [spec_ok, this, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨x, hx, hd⟩; exact ⟨x, Or.inl hx, hd⟩
      · rintro ⟨x, hx | rfl, hd⟩
        · exact ⟨x, hx, hd⟩
        · exact absurd hd hn
  step with hd as ⟨b1, hb1⟩
  have hopen : keys v = union ((ops ++ [reading a]).map Reading.openKeys) := by
    rw [List.map_append, List.map_singleton, union_append, ← h.openKeys,
      keys_union (a := s.«open») (b := a.«open») (by simpa using hvm)]
    rfl
  obtain ⟨o, K, A⟩ := a
  cases o with
  | Value value =>
    step as ⟨v1, hv1, hv1m⟩
    step as ⟨v2, hv2⟩
    refine ⟨?_, h.soft, ?_, ?_, ?_, hopen, ?_, hb1, h.keysB, hv, hv1⟩
    · simpa [reading, out, Reading.hard] using h.hard
    · simpa [reading, out, Reading.isMissing] using h.missing
    · simpa [reading, out, Reading.missing, union] using h.keys
    · simp [reading, out, Reading.value?, hv2, h.values]
    · rw [List.map_append, List.map_singleton, union_append, ← h.asked,
        keys_union (a := s.asked) (b := K) (by simpa using hv1m)]
      rfl
  | Veto r =>
    simp only
    unfold analyses.strict_veto
    step as ⟨v1, hv1, hv1m⟩
    have hasked : keys v1 = union ((ops ++ [reading ⟨.Veto r, K, A⟩]).map
        Reading.askOrOpen) := by
      rw [List.map_append, List.map_singleton, union_append, ← h.asked,
        keys_union (a := s.asked) (b := A) (by simpa using hv1m)]
      rfl
    cases r with
    | Missing ks =>
      have hB6 : Bounded U (alloc.vec.Vec.deref ks).val := by
        simpa using ha.outcome ks rfl
      step as ⟨v2, hv2, hv2m⟩
      refine ⟨?_, h.soft, ?_, ?_, ?_, hopen, hasked, hb1, hv2, hv, hv1⟩
      · simpa [reading, out, why, Reading.hard] using h.hard
      · simp [reading, out, why, Reading.isMissing]
      · rw [List.map_append, List.map_singleton, union_append, ← h.keys,
          keys_union (a := s.keys) (b := ks) (by simpa using hv2m)]
        rfl
      · simpa [reading, out, Reading.value?, List.filterMap_cons] using h.values
    | Computation m =>
      step as ⟨r, hr⟩
      step as ⟨f, hf⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, hopen, hasked, hb1, h.keysB, hv, hv1⟩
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
      refine ⟨?_, ?_, ?_, ?_, ?_, hopen, hasked, hb1, h.keysB, hv, hv1⟩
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
    analyses.branch_outcome c b d ⦃ o => WfOutcome U o ∧
      out o = (match (reading c).outcome with
        | .value (.Boolean true) => (reading b).outcome
        | .value (.Boolean false) => (reading d).outcome
        | .veto r => .veto r) ⦄ := by
  unfold analyses.branch_outcome
  obtain ⟨o, K, A⟩ := c
  cases o with
  | Value v =>
    obtain ⟨v⟩ := v
    cases v
    · simpa [outcome_clone, reading, out] using hd.outcome
    · simpa [outcome_clone, reading, out] using hb.outcome
  | Veto r => simpa [reason_clone, reading, out] using hc.outcome

open Classical in
@[step]
theorem branch_asked_spec (U : Universe) (hU : U.card ≤ Usize.max) (c b d : Analysis)
    (hc : Wf U c) (hb : Wf U b) (hd : Wf U d) :
    analyses.branch_asked c b d ⦃ A => Bounded U A.val ∧ keys A =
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
  unfold analyses.branch_asked
  rw [hB, hB]
  step as ⟨b1, hb1⟩
  have go : (do
      let v ← key_sets.union (alloc.vec.Vec.deref c.«open») (alloc.vec.Vec.deref b.asked)
      key_sets.union (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref d.asked)) ⦃ A =>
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
    analyses.branch c b d ⦃ r => reading r = Rules.branch (reading c) (reading b) (reading d) ∧
      Wf U r ⦄ := by
  have hB1 : Bounded U (alloc.vec.Vec.deref c.«open»).val := by simpa using hc.openKeys
  have hB2 : Bounded U (alloc.vec.Vec.deref b.«open»).val := by simpa using hb.openKeys
  have hB3 : Bounded U (alloc.vec.Vec.deref d.«open»).val := by simpa using hd.openKeys
  unfold analyses.branch
  step as ⟨o, ho, hoe⟩
  step as ⟨v, hv, hvm⟩
  have hB4 : Bounded U (alloc.vec.Vec.deref v).val := by simpa using hv
  step as ⟨v1, hv1, hv1m⟩
  step as ⟨A, hA, hAe⟩
  step as ⟨r, hr, hrw⟩
  refine ⟨?_, hrw⟩
  rw [hr, Rules.branch, ite_eq_right hs, hoe, hAe,
    keys_union (a := v) (b := d.«open») (by simpa using hv1m),
    keys_union (a := c.«open») (b := b.«open») (by simpa using hvm)]
  rfl

end Lemma.Proofs
