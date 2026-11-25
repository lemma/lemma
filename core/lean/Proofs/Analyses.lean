import Proofs.Keys

/-! The combinators of outcomes (`core/src/evaluation/analyses.rs`). -/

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

theorem needs_clone (v : alloc.vec.Vec Need) :
    alloc.vec.CloneVec.clone Need.Insts.CoreCloneClone v = ok v := vec_clone need_clone v

theorem message_clone (m : Message) : Message.Insts.CoreCloneClone.clone m = ok m := rfl

@[step]
theorem needs_clone_spec (v : alloc.vec.Vec Need) :
    alloc.vec.CloneVec.clone Need.Insts.CoreCloneClone v ⦃ r => r = v ⦄ := by simp [needs_clone]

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
  cases o <;> simp [Outcome.Insts.CoreCloneClone.clone, value_clone, message_clone, needs_clone]

@[step]
theorem outcome_clone_spec (o : Outcome) :
    Outcome.Insts.CoreCloneClone.clone o ⦃ o' => o' = o ⦄ := by simp [outcome_clone]

/-- What an outcome waits for is from a set, and is not empty. -/
def Wf (U : Universe) (o : Outcome) : Prop :=
  ∀ ns, o = .Waits ns → Bounded U ns.val ∧ ns.val ≠ []

theorem wf_value (U : Universe) (v : Value) : Wf U (.Value v) := fun ns h => by simp at h

theorem wf_veto (U : Universe) (m : Message) : Wf U (.Veto m) := fun ns h => by simp at h

theorem Bounded.nil (U : Universe) : Bounded U [] := ⟨by simp [Ascending], by simp⟩

theorem Bounded.one {U : Universe} {n : Need} (h : n ∈ U) : Bounded U [n] :=
  ⟨by simp [Ascending], by simpa using h⟩

/-- A need as it is in a set. -/
def needOf (n : Need) : Place × Lack := (n.place, n.lack)

theorem mem_needs {v : alloc.vec.Vec Need} {x : Place × Lack} :
    x ∈ needs v ↔ ∃ n ∈ v.val, x = needOf n := Iff.rfl

theorem needs_nonempty {v : alloc.vec.Vec Need} (h : v.val ≠ []) : (needs v).Nonempty := by
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨needOf n, n, hn, rfl⟩

/-- What can wait for nothing does not wait. -/
theorem no_waits {o : Outcome} (h : ∀ U, Wf U o) : ∀ ns, o ≠ .Waits ns := by
  intro ns hn
  obtain ⟨hb, hne⟩ := h ∅ ns hn
  obtain ⟨n, hm⟩ := List.exists_mem_of_ne_nil _ hne
  exact absurd (hb.mem n hm) (Finset.notMem_empty n)

theorem wf_no_waits {o : Outcome} (h : Wf ∅ o) : ∀ ns, o ≠ .Waits ns := by
  intro ns hn
  obtain ⟨hb, hne⟩ := h ns hn
  obtain ⟨n, hm⟩ := List.exists_mem_of_ne_nil _ hne
  exact absurd (hb.mem n hm) (Finset.notMem_empty n)

theorem wf_empty {o : Outcome} (h : Wf ∅ o) (U : Universe) : Wf U o := by
  intro ns hn
  obtain ⟨hb, hne⟩ := h ns hn
  obtain ⟨n, hm⟩ := List.exists_mem_of_ne_nil _ hne
  exact absurd (hb.mem n hm) (Finset.notMem_empty n)

/-- A request value, or a parameter, that waits for its key. -/
@[step]
theorem waits_spec (U : Universe) (pl : Place) (l : Lack) (h : (⟨pl, l⟩ : Need) ∈ U) :
    evaluation.outcomes.waits pl l ⦃ o => out o = .waits {(pl, l)} ∧ Wf U o ∧
      ∃ ns, o = .Waits ns ⦄ := by
  unfold evaluation.outcomes.waits
  step as ⟨v, hv⟩
  refine ⟨?_, ?_, _, rfl⟩
  · simp only [out, Out.waits.injEq]
    ext x
    simp [needs, hv]
  · intro ns he
    simp only [Outcome.Waits.injEq] at he
    subst he
    rw [hv]
    exact ⟨Bounded.one h, by simp⟩

@[step]
theorem is_veto_spec (o : Outcome) :
    evaluation.analyses.is_veto o ⦃ b => b = true ↔ (out o).IsVeto ⦄ := by
  unfold evaluation.analyses.is_veto
  cases o <;> simp [out, Out.IsVeto]

@[step]
theorem is_boolean_spec (o : Outcome) (b : Bool) :
    evaluation.analyses.is_boolean o b ⦃ r => r = true ↔ out o = .value (.boolean b) ⦄ := by
  unfold evaluation.analyses.is_boolean
  cases o with
  | Value v =>
    cases v with
    | Item v => cases v <;> simp [out, val, item, measureVal]
    | List es => simp [out, val]
  | Veto m => simp [out]
  | Waits ns => simp [out]

/-- An outcome that has no value but a boolean. -/
def IsBoolean (o : Outcome) : Prop := ∀ v, o = .Value v → ∃ b, v = .Item (.Boolean b)

/-- The needs of runs. -/
def runNeeds (runs : List (alloc.vec.Vec Need)) : Needs := {x | ∃ n, InRuns runs n ∧ x = needOf n}

/-- The state of runs after outcomes so far. -/
structure RunState (U : Universe) (os : List Out) (runs : List (alloc.vec.Vec Need)) : Prop where
  ok : RunsOk U runs
  length : runs.length ≤ os.length
  empty : runs = [] ↔ ¬ ∃ o ∈ os, o.IsWaiting
  needs : runNeeds runs = waited os

theorem waited_append (os : List Out) (o : Out) :
    waited (os ++ [o]) = waited os ∪ waited [o] := by
  ext n
  simp only [waited, List.mem_append, List.mem_singleton, Set.mem_union]
  constructor
  · rintro ⟨N, h | h, hn⟩
    · exact .inl ⟨N, h, hn⟩
    · exact .inr ⟨N, h, hn⟩
  · rintro (⟨N, h, hn⟩ | ⟨N, h, hn⟩)
    · exact ⟨N, .inl h, hn⟩
    · exact ⟨N, .inr h, hn⟩

theorem RunState.nil (U : Universe) : RunState U [] [] where
  ok := by simp [RunsOk]
  length := by simp
  empty := by simp
  needs := by simp [runNeeds, InRuns, waited]

/-- An outcome that does not wait. -/
theorem RunState.keep {U : Universe} {os : List Out} {runs : List (alloc.vec.Vec Need)}
    (h : RunState U os runs) {o : Out} (ho : ¬ o.IsWaiting) : RunState U (os ++ [o]) runs where
  ok := h.ok
  length := by have := h.length; simp; omega
  empty := by
    rw [h.empty]
    simp [or_and_right, exists_or, ho]
  needs := by
    rw [h.needs, waited_append]
    have : waited [o] = ∅ := by
      ext n
      simp only [waited, List.mem_singleton, Set.mem_empty_iff_false, iff_false]
      rintro ⟨N, hN, -⟩
      exact ho ⟨N, hN.symm⟩
    rw [this, Set.union_empty]

/-- An outcome that waits. -/
theorem RunState.more {U : Universe} {os : List Out} {runs : List (alloc.vec.Vec Need)}
    (h : RunState U os runs) {ns : alloc.vec.Vec Need} {runs' : List (alloc.vec.Vec Need)}
    (hok : RunsOk U runs') (hne : runs' ≠ []) (hl : runs'.length ≤ runs.length + 1)
    (hm : ∀ n, InRuns runs' n ↔ InRuns runs n ∨ n ∈ ns.val) :
    RunState U (os ++ [.waits (Specification.needs ns)]) runs' where
  ok := hok
  length := by have := h.length; simp; omega
  empty := by
    simp only [hne, false_iff, not_not]
    exact ⟨.waits (Specification.needs ns), by simp, _, rfl⟩
  needs := by
    rw [waited_append, ← h.needs]
    ext x
    simp only [runNeeds, hm, waited, List.mem_singleton, Out.waits.injEq, Set.mem_union]
    constructor
    · rintro ⟨n, hn | hn, rfl⟩
      · exact .inl ⟨n, hn, rfl⟩
      · exact .inr ⟨_, rfl, n, hn, rfl⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨N, rfl, n, hn, rfl⟩)
      · exact ⟨n, .inl hn, rfl⟩
      · exact ⟨n, .inr hn, rfl⟩

/-- The set of runs. -/
theorem set_of_out {U : Universe} (hU : U.card ≤ Usize.max) {os : List Out}
    {runs : alloc.vec.Vec (alloc.vec.Vec Need)} (h : RunState U os runs.val)
    (hne : runs.val ≠ []) (hos : ∀ N, .waits N ∈ os → N.Nonempty) :
    evaluation.key_sets.set_of runs ⦃ r => Wf U (.Waits r) ∧
      needs r = waited os ⦄ := by
  have hset := set_of_spec U hU runs h.ok
  step with hset as ⟨r, hr, hm⟩
  have hn : needs r = waited os := by
    rw [← h.needs]
    ext x
    simp [needs, runNeeds, hm, needOf]
  refine ⟨?_, hn⟩
  intro ns he
  obtain rfl := Outcome.Waits.inj he
  refine ⟨hr, fun hnil => ?_⟩
  have hw : ∃ o ∈ os, o.IsWaiting := by
    by_contra hc
    exact hne (h.empty.mpr hc)
  obtain ⟨o, ho, N, rfl⟩ := hw
  obtain ⟨x, hx⟩ := hos N ho
  have : x ∈ needs r := by rw [hn]; exact ⟨N, ho, hx⟩
  obtain ⟨n, hn', -⟩ := this
  rw [hnil] at hn'
  simp at hn'

/-- The state of a strict operator after its operands so far. -/
structure StrictState (U : Universe) (os : List Out) (s : evaluation.analyses.Strict) : Prop where
  veto : s.veto = (os.filterMap Out.veto?).head?
  runs : RunState U os s.runs.val
  values : s.values.val.map val = os.filterMap Out.value?

/-- The value of an outcome. -/
def raw : Outcome → Option Value
  | .Value v => some v
  | _ => none

/-- The state of a strict operator after its operands so far: what it is for their outcomes, and their
values. -/
structure Stricts (U : Universe) (xs : List Outcome) (s : evaluation.analyses.Strict) : Prop where
  raws : s.values.val = xs.filterMap raw
  state : StrictState U (xs.map out) s

@[step]
theorem strict_spec (U : Universe) : evaluation.analyses.strict ⦃ s => Stricts U [] s ⦄ := by
  unfold evaluation.analyses.strict
  simp only [spec_ok]
  exact ⟨by simp, by simp, by simpa using RunState.nil U, by simp⟩

@[step]
theorem keep_first_spec (first : Option Message) (m : Message) :
    evaluation.analyses.keep_first first m ⦃ o => o = some (first.getD m) ⦄ := by
  unfold evaluation.analyses.keep_first
  cases first <;> simp

theorem head_append {α : Type} (l : List α) (a : α) :
    (l ++ [a]).head? = some (l.head?.getD a) := by cases l <;> simp

@[step]
theorem strict_add_spec (U : Universe) (hU : U.card ≤ Usize.max) (xs : List Outcome)
    (s : evaluation.analyses.Strict) (o : Outcome) (hxs : Stricts U xs s) (ho : Wf U o)
    (hl : xs.length < Usize.max) :
    evaluation.analyses.strict_add s o ⦃ r => Stricts U (xs ++ [o]) r ⦄ := by
  unfold evaluation.analyses.strict_add
  obtain ⟨hraws, h⟩ := hxs
  cases o with
  | Value value =>
    have hlen : s.values.length ≤ xs.length := by
      have h2 := List.length_filterMap_le raw xs
      rw [← hraws] at h2
      simpa using h2
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    subst hv
    refine ⟨by simp [hv1, hraws, raw], ?_, ?_, ?_⟩
    · simpa [out, Out.veto?] using h.veto
    · simpa [out] using h.runs.keep (o := .value (val v)) (by simp [Out.IsWaiting])
    · simp [out, Out.value?, hv1, h.values]
  | Veto m =>
    simp only
    step as ⟨f, hf⟩
    refine ⟨by simp [hraws, raw, List.filterMap_cons], ?_, ?_, ?_⟩
    · rw [hf, h.veto]
      simp only [List.map_append, List.map_cons, List.map_nil, List.filterMap_append]
      rw [show [out (.Veto m)].filterMap Out.veto? = [m] by simp [out, Out.veto?], head_append]
    · simpa [out] using h.runs.keep (o := .veto m) (by simp [Out.IsWaiting])
    · simpa [out, Out.value?, List.filterMap_cons] using h.values
  | Waits ns =>
    simp only
    have hB : Bounded U (alloc.vec.Vec.deref ns).val := by simpa using (ho ns rfl).1
    have hlr : s.runs.length < Usize.max := by
      have := h.runs.length
      simp only [List.length_map] at this
      simp only [alloc.vec.Vec.length]
      omega
    have hws := with_set_spec U hU s.runs _ h.runs.ok hB hlr
    step with hws as ⟨r, hr, hne, hrl, hm⟩
    refine ⟨by simp [hraws, raw, List.filterMap_cons], ?_, ?_, ?_⟩
    · simpa [out, Out.veto?, List.filterMap_cons] using h.veto
    · simpa [out] using h.runs.more hr hne hrl (by simpa using hm)
    · simpa [out, Out.value?, List.filterMap_cons] using h.values

/-! ## Entries that are read -/

/-- The outcome of the entry at an index. -/
def outAt (entries : List Entry) (i : Nat) : Out :=
  match entries[i]? with
  | some e => out e.outcome
  | none => .waits ∅

/-- The outcomes of the entries that are read. -/
def outsOf (entries : List Entry) (reads : List Usize) : List Out :=
  reads.map fun r => outAt entries r.val

theorem outAt_eq {es : List Entry} {i : Nat} {e : Entry} (h : es[i]? = some e) :
    outAt es i = out e.outcome := by
  unfold outAt; rw [h]

/-- Every read is of an entry. -/
def InRange (entries : List Entry) (reads : List Usize) : Prop :=
  ∀ r ∈ reads, r.val < entries.length

/-- The outcome of the entry at an index. -/
def outcomeAt (entries : List Entry) (i : Nat) : Outcome :=
  match entries[i]? with
  | some e => e.outcome
  | none => .Waits (alloc.vec.Vec.new Need)

theorem outcomeAt_eq {es : List Entry} {i : Nat} {e : Entry} (h : es[i]? = some e) :
    outcomeAt es i = e.outcome := by
  unfold outcomeAt; rw [h]

/-- The outcomes of the entries that are read. -/
def outcomesOf (entries : List Entry) (reads : List Usize) : List Outcome :=
  reads.map fun r => outcomeAt entries r.val

theorem outcomesOf_out {es : List Entry} {rs : List Usize} (h : InRange es rs) :
    (outcomesOf es rs).map out = outsOf es rs := by
  simp only [outcomesOf, outsOf, List.map_map]
  apply List.map_congr_left
  intro r hr
  have := List.getElem?_eq_getElem (h r hr)
  simp only [Function.comp]
  rw [outcomeAt_eq this, outAt_eq this]

theorem strict_all_spec (U : Universe) (hU : U.card ≤ Usize.max) (es : Slice Entry)
    (rs : Slice Usize) (hr : InRange es.val rs.val) (hw : ∀ e ∈ es.val, Wf U e.outcome) :
    evaluation.analyses.strict_all es rs ⦃ s => Stricts U (outcomesOf es.val rs.val) s ⦄ := by
  unfold evaluation.analyses.strict_all
  have hs := strict_spec U
  step with hs as ⟨s0, hs0⟩
  unfold evaluation.analyses.strict_all_loop
  apply loop.spec_decr_nat
    (measure := fun (q : evaluation.analyses.Strict × Usize) => rs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rs.val.length ∧
      Stricts U (outcomesOf es.val (rs.val.take q.2.val)) q.1)
  · rintro ⟨s, i⟩ ⟨hi, h⟩
    unfold evaluation.analyses.strict_all_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < rs.val.length := by scalar_tac
      step as ⟨r, hre⟩
      have hm : r ∈ rs.val := hre ▸ List.getElem_mem hi'
      have hl := hr r hm
      step as ⟨e, he⟩
      have hwe : Wf U e.outcome := he ▸ hw _ (List.getElem_mem hl)
      have hlen : (outcomesOf es.val (rs.val.take i.val)).length < Usize.max := by
        simp only [outcomesOf, List.length_map, List.length_take]
        scalar_tac
      have hadd := strict_add_spec U hU _ s e.outcome h hwe hlen
      step with hadd as ⟨s', hs'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.take_succ_eq_append_getElem hi']
      simp only [outcomesOf, List.map_append, List.map_cons, List.map_nil]
      rw [← hre, outcomeAt_eq (e := e) (by rw [List.getElem?_eq_getElem hl, he])]
      exact hs'
    · have : i.val = rs.val.length := by scalar_tac
      simpa [this] using h
  · exact ⟨by simp, by simpa [outcomesOf] using hs0⟩

/-! ## Junctions -/

/-- The state of a junction after its operands so far. -/
structure Junctions (U : Universe) (β : Bool) (os : List Out) (j : evaluation.analyses.Junction) :
    Prop where
  absorbed : j.absorbed = true ↔ ∃ o ∈ os, o.Absorbs β
  runs : RunState U os j.runs.val
  veto : j.veto = (os.filterMap Out.veto?).head?

theorem junction_add_spec (U : Universe) (hU : U.card ≤ Usize.max) (β : Bool)
    (os : List Out) (j : evaluation.analyses.Junction) (o : Outcome) (h : Junctions U β os j)
    (ho : Wf U o) (hl : os.length < Usize.max) :
    evaluation.analyses.junction_add j β o ⦃ r => Junctions U β (os ++ [out o]) r ⦄ := by
  unfold evaluation.analyses.junction_add
  cases o with
  | Value v =>
    simp only
    step as ⟨ab, hab⟩
    have key : ∀ b : Bool, (b = true ↔ j.absorbed = true ∨ ab = true) →
        Junctions U β (os ++ [out (.Value v)]) { j with absorbed := b } := by
      intro b hb
      refine ⟨?_, ?_, ?_⟩
      · simp only [hb, h.absorbed, hab, List.mem_append, List.mem_singleton, or_and_right, exists_or,
          exists_eq_left, Out.Absorbs]
      · exact h.runs.keep (by simp [out, Out.IsWaiting])
      · simpa [out, Out.veto?] using h.veto
    split_ifs with hj
    · simp only [spec_ok]
      exact key _ (by simp [hj])
    · simp only [spec_ok]
      exact key _ (by simp [hj])
  | Veto m =>
    simp only
    step as ⟨f, hf⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h.absorbed, or_and_right, exists_or, out, Out.Absorbs]
    · exact h.runs.keep (by simp [out, Out.IsWaiting])
    · rw [hf, h.veto, List.filterMap_append,
        show [out (.Veto m)].filterMap Out.veto? = [m] by simp [out, Out.veto?], head_append]
  | Waits ns =>
    simp only
    have hB : Bounded U (alloc.vec.Vec.deref ns).val := by simpa using (ho ns rfl).1
    have hlr : j.runs.length < Usize.max := by
      have := h.runs.length
      simp only [alloc.vec.Vec.length]
      omega
    have hws := with_set_spec U hU j.runs _ h.runs.ok hB hlr
    step with hws as ⟨r, hr, hne, hrl, hm⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h.absorbed, or_and_right, exists_or, out, Out.Absorbs]
    · exact h.runs.more hr hne hrl (by simpa using hm)
    · simpa [out, Out.veto?, List.filterMap_cons] using h.veto

theorem junction_start_spec (U : Universe) (β : Bool) :
    evaluation.analyses.junction ⦃ j => Junctions U β [] j ⦄ := by
  unfold evaluation.analyses.junction
  simp only [spec_ok]
  exact ⟨by simp, by simpa using RunState.nil U, by simp⟩

theorem junction_all_spec (U : Universe) (hU : U.card ≤ Usize.max) (β : Bool) (es : Slice Entry)
    (rs : Slice Usize) (hr : InRange es.val rs.val) (hw : ∀ e ∈ es.val, Wf U e.outcome) :
    evaluation.analyses.junction_all β es rs ⦃ j => Junctions U β (outsOf es.val rs.val) j ⦄ := by
  unfold evaluation.analyses.junction_all
  have hs := junction_start_spec U β
  step with hs as ⟨j0, hj0⟩
  unfold evaluation.analyses.junction_all_loop
  apply loop.spec_decr_nat
    (measure := fun (q : evaluation.analyses.Junction × Usize) => rs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rs.val.length ∧
      Junctions U β (outsOf es.val (rs.val.take q.2.val)) q.1)
  · rintro ⟨j, i⟩ ⟨hi, h⟩
    unfold evaluation.analyses.junction_all_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < rs.val.length := by scalar_tac
      step as ⟨r, hre⟩
      have hm : r ∈ rs.val := hre ▸ List.getElem_mem hi'
      have hl := hr r hm
      step as ⟨e, he⟩
      have hwe : Wf U e.outcome := he ▸ hw _ (List.getElem_mem hl)
      have hlen : (outsOf es.val (rs.val.take i.val)).length < Usize.max := by
        simp only [outsOf, List.length_map, List.length_take]
        scalar_tac
      have hadd := junction_add_spec U hU β _ j e.outcome h hwe hlen
      step with hadd as ⟨s', hs'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.take_succ_eq_append_getElem hi']
      simp only [outsOf, List.map_append, List.map_cons, List.map_nil]
      rw [← hre, outAt_eq (e := e) (by rw [List.getElem?_eq_getElem hl, he])]
      exact hs'
    · have : i.val = rs.val.length := by scalar_tac
      simpa [this] using h
  · exact ⟨by simp, by simpa [outsOf] using hj0⟩

theorem wf_waits {U : Universe} {o : Outcome} (h : Wf U o) {N : Needs} (ho : out o = .waits N) :
    N.Nonempty := by
  cases o with
  | Value v => simp [out] at ho
  | Veto m => simp [out] at ho
  | Waits ns =>
    simp only [out, Out.waits.injEq] at ho
    exact ho ▸ needs_nonempty (h ns rfl).2

/-- What the entries that are read wait for is not empty. -/
theorem outsOf_waits {U : Universe} {es : List Entry} {rs : List Usize} (hr : InRange es rs)
    (hw : ∀ e ∈ es, Wf U e.outcome) : ∀ N, .waits N ∈ outsOf es rs → N.Nonempty := by
  intro N hN
  simp only [outsOf, List.mem_map] at hN
  obtain ⟨r, hm, hN⟩ := hN
  have hl := hr r hm
  rw [outAt_eq (List.getElem?_eq_getElem hl)] at hN
  exact wf_waits (hw _ (List.getElem_mem hl)) hN

theorem junction_of_spec (U : Universe) (hU : U.card ≤ Usize.max) (β : Bool)
    (es : Slice Entry) (rs : Slice Usize) (hr : InRange es.val rs.val)
    (hw : ∀ e ∈ es.val, Wf U e.outcome) :
    evaluation.analyses.junction_of β es rs ⦃ o => Wf U o ∧ IsBoolean o ∧
      out o = Specification.junction β (outsOf es.val rs.val) ⦄ := by
  classical
  unfold evaluation.analyses.junction_of
  have hall := junction_all_spec U hU β es rs hr hw
  step with hall as ⟨j, hj⟩
  have hwait := outsOf_waits hr hw
  unfold Specification.junction
  by_cases h1 : j.absorbed = true
  · rw [ite_eq_left h1, ite_eq_left (hj.absorbed.mp h1)]
    simp [evaluation.outcomes.boolean, Wf, IsBoolean, out, val, item]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hj.absorbed.mpr h)]
    step as ⟨b, hb⟩
    have hbe : b = true ↔ j.runs.val = [] := by rw [hb]; simp
    by_cases h2 : b = true
    · rw [ite_eq_left h2, ite_eq_right (hj.runs.empty.mp (hbe.mp h2)), ← hj.veto]
      unfold evaluation.analyses.junction_outcome evaluation.outcomes.boolean
      cases j.veto <;> simp [Wf, IsBoolean, out, val, item]
    · have hne : j.runs.val ≠ [] := fun h => h2 (hbe.mpr h)
      have hwaits : ∃ o ∈ outsOf es.val rs.val, o.IsWaiting := by
        by_contra hc
        exact hne (hj.runs.empty.mpr hc)
      rw [ite_eq_right h2, ite_eq_left hwaits]
      have hset := set_of_out hU hj.runs hne hwait
      step with hset as ⟨v, hv, hvn⟩
      exact ⟨hv, by simp [IsBoolean], by rw [out, hvn]⟩

theorem probe_spec (U : Universe) (o : Outcome) (ho : Wf U o) :
    evaluation.analyses.probe o ⦃ r => Wf U r ∧ IsBoolean r ∧
      out r = Specification.probe (out o) ⦄ := by
  unfold evaluation.analyses.probe evaluation.outcomes.boolean
  cases o with
  | Value v => simp [Wf, IsBoolean, out, val, item, Specification.probe]
  | Veto m => simp [Wf, IsBoolean, out, val, item, Specification.probe]
  | Waits ns => simpa [needs_clone, IsBoolean, out, Specification.probe] using ho

/-! ## Predicates -/

open Classical in
/-- The check of a predicate (7.8). -/
noncomputable def checkA (refused : Outcome) (o : Outcome) : Outcome :=
  if out o = .value (.boolean false) then refused else o

theorem checkA_out (refused : Outcome) (o : Outcome) :
    out (checkA refused o) = check (out refused) (out o) := by
  unfold checkA check
  split_ifs <;> rfl

theorem checkA_wf {U : Universe} {refused : Outcome} {o : Outcome} (hr : Wf U refused)
    (ho : Wf U o) : Wf U (checkA refused o) := by
  unfold checkA
  split_ifs
  · exact hr
  · exact ho

@[step]
theorem checked_spec (o : Outcome) (refused : Outcome) :
    evaluation.analyses.check o refused ⦃ x => x = checkA refused o ⦄ := by
  unfold evaluation.analyses.check checkA
  step as ⟨b, hb⟩
  by_cases h : b = true
  · rw [ite_eq_left h, ite_eq_left (hb.mp h)]
    simp
  · rw [ite_eq_right h, ite_eq_right (fun hx => h (hb.mpr hx))]
    step as ⟨x, hx⟩
    exact hx

/-- The set of one need. -/
noncomputable def needsOne (n : Need) : alloc.vec.Vec Need :=
  alloc.vec.Vec.from [n] (by scalar_tac)

/-- A predicate that is false (7.8). -/
noncomputable def refusalA (place : Place) (provided : Bool) (message : Usize) : Outcome :=
  if provided then .Waits (needsOne ⟨place, .Refused message⟩) else .Veto (.Program message)

theorem refusalA_out (place : Place) (provided : Bool) (message : Usize) :
    out (refusalA place provided message) = Specification.refusal place provided message := by
  cases provided
  · rfl
  · simp only [refusalA, Specification.refusal, ite_true, out, Out.waits.injEq]
    ext x
    simp [needs, needsOne, alloc.vec.Vec.from_val]

theorem refusalA_wf {U : Universe} {place : Place} {provided : Bool} {message : Usize}
    (h : provided = true → (⟨place, .Refused message⟩ : Need) ∈ U) :
    Wf U (refusalA place provided message) := by
  cases provided
  · exact wf_veto _ _
  · intro ns he
    simp only [refusalA, ite_true, Outcome.Waits.injEq] at he
    subst he
    exact ⟨by rw [needsOne, alloc.vec.Vec.from_val]; exact Bounded.one (h rfl), by simp [needsOne, alloc.vec.Vec.from_val]⟩

@[step]
theorem refusal_spec (place : Place) (provided : Bool) (message : Usize) :
    evaluation.analyses.refusal place provided message ⦃ r => r = refusalA place provided message ⦄ := by
  unfold evaluation.analyses.refusal refusalA evaluation.outcomes.waits
  cases provided
  · simp
  · simp only [ite_true]
    step as ⟨v, hv⟩
    simp only [Outcome.Waits.injEq]
    exact alloc.vec.Vec.ext _ _ (by rw [hv, needsOne, alloc.vec.Vec.from_val])

/-- The checks of the predicates that are read. -/
noncomputable def checksOf (entries : List Entry) (reads : List Usize)
    (predicates : List ir.program.Predicate) (place : Place) (provided : Bool) : List Outcome :=
  (outcomesOf entries reads).zipWith
    (fun o (c : ir.program.Predicate) => checkA (refusalA place provided c.message) o) predicates

theorem check_all_spec (U : Universe) (hU : U.card ≤ Usize.max) (es : Slice Entry)
    (rs : Slice Usize) (cs : Slice ir.program.Predicate) (place : Place) (provided : Bool)
    (hl : rs.val.length ≤ cs.val.length)
    (hr : InRange es.val rs.val) (hw : ∀ e ∈ es.val, Wf U e.outcome)
    (hc : provided = true → ∀ c ∈ cs.val, (⟨place, .Refused c.message⟩ : Need) ∈ U) :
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
    split_ifs with hcc
    · have hi' : i.val < rs.val.length := by scalar_tac
      have hic : i.val < cs.val.length := by omega
      step as ⟨c, hce⟩
      step as ⟨refused, hrefused⟩
      step as ⟨r, hre⟩
      have hm : r ∈ rs.val := hre ▸ List.getElem_mem hi'
      have hlr := hr r hm
      step as ⟨e, he⟩
      step as ⟨a, ha⟩
      have hwe : Wf U a := by
        rw [ha, hrefused]
        exact checkA_wf (refusalA_wf fun hp => hc hp c (hce ▸ List.getElem_mem hic))
          (he ▸ hw _ (List.getElem_mem hlr))
      have hlen : (checksOf es.val (rs.val.take i.val) (cs.val.take i.val) place provided).length
          < Usize.max := by
        simp only [checksOf, List.length_zipWith, outcomesOf, List.length_map, List.length_take]
        scalar_tac
      have hadd := strict_add_spec U hU _ s a h hwe hlen
      step with hadd as ⟨s', hs'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hlz : (outcomesOf es.val (rs.val.take i.val)).length = (cs.val.take i.val).length := by
        simp only [outcomesOf, List.length_map, List.length_take]; omega
      rw [hi'', List.take_succ_eq_append_getElem hi', List.take_succ_eq_append_getElem hic]
      simp only [checksOf, outcomesOf, List.map_append, List.map_cons, List.map_nil] at hlz ⊢
      rw [List.zipWith_append hlz]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left]
      rw [← hre, ← hce, outcomeAt_eq (e := e) (by rw [List.getElem?_eq_getElem hlr, he]),
        ← hrefused, ← ha]
      exact hs'
    · have : i.val = rs.val.length := by scalar_tac
      simp only [spec_ok]
      rw [this, List.take_length] at h
      have hz : checksOf es.val rs.val (cs.val.take rs.val.length) place provided =
          checksOf es.val rs.val cs.val place provided := by
        have hlen : (outcomesOf es.val rs.val).length = rs.val.length := by simp [outcomesOf]
        unfold checksOf
        conv_rhs => rw [List.zipWith_eq_zipWith_take_min, hlen, Nat.min_eq_left hl,
          ← hlen, List.take_length, hlen]
      rw [hz] at h
      exact h
  · exact ⟨by simp, by simpa [checksOf, outcomesOf] using hs0⟩

end Lemma.Proofs
