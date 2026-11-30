module
public import Proofs.TypeSound.Main5
public import Proofs.Determinism
public import Proofs.FinalIsFinal
public import Proofs.ExtendedPaths

/-! Theorem 7, stability (`CORE.md` 7.2 and 12): when a request is extended by keys of members
without a fallback, a place that has an entry in both answers keeps its value, and the final
sources of its violation stay among the sources of the new one. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## What a later outcome owes an earlier one -/

/-- The outcome `o'` keeps what `o` has to keep: a value stays, and the final sources stay. -/
def Ob (o o' : Outcome) : Prop :=
  (∀ v, o = .val v → o' = .val v) ∧ ∀ s ∈ o.sources, s.IsFinal = true → s ∈ o'.sources

theorem Ob.refl (o : Outcome) : Ob o o := ⟨fun _ h => h, fun _ h _ => h⟩

theorem Ob.val_left {v : Value} {o' : Outcome} (h : Ob (.val v) o') : o' = .val v := h.1 v rfl

theorem Ob.no_final {o : Outcome} {v : Value} (h : Ob o (.val v)) :
    ∀ s ∈ o.sources, s.IsFinal ≠ true := by
  intro s hs hf
  have := h.2 s hs hf
  simp [Outcome.sources] at this

theorem Ob.triv {o o' : Outcome} (hv : o.NoValue) (hf : ∀ s ∈ o.sources, s.IsFinal ≠ true) :
    Ob o o' := ⟨fun v h => absurd h (hv v), fun s hs h => absurd h (hf s hs)⟩

theorem Ob.novalue {o o' : Outcome} {s : Source} (h : Ob o o') (hs : s ∈ o.sources)
    (hf : s.IsFinal = true) : o'.NoValue := by
  intro v hv
  have := h.2 s hs hf
  rw [hv] at this
  simp [Outcome.sources] at this

theorem Outcome.NoValue.violation {S : List Source} {h : S ≠ []} : (Outcome.violation S h).NoValue :=
  fun _ hv => by cases hv

theorem Outcome.sources_nonempty_of_noValue {o : Outcome} (h : o.NoValue) : o.sources ≠ [] := by
  cases o with
  | val v => exact (h v rfl).elim
  | violation S hS => exact hS

/-- Every place that both memos have keeps what it owes. -/
def Memo.Rel (M M' : Memo) : Prop := ∀ π o o', M π = some o → M' π = some o' → Ob o o'

theorem Memo.Rel.val {M M' : Memo} (hR : M.Rel M') {π : Place} {v : Value} {o' : Outcome}
    (hm : M π = some (.val v)) (hm' : M' π = some o') : o' = .val v :=
  (hR π _ _ hm hm').val_left

/-! ## Outcomes with sources of one kind -/

/-- The sources of a violation are all final or all not final. -/
def Outcome.Pure (o : Outcome) : Prop :=
  (∀ s ∈ o.sources, s.IsFinal = true) ∨ ∀ s ∈ o.sources, s.IsFinal = false

def Memo.Pure (M : Memo) : Prop := ∀ π o, M π = some o → o.Pure

theorem Outcome.Pure.of_val (v : Value) : (Outcome.val v).Pure := Or.inl (by simp [Outcome.sources])

theorem Outcome.Pure.single (s : Source) (h : [s] ≠ []) : (Outcome.violation [s] h).Pure := by
  cases hs : s.IsFinal <;> simp [Outcome.Pure, Outcome.sources, hs]

theorem Ctx.raise_pure (c : Ctx) (Φ : Frame) (r : Requirement) : (c.raise Φ r).Pure :=
  Outcome.Pure.single _ _

theorem Sources.needed_pure (ss : List Source) :
    (∀ s ∈ Sources.needed ss, s.IsFinal = true) ∨ ∀ s ∈ Sources.needed ss, s.IsFinal = false := by
  unfold Sources.needed
  by_cases h : ss.any Source.IsFinal = true
  · left
    simp only [h, ↓reduceIte]
    intro s hs
    exact (List.mem_filter.mp hs).2
  · right
    simp only [h]
    intro s hs
    have : ∀ x ∈ ss, x.IsFinal = false := by
      intro x hx
      by_contra hx'
      exact h (List.any_eq_true.mpr ⟨x, hx, by simpa using hx'⟩)
    exact this s hs

theorem Sources.mayYet_pure (ss : List Source) :
    (∀ s ∈ Sources.mayYet ss, s.IsFinal = true) ∨ ∀ s ∈ Sources.mayYet ss, s.IsFinal = false := by
  unfold Sources.mayYet
  by_cases h : ss.any (fun s => !s.IsFinal) = true
  · right
    simp only [h, ↓reduceIte]
    intro s hs
    simpa using (List.mem_filter.mp hs).2
  · left
    simp only [h]
    intro s hs
    by_contra hx'
    exact h (List.any_eq_true.mpr ⟨s, hs, by simpa using hx'⟩)

theorem Outcome.pure_of_violationOf {S : List Source} {o : Outcome} (ho : violationOf S = some o)
    (h : (∀ s ∈ S, s.IsFinal = true) ∨ ∀ s ∈ S, s.IsFinal = false) : o.Pure := by
  obtain ⟨hs, _⟩ := violationOf_sources ho
  unfold Outcome.Pure
  rw [hs]
  exact h

theorem Outcome.needed_pure {os : List Outcome} {o : Outcome} (h : Outcome.needed os = some o) :
    o.Pure := Outcome.pure_of_violationOf h (Sources.needed_pure _)

theorem Outcome.mayYet_pure {os : List Outcome} {o : Outcome} (h : Outcome.mayYet os = some o) :
    o.Pure := Outcome.pure_of_violationOf h (Sources.mayYet_pure _)

/-- A function of values gives pure outcomes. -/
def PureF (f : List Value → Option Outcome) : Prop := ∀ vs o, f vs = some o → o.Pure

theorem strict_pure {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hf : PureF f) (h : strict os f = some o) : o.Pure := by
  unfold strict at h
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall, ↓reduceIte] at h
    obtain ⟨vs, _, hvs⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs o hvs
  · simp only [hall] at h
    exact Outcome.needed_pure h

theorem strictNoValue_pure {os : List Outcome} {o : Outcome} (h : strictNoValue os = some o) :
    o.Pure := Outcome.needed_pure h

theorem junction_pure {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    o.Pure := by
  unfold junction at h
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact Outcome.Pure.of_val _
  · simp only [h1] at h
    by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact Outcome.Pure.of_val _
    · simp only [h2] at h
      exact Outcome.mayYet_pure h

theorem pureF_val (g : List Value → Value) : PureF (fun vs => some (.val (g vs))) := by
  intro vs o h
  cases h
  exact Outcome.Pure.of_val _

theorem pureF_raise (c : Ctx) (Φ : Frame) (g : List Value → Requirement) :
    PureF (fun vs => some (c.raise Φ (g vs))) := by
  intro vs o h
  cases h
  exact c.raise_pure _ _

theorem Source.isFinal_of_ne {s : Source} (h : s.requirement ≠ .present) : s.IsFinal = true := by
  unfold Source.IsFinal
  cases hr : s.requirement with
  | present => exact (h hr).elim
  | _ => rfl

theorem Ctx.raiseAll_pure (c : Ctx) (Φ : Frame) (rs : List Requirement) {o : Outcome}
    (hr : ∀ r ∈ rs, r ≠ .present) (h : c.raiseAll Φ rs = some o) : o.Pure := by
  unfold Ctx.raiseAll at h
  refine Outcome.pure_of_violationOf h (Or.inl ?_)
  intro s hs
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp (Sources.mem_dedup.mp hs)
  exact Source.isFinal_of_ne (hr r hr')

/-! ## The functions of values give pure outcomes -/

theorem pureF_primOut (c : Ctx) (Φ : Frame) (op : Op) : PureF (primOut c Φ op) := by
  intro vs o h
  unfold primOut at h
  obtain ⟨r, _, hr⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v => subst hr; exact Outcome.Pure.of_val _
  | error cause => subst hr; exact c.raise_pure _ _

theorem pureF_rangeOut : PureF rangeOut := by
  intro vs o h
  unfold rangeOut at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact Outcome.Pure.of_val _
  · simp at h

theorem pureF_endOut (upper : Bool) : PureF (endOut upper) := by
  intro vs o h
  unfold endOut at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact Outcome.Pure.of_val _
  · simp at h

theorem pureF_memberOut : PureF memberOut := by
  intro vs o h
  unfold memberOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact Outcome.Pure.of_val _
    · simp at h
  · simp at h

theorem pureF_appendOut : PureF appendOut := by
  intro vs o h
  unfold appendOut at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact Outcome.Pure.of_val _
  · simp at h

theorem foldOut_pure (c : Ctx) (Φ : Frame) (op : Op) :
    ∀ (vs : List Value) (acc : Value) (o : Outcome), foldOut c Φ op acc vs = some o → o.Pure
  | [], acc, o, h => by
    simp only [foldOut, Option.some.injEq] at h; subst h; exact Outcome.Pure.of_val _
  | v :: vs, acc, o, h => by
    unfold foldOut at h
    cases hm : op.apply c.δ [acc, v] with
    | none => simp [hm] at h
    | some r =>
      cases r with
      | ok r' => simp only [hm] at h; exact foldOut_pure c Φ op vs r' o h
      | error cause =>
        simp only [hm, Option.some.injEq] at h; subst h; exact c.raise_pure _ _

theorem pureF_sumOut (c : Ctx) (Φ : Frame) (ty : Elem) : PureF (sumOut c Φ ty) := by
  intro vs o h
  unfold sumOut at h
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp h
  exact foldOut_pure c Φ _ vs z o hz

theorem pureF_productOut (c : Ctx) (Φ : Frame) : PureF (productOut c Φ) := by
  intro vs o h
  cases vs with
  | nil =>
    simp only [productOut, Option.some.injEq] at h; subst h; exact c.raise_pure _ _
  | cons v vs => exact foldOut_pure c Φ _ vs v o h

theorem pureF_topOut (c : Ctx) (Φ : Frame) : PureF (topOut c Φ) := by
  intro vs o h
  unfold topOut at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts, -, h⟩ := h
    split at h
    · subst h; exact Outcome.Pure.of_val _
    · subst h; exact c.raise_pure _ _
  · simp at h

theorem pureF_keyedOut (c : Ctx) (Φ : Frame) (index : Bool) : PureF (keyedOut c Φ index) := by
  intro vs o h
  unfold keyedOut at h
  obtain ⟨rows, _, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ (index = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at hr
    refine c.raiseAll_pure Φ _ ?_ hr
    intro r hr'
    simp only [List.mem_append, List.mem_map] at hr'
    rcases hr' with ⟨x, _, rfl⟩ | hr'
    · simp
    · split at hr'
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr'; simp
      · simp at hr'
  · simp only [h1, ↓reduceIte] at hr
    split at hr
    · cases index <;> simp only [Option.some.injEq] at hr <;> subst hr <;>
        exact Outcome.Pure.of_val _
    · simp only [Option.some.injEq] at hr; subst hr; exact Outcome.Pure.of_val _

theorem pureF_lookupOut (c : Ctx) (Φ : Frame) : PureF (lookupOut c Φ) := by
  intro vs o h
  unfold lookupOut at h
  split at h
  · obtain ⟨ks, _, hk⟩ := Option.map_eq_some_iff.mp h
    subst hk
    split
    · exact Outcome.Pure.of_val _
    · exact c.raise_pure _ _
  · simp at h

theorem pureF_unitOut (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (exps : List Int)
    (dim : Dimension) : PureF (unitOut c Φ names exps dim) := by
  intro vs o h
  unfold unitOut at h
  obtain ⟨qs, _, hq⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
  cases hp : unitProduct 1 (qs.zip exps) with
  | ok p => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact Outcome.Pure.of_val _
  | error cause => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact c.raise_pure _ _

theorem pureF_suppliedOut (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (n : ℚ)
    (exps : List Int) (dim : Dimension) : PureF (suppliedOut c Φ names n exps dim) := by
  intro vs o h
  unfold suppliedOut at h
  obtain ⟨qs, _, hq⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
  cases hp : suppliedProduct n (qs.zip exps) with
  | ok p => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact Outcome.Pure.of_val _
  | error cause => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact c.raise_pure _ _

theorem sizeOut_pure {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome} (hP : oe.Pure)
    (h : sizeOut c Φ m u oe = some o) : o.Pure := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; exact hP
  | val v =>
    simp only [sizeOut] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact c.raise_pure _ _
      · simp only [Option.some.injEq] at h; subst h; exact Outcome.Pure.of_val _
    · simp at h

/-! ## Every outcome of an answer is pure -/

theorem Forces.pure {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome} (hP : M.Pure)
    (h : Forces M t rs o) : o.Pure := by
  cases h with
  | ready => exact Outcome.Pure.of_val _
  | pending hm => exact hP _ _ hm

theorem Chooses.pure {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (hP : M.Pure) (h : Chooses M Φ bs d rs o) : o.Pure := by
  induction h with
  | default hm => exact hP _ _ hm
  | isTrue hc hb => exact hP _ _ hb
  | isFalse hc hr ih => exact ih
  | other hc hn => exact hP _ _ hc

theorem Finds.pure {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk}
    {rs : List Place} {o : Outcome} (hP : M.Pure) (h : Finds c M op Φ cond k ts rs o) : o.Pure := by
  induction h with
  | nil => exact c.raise_pure _ _
  | isTrue hc hf => exact hf.pure hP
  | isFalse hc hr ih => exact ih
  | other hc hn => exact hP _ _ hc

mutual

theorem ReadsSup.pure {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    o.Pure := by
  cases h with
  | wrong hn => exact c.raise_pure _ _
  | bool => exact Outcome.Pure.of_val _
  | num hf => exact Outcome.Pure.of_val _
  | text hs => exact Outcome.Pure.of_val _
  | amount hs hj hg ho => exact strict_pure (fun vs o h => pureF_suppliedOut _ _ _ _ _ _ _ o h) ho
  | ratio hs ho =>
    obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
    have hp := pureF_primOut c Φ .mul _ r hr
    cases r with
    | val v => cases v <;> (subst hro; exact Outcome.Pure.of_val _)
    | violation S hS => subst hro; exact hp
  | range hs ha hb ho => exact strict_pure pureF_rangeOut ho
  | list hs hi ho => exact strict_pure (pureF_val _) ho
  | rowsInst hS => exact Outcome.Pure.of_val _
  | rowsRow => exact Outcome.Pure.of_val _

end

theorem Step.pure {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hP : M.Pure) (h : Step c M π rs o) : o.Pure := by
  cases h with
  | boolean => exact Outcome.Pure.of_val _
  | number => exact Outcome.Pure.of_val _
  | text => exact Outcome.Pure.of_val _
  | self => exact Outcome.Pure.of_val _
  | apply => exact Outcome.Pure.of_val _
  | list => exact Outcome.Pure.of_val _
  | name hD hm hh => exact hP _ _ hh
  | binder ht hf => exact hf.pure hP
  | project he hD hm hh => exact hP _ _ hh
  | projectNone he hn => exact hP _ _ he
  | givenBound hb hf => exact hf.pure hP
  | givenSupplied hb hD hm hr hs => exact ReadsSup.pure hs
  | givenFallback hb hr hh => exact hP _ _ hh
  | givenPresent hb hr => exact c.raise_pure _ _
  | unit hg hs ho =>
    exact strict_pure (fun vs o h => pureF_unitOut _ _ _ _ _ _ o h) ho
  | sizeOf hΦ hD he hh ho => exact sizeOut_pure (hP _ _ hh) ho
  | prim hg ho => exact strict_pure (pureF_primOut _ _ _) ho
  | range hg ho => exact strict_pure pureF_rangeOut ho
  | lower hg ho => exact strict_pure (pureF_endOut _) ho
  | upper hg ho => exact strict_pure (pureF_endOut _) ho
  | member hg ho => exact strict_pure pureF_memberOut ho
  | and hg ho => exact junction_pure ho
  | or hg ho => exact junction_pure ho
  | choose hc => exact hc.pure hP
  | violate hg ho => exact strict_pure (pureF_raise _ _ _) ho
  | append hg ho => exact strict_pure pureF_appendOut ho
  | map hl _ => exact Outcome.Pure.of_val _
  | mapNone hl hn => exact hP _ _ hl
  | filter hl _ hg ho => exact strict_pure (pureF_val _) ho
  | filterNone hl hn => exact hP _ _ hl
  | sort hl _ hg ho => exact strict_pure (pureF_val _) ho
  | sortNone hl hn => exact hP _ _ hl
  | find hl _ hf => exact hf.pure hP
  | findNone hl hn => exact hP _ _ hl
  | any hl _ hg ho => exact junction_pure ho
  | anyNone hl hn => exact hP _ _ hl
  | all hl _ hg ho => exact junction_pure ho
  | allNone hl hn => exact hP _ _ hl
  | sum hl _ hg ho => exact strict_pure (pureF_sumOut _ _ _) ho
  | sumNone hl hn => exact hP _ _ hl
  | product hl _ hg ho => exact strict_pure (pureF_productOut _ _) ho
  | productNone hl hn => exact hP _ _ hl
  | top hg ho => exact strict_pure (pureF_topOut _ _) ho
  | first hl _ hf => exact hf.pure hP
  | firstEmpty hl _ => exact c.raise_pure _ _
  | firstNone hl hn => exact hP _ _ hl
  | last hl _ ht hf => exact hf.pure hP
  | lastEmpty hl _ => exact c.raise_pure _ _
  | lastNone hl hn => exact hP _ _ hl
  | unique hl _ hk ho => exact strict_pure (pureF_keyedOut _ _ _) ho
  | uniqueNone hl hn => exact hP _ _ hl
  | index hl _ hk ho => exact strict_pure (pureF_keyedOut _ _ _) ho
  | indexNone hl hn => exact hP _ _ hl
  | lookup hg ho => exact strict_pure (pureF_lookupOut _ _) ho

/-- The outcome of every entry of an answer is pure. -/
theorem IsAnswer.pure {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → e.outcome.Pure := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hM : (Memo.ofEntries (es.take i)).Pure := by
      intro π o h
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take h
      rw [← hao]
      exact ih k hk a hka
    exact (hA.2 i e he).pure hM

/-! ## Operators that read all their operands -/

theorem Sources.needed_subset {ss : List Source} {s : Source} (h : s ∈ Sources.needed ss) :
    s ∈ ss := by
  unfold Sources.needed at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem Outcome.isVal_false_of_source {x : Outcome} {s : Source} (h : s ∈ x.sources) :
    x.IsVal = false := by
  cases x with
  | val v => simp [Outcome.sources] at h
  | violation S hS => rfl

theorem Outcome.eq_val_of_isVal {x : Outcome} (h : x.IsVal = true) : ∃ v, x = .val v := by
  cases x with
  | val v => exact ⟨v, rfl⟩
  | violation S hS => simp [Outcome.IsVal] at h

theorem Outcome.eq_val_of_isBool {x : Outcome} {b : Bool} (h : x.IsBool b = true) :
    ∃ v, x = .val v := by
  cases x with
  | val v => exact ⟨v, rfl⟩
  | violation S hS => simp [Outcome.IsBool] at h

/-- The outcomes of the operands of `os'` keep what the outcomes of the operands `os` have: every
value stays, and every final source of an operand is a source of some operand. -/
def Dom (os os' : List Outcome) : Prop :=
  (os.all Outcome.IsVal = true → os' = os) ∧
  ∀ x ∈ os, ∀ s ∈ x.sources, s.IsFinal = true → ∃ x' ∈ os', s ∈ x'.sources

theorem Dom.of_forall₂ {os os' : List Outcome} (h : List.Forall₂ Ob os os') : Dom os os' := by
  constructor
  · intro hall
    induction h with
    | nil => rfl
    | @cons a b l l' hab hr ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isVal hall.1
      rw [hab.val_left, ih hall.2]
  · intro x hx s hs hf
    induction h with
    | nil => simp at hx
    | @cons a b l l' hab hr ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self .., hab.2 s hs hf⟩
      · obtain ⟨x', hx', hx''⟩ := ih hx
        exact ⟨x', List.mem_cons_of_mem _ hx', hx''⟩

theorem strict_ob {os os' : List Outcome} {f f' : List Value → Option Outcome} {o o' : Outcome}
    (hD : Dom os os') (h : strict os f = some o) (h' : strict os' f' = some o')
    (hf : ∀ vs, f' vs = f vs) : Ob o o' := by
  by_cases hall : os.all Outcome.IsVal = true
  · have h1 := hD.1 hall
    subst h1
    have h2 : f' = f := funext hf
    subst h2
    rw [h] at h'
    cases h'
    exact Ob.refl _
  · have ho : Outcome.needed os = some o := by
      unfold strict at h
      simpa [hall] using h
    obtain ⟨hso, hne⟩ := violationOf_sources ho
    refine ⟨fun v hv => ?_, fun s hs hfin => ?_⟩
    · subst hv
      simp [Outcome.sources] at hso
      exact (hne hso).elim
    · have hs' : s ∈ Sources.needed (Sources.dedup (os.flatMap Outcome.sources)) := by
        rw [← hso]; exact hs
      have hm := Sources.mem_dedup.mp (Sources.needed_subset hs')
      obtain ⟨x, hx, hsx⟩ := List.mem_flatMap.mp hm
      obtain ⟨x', hx', hsx'⟩ := hD.2 x hx s hsx hfin
      have hall' : ¬ os'.all Outcome.IsVal = true := by
        intro hh
        have := List.all_eq_true.mp hh x' hx'
        rw [Outcome.isVal_false_of_source hsx'] at this
        simp at this
      have ho' : Outcome.needed os' = some o' := by
        unfold strict at h'
        simpa [hall'] using h'
      exact Outcome.needed_final ⟨x', hx', hsx'⟩ hfin ho'

theorem Gets.ob {M M' : Memo} (hR : M.Rel M') {ps : List Place} {os os' : List Outcome}
    (h : Gets M ps os) (h' : Gets M' ps os') : List.Forall₂ Ob os os' := by
  induction h generalizing os' with
  | nil => cases h' with | nil => exact List.Forall₂.nil
  | cons hm hr ih =>
    cases h' with
    | cons hm' hr' => exact List.Forall₂.cons (hR _ _ _ hm hm') (ih hr')

theorem Forces.ob {M M' : Memo} (hR : M.Rel M') {t : Thunk} {rs rs' : List Place}
    {o o' : Outcome} (h : Forces M t rs o) (h' : Forces M' t rs' o') : Ob o o' := by
  cases h with
  | ready => cases h' with | ready => exact Ob.refl _
  | pending hm => cases h' with | pending hm' => exact hR _ _ _ hm hm'

/-! ## Junctions -/

theorem GetJunction.pure {M : Memo} (hP : M.Pure) {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) : ∀ y ∈ os, y.Pure := by
  induction h with
  | nil => simp
  | hit hm hd => intro y hy; simp at hy; subst hy; exact hP _ _ hm
  | next hm hd hr ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hP _ _ hm
    · exact ih y hy

theorem GetJunction.shape {M M' : Memo} (hR : M.Rel M') {b : Bool} {ps rs rs' : List Place}
    {os os' : List Outcome} (h : GetJunction M b ps rs os) (h' : GetJunction M' b ps rs' os') :
    List.Forall₂ Ob os os' ∨
      ∃ (pre : List Outcome) (a : Outcome), os' = pre ++ [a] ∧ a.IsBool b = true ∧
        ∃ x ∈ os, x.IsVal = false ∧ ∀ s ∈ x.sources, s.IsFinal ≠ true := by
  induction h generalizing rs' os' with
  | nil => cases h' with | nil => exact Or.inl List.Forall₂.nil
  | @hit π ps o0 hm hd =>
    obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isBool hd
    cases h' with
    | @hit _ _ o0' hm' hd' =>
      have := (hR _ _ _ hm hm').val_left
      subst this
      exact Or.inl (List.Forall₂.cons (Ob.refl _) List.Forall₂.nil)
    | @next _ _ _ o0' _ hm' hd' hr' =>
      have := (hR _ _ _ hm hm').val_left
      subst this
      rw [hd] at hd'
      cases hd'
  | @next π ps rs0 o0 os0 hm hd hr ih =>
    cases h' with
    | @hit _ _ o0' hm' hd' =>
      obtain ⟨v', rfl⟩ := Outcome.eq_val_of_isBool hd'
      have hob := hR _ _ _ hm hm'
      refine Or.inr ⟨[], .val v', rfl, hd', o0, List.mem_cons_self .., ?_, hob.no_final⟩
      cases o0 with
      | val w =>
        have := hob.val_left
        cases this
        rw [hd] at hd'
        cases hd'
      | violation S hS => rfl
    | @next _ _ _ o0' _ hm' hd' hr' =>
      rcases ih hr' with h1 | ⟨pre, a, e1, e2, x, hx, hx2, hx3⟩
      · exact Or.inl (List.Forall₂.cons (hR _ _ _ hm hm') h1)
      · exact Or.inr ⟨o0' :: pre, a, by simp [e1], e2, x, List.mem_cons_of_mem _ hx, hx2, hx3⟩

theorem Sources.mayYet_subset {ss : List Source} {s : Source} (h : s ∈ Sources.mayYet ss) :
    s ∈ ss := by
  unfold Sources.mayYet at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem Sources.mayYet_nonfinal {ss : List Source} {t s : Source} (ht : t ∈ ss)
    (htf : t.IsFinal = false) (hs : s ∈ Sources.mayYet ss) : s.IsFinal = false := by
  unfold Sources.mayYet at hs
  have hany : ss.any (fun s => !s.IsFinal) = true :=
    List.any_eq_true.mpr ⟨t, ht, by simp [htf]⟩
  simp only [hany, ↓reduceIte] at hs
  simpa using (List.mem_filter.mp hs).2

theorem Sources.mayYet_all {ss : List Source} {s : Source} (hall : ∀ t ∈ ss, t.IsFinal = true)
    (hs : s ∈ ss) : s ∈ Sources.mayYet ss := by
  unfold Sources.mayYet
  have hany : ¬ ss.any (fun s => !s.IsFinal) = true := by
    intro hh
    obtain ⟨t, ht, htf⟩ := List.any_eq_true.mp hh
    rw [hall t ht] at htf
    simp at htf
  simpa [hany] using hs

theorem Forall₂.exists_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : ∀ x ∈ as, ∃ y ∈ bs, R x y := by
  induction h with
  | nil => simp
  | cons hab hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem Forall₂.exists_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : ∀ y ∈ bs, ∃ x ∈ as, R x y := by
  induction h with
  | nil => simp
  | cons hab hr ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem junction_cases {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    (o = .val (.bool b) ∧ os.any (Outcome.IsBool b) = true) ∨
    (o = .val (.bool (!b)) ∧ ¬ os.any (Outcome.IsBool b) = true ∧ os.all Outcome.IsVal = true) ∨
    (Outcome.mayYet os = some o ∧ ¬ os.any (Outcome.IsBool b) = true ∧
      ¬ os.all Outcome.IsVal = true) := by
  unfold junction at h
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨h.symm, h1⟩
  · simp only [h1] at h
    by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨h.symm, h1, h2⟩)
    · simp only [h2] at h
      exact Or.inr (Or.inr ⟨h, h1, h2⟩)

theorem mayYet_sources {os : List Outcome} {o : Outcome} (h : Outcome.mayYet os = some o) :
    o.sources = Sources.mayYet (Sources.dedup (os.flatMap Outcome.sources)) ∧
      Sources.mayYet (Sources.dedup (os.flatMap Outcome.sources)) ≠ [] := by
  unfold Outcome.mayYet at h
  exact violationOf_sources h

theorem junction_ob {M M' : Memo} (hR : M.Rel M') (hP : M'.Pure) {b : Bool} {ps rs rs' : List Place}
    {os os' : List Outcome} {o o' : Outcome} (h : GetJunction M b ps rs os)
    (h' : GetJunction M' b ps rs' os') (ho : junction b os = some o)
    (ho' : junction b os' = some o') : Ob o o' := by
  have hpure := h'.pure hP
  rcases h.shape hR h' with hA | ⟨pre, a, e1, e2, x, hx, hxv, hxf⟩
  · rcases junction_cases ho with ⟨rfl, hany⟩ | ⟨rfl, hany, hall⟩ | ⟨hmy, hany, hall⟩
    · have hany' : os'.any (Outcome.IsBool b) = true := by
        obtain ⟨x, hx, hxb⟩ := List.any_eq_true.mp hany
        obtain ⟨y, hy, hxy⟩ := Forall₂.exists_left hA x hx
        obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isBool hxb
        have := hxy.val_left
        subst this
        exact List.any_eq_true.mpr ⟨_, hy, hxb⟩
      rcases junction_cases ho' with ⟨rfl, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
      · exact Ob.refl _
      · exact (h2 hany').elim
      · exact (h2 hany').elim
    · have := (Dom.of_forall₂ hA).1 hall
      subst this
      rw [ho] at ho'
      cases ho'
      exact Ob.refl _
    · obtain ⟨hso, hne⟩ := mayYet_sources hmy
      refine ⟨fun v hv => ?_, fun s hs hfin => ?_⟩
      · subst hv
        simp [Outcome.sources] at hso
        exact (hne hso).elim
      · have hD : ∀ t ∈ Sources.dedup (os.flatMap Outcome.sources), t.IsFinal = true := by
          intro t ht
          by_contra hcon
          have htf : t.IsFinal = false := by simpa using hcon
          have hs' : s ∈ Sources.mayYet (Sources.dedup (os.flatMap Outcome.sources)) := by
            rw [← hso]; exact hs
          have := Sources.mayYet_nonfinal ht htf hs'
          rw [hfin] at this
          cases this
        have hxfin : ∀ x ∈ os, ∀ t ∈ x.sources, t.IsFinal = true := fun x hx t ht =>
          hD t (Sources.mem_dedup.mpr (List.mem_flatMap.mpr ⟨x, hx, ht⟩))
        have hs' : s ∈ Sources.mayYet (Sources.dedup (os.flatMap Outcome.sources)) := by
          rw [← hso]; exact hs
        obtain ⟨x, hx, hsx⟩ :=
          List.mem_flatMap.mp (Sources.mem_dedup.mp (Sources.mayYet_subset hs'))
        obtain ⟨y, hy, hxy⟩ := Forall₂.exists_left hA x hx
        have hsy := hxy.2 s hsx hfin
        have hnb : ¬ os'.any (Outcome.IsBool b) = true := by
          intro hh
          obtain ⟨y, hy, hyb⟩ := List.any_eq_true.mp hh
          obtain ⟨x, hx, hxy⟩ := Forall₂.exists_right hA y hy
          obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isBool hyb
          cases x with
          | val w =>
            have := hxy.val_left
            cases this
            exact hany (List.any_eq_true.mpr ⟨_, hx, hyb⟩)
          | violation S hS =>
            obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil S hS
            exact hxy.novalue (s := s0) hs0 (hxfin _ hx s0 hs0) v rfl
        have hnv : ¬ os'.all Outcome.IsVal = true := by
          intro hh
          obtain ⟨y', hy', hsy'⟩ := (Dom.of_forall₂ hA).2 x hx s hsx hfin
          have := List.all_eq_true.mp hh y' hy'
          rw [Outcome.isVal_false_of_source hsy'] at this
          simp at this
        rcases junction_cases ho' with ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨hmy', _, _⟩
        · exact (hnb h2).elim
        · exact (hnv ‹_›).elim
        · obtain ⟨hso', _⟩ := mayYet_sources hmy'
          have hD' : ∀ t ∈ Sources.dedup (os'.flatMap Outcome.sources), t.IsFinal = true := by
            intro t ht
            obtain ⟨y2, hy2, hty⟩ := List.mem_flatMap.mp (Sources.mem_dedup.mp ht)
            obtain ⟨x2, hx2, hxy2⟩ := Forall₂.exists_right hA y2 hy2
            cases x2 with
            | val w =>
              have := hxy2.val_left
              subst this
              simp [Outcome.sources] at hty
            | violation S hS =>
              obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil S hS
              have h0 := hxy2.2 s0 hs0 (hxfin _ hx2 s0 hs0)
              rcases hpure y2 hy2 with hp | hp
              · exact hp t hty
              · have := hp s0 h0
                rw [hxfin _ hx2 s0 hs0] at this
                cases this
          rw [hso']
          exact Sources.mayYet_all hD' (Sources.mem_dedup.mpr (List.mem_flatMap.mpr ⟨y, hy, hsy⟩))
  · have hany' : os'.any (Outcome.IsBool b) = true := by
      rw [e1]
      simp [List.any_append, e2]
    rcases junction_cases ho' with ⟨rfl, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · refine ⟨fun w hw => ?_, fun s hs hfin => ?_⟩
      · rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hmy, _, _⟩
        · rw [Outcome.val.injEq] at hw
          rw [hw]
        · have := List.all_eq_true.mp hall x hx
          rw [hxv] at this
          simp at this
        · obtain ⟨hso, hne⟩ := mayYet_sources hmy
          subst hw
          simp [Outcome.sources] at hso
          exact (hne hso).elim
      · rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨hmy, _, _⟩
        · simp [Outcome.sources] at hs
        · simp [Outcome.sources] at hs
        · obtain ⟨hso, _⟩ := mayYet_sources hmy
          have hxne : x.sources ≠ [] := by
            cases x with
            | val v => simp [Outcome.IsVal] at hxv
            | violation S hS => exact hS
          obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hxne
          have htf : t.IsFinal = false := by
            have := hxf t ht
            simpa using this
          have hs' : s ∈ Sources.mayYet (Sources.dedup (os.flatMap Outcome.sources)) := by
            rw [← hso]; exact hs
          have := Sources.mayYet_nonfinal
            (Sources.mem_dedup.mpr (List.mem_flatMap.mpr ⟨x, hx, ht⟩)) htf hs'
          rw [hfin] at this
          cases this
    · exact (h2 hany').elim
    · exact (h2 hany').elim

/-! ## The same request but for its values -/

theorem Shape.toWith {c : Ctx} {r : Key → Option ReqVal} {d l : Nat} {T : Ty} {rv : ReqVal}
    (h : Shape c d l T rv) : Shape (c.withReq r) d l T rv := by
  induction h with
  | boolean => exact Shape.boolean
  | number h => exact Shape.number h
  | text h hs => exact Shape.text h hs
  | amount h hf hu hd => exact Shape.amount h hf hu hd
  | ratio h => exact Shape.ratio h
  | range ha hb iha ihb => exact Shape.range iha ihb
  | list he hi ih => exact Shape.list he ih
  | rowsInst => exact Shape.rowsInst
  | rowsRow => exact Shape.rowsRow

theorem Shape.ofWith {c : Ctx} {r : Key → Option ReqVal} {d l : Nat} {T : Ty} {rv : ReqVal}
    (h : Shape (c.withReq r) d l T rv) : Shape c d l T rv := by
  induction h with
  | boolean => exact Shape.boolean
  | number h => exact Shape.number h
  | text h hs => exact Shape.text h hs
  | amount h hf hu hd => exact Shape.amount h hf hu hd
  | ratio h => exact Shape.ratio h
  | range ha hb iha ihb => exact Shape.range iha ihb
  | list he hi ih => exact Shape.list he ih
  | rowsInst => exact Shape.rowsInst
  | rowsRow => exact Shape.rowsRow

theorem Memo.Rel.noValue {M M' : Memo} (hR : M.Rel M') {π : Place} {v : Value} {o : Outcome}
    (a : M π = some (.val v)) (b : M' π = some o) (hn : o.NoValue) : False :=
  hn v (hR.val a b)

theorem Chooses.ob {M M' : Memo} (hR : M.Rel M') {Φ : Frame} {bs : List (Expr × Expr)}
    {d : Expr} {rs rs' : List Place} {o o' : Outcome} (h : Chooses M Φ bs d rs o)
    (h' : Chooses M' Φ bs d rs' o') : Ob o o' := by
  induction h generalizing rs' o' with
  | default hm => cases h' with | default hm' => exact hR _ _ _ hm hm'
  | isTrue hc hb =>
    cases h' with
    | isTrue hc' hb' => exact hR _ _ _ hb hb'
    | isFalse hc' _ => have := hR.val hc hc'; simp at this
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | isFalse hc hr ih =>
    cases h' with
    | isTrue hc' hb' => have := hR.val hc hc'; simp at this
    | isFalse hc' hr' => exact ih hr'
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | other hc hn =>
    cases h' with
    | isTrue hc' hb' => exact Ob.triv hn (hR _ _ _ hc hc').no_final
    | isFalse hc' _ => exact Ob.triv hn (hR _ _ _ hc hc').no_final
    | other hc' hn' => exact hR _ _ _ hc hc'

theorem Finds.ob {c : Ctx} {op : Expr} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M') {Φ : Frame}
    {cond : Expr} {k : Nat} {ts : List Thunk} {rs rs' : List Place} {o o' : Outcome}
    (h : Finds c M op Φ cond k ts rs o) (h' : Finds (c.withReq r') M' op Φ cond k ts rs' o') :
    Ob o o' := by
  induction h generalizing rs' o' with
  | nil => cases h' with | nil => exact Ob.refl _
  | isTrue hc hf =>
    cases h' with
    | isTrue hc' hf' => exact hf.ob hR hf'
    | isFalse hc' _ => have := hR.val hc hc'; simp at this
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | isFalse hc hr ih =>
    cases h' with
    | isTrue hc' hf' => have := hR.val hc hc'; simp at this
    | isFalse hc' hr' => exact ih hr'
    | other hc' hn => have := hR.val hc hc'; exact absurd this (hn _)
  | other hc hn =>
    cases h' with
    | isTrue hc' hf' => exact Ob.triv hn (hR _ _ _ hc hc').no_final
    | isFalse hc' _ => exact Ob.triv hn (hR _ _ _ hc hc').no_final
    | other hc' hn' => exact hR _ _ _ hc hc'

theorem Keys.dom {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    {ts : List Thunk} {rs rs' : List Place} {os os' : List Outcome} (h : Keys c M ts rs os)
    (h' : Keys (c.withReq r') M' ts rs' os') : Dom os os' := by
  induction h generalizing rs' os' with
  | nil => cases h' with | nil => exact ⟨fun _ => rfl, by simp⟩
  | @cons t rest j ps rt rr oks osr hf hp hk hr ih =>
    cases h' with
    | cons hf' hp' hk' hr' =>
      rename_i j' ps' rt' rr' oks' osr'
      have hob := hf.ob hR hf'
      have hj : j' = j := by
        have := hob.val_left
        cases this
        rfl
      subst hj
      have hps := hp.symm.trans hp'
      cases hps
      have hF := Dom.of_forall₂ (Gets.ob hR hk hk')
      have hD := ih hr'
      refine ⟨fun hall => ?_, fun x hx s hs hfin => ?_⟩
      · simp only [List.all_cons, List.all_append, Bool.and_eq_true] at hall
        simp only [hF.1 hall.2.1, hD.1 hall.2.2]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [Outcome.sources] at hs
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨x', hx', hs'⟩ := hF.2 x hx s hs hfin
            exact ⟨x', List.mem_cons_of_mem _ (List.mem_append_left _ hx'), hs'⟩
          · obtain ⟨x', hx', hs'⟩ := hD.2 x hx s hs hfin
            exact ⟨x', List.mem_cons_of_mem _ (List.mem_append_right _ hx'), hs'⟩
    | none hf' hn' hr' =>
      have hob := hf.ob hR hf'
      exact (hn' _ hob.val_left).elim
  | @none t rest o rt rr osr hf hn hr ih =>
    cases h' with
    | cons hf' hp' hk' hr' =>
      rename_i j' ps' rt' rr' oks' osr'
      have hob := hf.ob hR hf'
      have hD := ih hr'
      refine ⟨fun hall => ?_, fun x hx s hs hfin => ?_⟩
      · simp only [List.all_cons, Bool.and_eq_true] at hall
        obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isVal hall.1
        exact (hn v rfl).elim
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact (hob.no_final s hs hfin).elim
        · obtain ⟨x', hx', hs'⟩ := hD.2 x hx s hs hfin
          exact ⟨x', List.mem_cons_of_mem _ (List.mem_append_right _ hx'), hs'⟩
    | none hf' hn' hr' =>
      have hob := hf.ob hR hf'
      have hD := ih hr'
      refine ⟨fun hall => ?_, fun x hx s hs hfin => ?_⟩
      · simp only [List.all_cons, Bool.and_eq_true] at hall
        obtain ⟨v, rfl⟩ := Outcome.eq_val_of_isVal hall.1
        exact (hn v rfl).elim
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self .., hob.2 s hs hfin⟩
        · obtain ⟨x', hx', hs'⟩ := hD.2 x hx s hs hfin
          exact ⟨x', List.mem_cons_of_mem _ hx', hs'⟩

theorem Forces.eq {M M' : Memo} (hR : M.Rel M') {t : Thunk} {rs rs' : List Place} {v : Value}
    {o' : Outcome} (h : Forces M t rs (.val v)) (h' : Forces M' t rs' o') :
    rs = rs' ∧ o' = .val v := by
  cases h with
  | ready => cases h' with | ready => exact ⟨rfl, rfl⟩
  | pending hm => cases h' with | pending hm' => exact ⟨rfl, hR.val hm hm'⟩

theorem InstanceAt.eq {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    {q : Key} {i i' : Instance} {rs rs' : List Place} (h : InstanceAt c M q i rs)
    (h' : InstanceAt (c.withReq r') M' q i' rs') : i = i' ∧ rs = rs' := by
  induction h generalizing i' rs' with
  | root hq =>
    cases h' with
    | root _ => exact ⟨rfl, rfl⟩
    | app _ _ _ _ hq' => subst hq; simp at hq'
    | row _ _ _ _ _ _ _ hq' => subst hq; simp at hq'
  | app hi he hm hp hq ih =>
    cases h' with
    | root hq' => subst hq'; simp at hq
    | app hi' he' hm' hp' hq' =>
      have e1 := List.append_inj' (hq.symm.trans hq') (by simp)
      obtain ⟨hpp, hn⟩ := e1
      simp only [List.cons.injEq, and_true] at hn
      subst hpp
      obtain ⟨a, b⟩ := ih hi'
      subst a b
      cases hn
      have e2 := he.symm.trans he'
      cases e2
      have := hR.val hm hm'
      cases this
      exact ⟨rfl, rfl⟩
    | row _ _ _ _ _ _ _ hq' =>
      have := hq.symm.trans hq'
      have h2 := congrArg List.getLast? this
      simp at h2
  | row hi hD hmm hm ht hf hp hq ih =>
    cases h' with
    | root hq' => subst hq'; simp at hq
    | app _ _ _ _ hq' =>
      have := hq.symm.trans hq'
      have h2 := congrArg List.getLast? this
      simp at h2
    | row hi' hD' hmm' hm' ht' hf' hp' hq' =>
      have e1 := List.append_inj' (hq.symm.trans hq') (by simp)
      obtain ⟨hpp, hn⟩ := e1
      simp only [List.cons.injEq, Segment.position.injEq, and_true, Segment.label.injEq] at hn
      subst hpp
      obtain ⟨a, b⟩ := ih hi'
      subst a b
      obtain ⟨hl, hk⟩ := hn
      subst hl
      have hk' : _ = _ := Nat.succ.inj hk
      subst hk'
      have e2 := hD.symm.trans hD'
      cases e2
      rw [hmm] at hmm'
      cases hmm'
      have := hR.val hm hm'
      cases this
      rw [ht] at ht'
      cases ht'
      obtain ⟨x, y⟩ := hf.eq hR hf'
      cases y
      exact ⟨rfl, by rw [x]⟩

theorem InstancesAt.eq {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    {ks : List Key} {js js' : List Instance} {rs rs' : List Place} (h : InstancesAt c M ks js rs)
    (h' : InstancesAt (c.withReq r') M' ks js' rs') : js = js' ∧ rs = rs' := by
  induction h generalizing js' rs' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | cons hi _ ih =>
    cases h' with
    | cons hi' hr' =>
      obtain ⟨a, b⟩ := hi.eq hR hi'
      obtain ⟨c1, c2⟩ := ih hr'
      subst a b c1 c2
      exact ⟨rfl, rfl⟩

theorem needed_src {os : List Outcome} {o : Outcome} {s : Source}
    (h : Outcome.needed os = some o) (hs : s ∈ o.sources) : ∃ x ∈ os, s ∈ x.sources := by
  obtain ⟨hso, _⟩ := violationOf_sources h
  have hs' : s ∈ Sources.needed (Sources.dedup (os.flatMap Outcome.sources)) := by
    rw [← hso]; exact hs
  exact List.mem_flatMap.mp (Sources.mem_dedup.mp (Sources.needed_subset hs'))

theorem pathRead_nonfinal {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : ∀ s ∈ o.sources, s.IsFinal = false := by
  cases h with
  | inst _ _ => intro s hs; simp [Outcome.sources] at hs
  | missing _ _ _ _ _ _ _ _ _ =>
    intro s hs
    simp only [Ctx.raise, Outcome.sources, List.mem_singleton] at hs
    subst hs
    simp [Source.IsFinal]

theorem pathsRead_nonfinal {c : Ctx} {M : Memo} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsRead c M ks os rs) :
    ∀ x ∈ os, ∀ s ∈ x.sources, s.IsFinal = false := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact pathRead_nonfinal hp
    · exact ih x hx

theorem raise_present_ob (c : Ctx) (Φ : Frame) (o' : Outcome) : Ob (c.raise Φ .present) o' :=
  Ob.triv Outcome.NoValue.violation (by
    intro s hs
    simp only [Ctx.raise, Outcome.sources, List.mem_singleton] at hs
    subst hs
    simp [Source.IsFinal])

theorem sizeOut_ob {c : Ctx} {r' : Key → Option ReqVal} {Φ : Frame} {m u : Nat}
    {oe oe' o o' : Outcome} (hob : Ob oe oe') (h : sizeOut c Φ m u oe = some o)
    (h' : sizeOut (c.withReq r') Φ m u oe' = some o') : Ob o o' := by
  cases oe with
  | val v =>
    have hv := hob.val_left
    subst hv
    have e : sizeOut (c.withReq r') Φ m u (.val v) = sizeOut c Φ m u (.val v) := rfl
    rw [e, h] at h'
    cases h'
    exact Ob.refl _
  | violation S hS =>
    simp only [sizeOut, Option.some.injEq] at h
    subst h
    by_cases hf : ∃ s ∈ S, s.IsFinal = true
    · obtain ⟨s, hs, hfin⟩ := hf
      have hn := hob.novalue (s := s) hs hfin
      cases oe' with
      | val v => exact (hn v rfl).elim
      | violation S' hS' =>
        simp only [sizeOut, Option.some.injEq] at h'
        subst h'
        exact hob
    · refine Ob.triv Outcome.NoValue.violation ?_
      intro s hs hfin
      exact hf ⟨s, hs, hfin⟩

theorem Gets.place_out {M : Memo} {ps : List Place} {os : List Outcome} {p : Place}
    (h : Gets M ps os) (hp : p ∈ ps) : ∃ o ∈ os, M p = some o := by
  induction h with
  | nil => simp at hp
  | @cons π ps o os hm hr ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨o, List.mem_cons_self .., hm⟩
    · obtain ⟨o', ho', hm'⟩ := ih hp
      exact ⟨o', List.mem_cons_of_mem _ ho', hm'⟩

theorem sizePlaces_ob {names : List (Nat × Nat)} {os os' : List Outcome}
    (h : List.Forall₂ Ob os os') : ∀ p ∈ sizePlaces names os, p ∈ sizePlaces names os' := by
  induction h generalizing names with
  | nil => intro p hp; simp [sizePlaces] at hp
  | @cons a b l l' hab hr ih =>
    intro p hp
    cases names with
    | nil => simp [sizePlaces] at hp
    | cons nm names =>
      have hsub : ∀ q ∈ sizePlaces names l', q ∈ sizePlaces (nm :: names) (b :: l') := by
        intro q hq
        unfold sizePlaces at hq ⊢
        simp only [List.zip_cons_cons, List.filterMap_cons]
        split <;> simp_all
      cases a with
      | violation S hS =>
        have hp' : p ∈ sizePlaces names l := by
          unfold sizePlaces at hp ⊢
          simpa [List.zip_cons_cons, List.filterMap_cons] using hp
        exact hsub p (ih p hp')
      | val v =>
        have hb := hab.val_left
        subst hb
        cases v with
        | inst j =>
          unfold sizePlaces at hp ⊢
          simp only [List.zip_cons_cons, List.filterMap_cons] at hp ⊢
          rcases List.mem_cons.mp hp with hp | hp
          · simp [hp]
          · have := ih p (by unfold sizePlaces; exact hp)
            unfold sizePlaces at this
            simp [this]
        | _ =>
          have hp' : p ∈ sizePlaces names l := by
            unfold sizePlaces at hp ⊢
            simpa [List.zip_cons_cons, List.filterMap_cons] using hp
          exact hsub p (ih p hp')

theorem Dom.append_sizes {M M' : Memo} (hR : M.Rel M') {names : List (Nat × Nat)}
    {os os' osS osS' : List Outcome} (ho : List.Forall₂ Ob os os')
    (hs : Gets M (sizePlaces names os) osS) (hs' : Gets M' (sizePlaces names os') osS') :
    Dom (os ++ osS) (os' ++ osS') := by
  constructor
  · intro hall
    simp only [List.all_append, Bool.and_eq_true] at hall
    have e := (Dom.of_forall₂ ho).1 hall.1
    subst e
    have e2 := (Dom.of_forall₂ (Gets.ob hR hs hs')).1 hall.2
    subst e2
    rfl
  · intro x hx s hs0 hfin
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨x', hx', hs1⟩ := (Dom.of_forall₂ ho).2 x hx s hs0 hfin
      exact ⟨x', List.mem_append_left _ hx', hs1⟩
    · obtain ⟨p, hp, hm⟩ := FPrim.Gets.mem hs x hx
      obtain ⟨x', hx', hm'⟩ := hs'.place_out (sizePlaces_ob ho p hp)
      exact ⟨x', List.mem_append_right _ hx', (hR _ _ _ hm hm').2 s hs0 hfin⟩

theorem PathRead.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) {M M' : Memo} (hR : M.Rel M')
    {q : Key} {o o' : Outcome} {rs rs' : List Place} (h : PathRead c M q o rs)
    (h' : PathRead (c.withReq r') M' q o' rs') : Ob o o' := by
  cases h with
  | inst hi hm =>
    cases h' with
    | inst hi' _ =>
      obtain ⟨a, b⟩ := hi.eq hR hi'
      subst a
      exact Ob.refl _
    | missing _ _ _ _ _ _ hr' hq' _ =>
      obtain ⟨n, hn, -⟩ := (hm.ext hext) _ _ _ _ hq'
      rw [hr'] at hn
      cases hn
  | missing _ _ _ _ _ _ _ _ _ => exact raise_present_ob _ _ _

theorem PathsReadW.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {M M' : Memo}
    (hR : M.Rel M') {w w' : Outcome} (hw : Ob w w') {ks : List Key} {os os' : List Outcome}
    {rs rs' : List Place} (h : PathsReadW c M w ks os rs)
    (h' : PathsReadW (c.withReq r') M' w' ks os' rs') : List.Forall₂ Ob os os' := by
  induction h generalizing os' rs' with
  | nil => cases h' with | nil => exact List.Forall₂.nil
  | read hok hp _ ih =>
    cases h' with
    | read _ hp' hr' => exact List.Forall₂.cons (PathRead.ob hext hR hp hp') (ih hr')
    | wrong hw' hr' =>
      refine List.Forall₂.cons ?_ (ih hr')
      cases hp with
      | inst hi hm => exact (hw' (Or.inl (hm.ext hext))).elim
      | missing _ _ _ _ _ _ _ _ _ => exact raise_present_ob _ _ _
  | wrong hw0 _ ih =>
    cases h' with
    | read hok' hp' hr' => exact (hw0 (path_ext hext hnew hok')).elim
    | wrong _ hr' => exact List.Forall₂.cons hw (ih hr')

mutual

theorem ReadsSup.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {M M' : Memo}
    (hR : M.Rel M')
    {Φ : Frame} {i : Instance} {l : Nat} {T : Ty} {rv : ReqVal} {rs rs' : List Place}
    {o o' : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o)
    (h' : ReadsSup (c.withReq r') M' Φ i l Tm T rv rs' o') : Ob o o' := by
  cases h with
  | wrong hn =>
    cases h' with
    | wrong _ => exact Ob.refl _
    | bool => exact (hn Shape.boolean).elim
    | num hf => exact (hn (Shape.number hf)).elim
    | text hs => exact (hn hs.ofWith).elim
    | amount hs => exact (hn hs.ofWith).elim
    | ratio hs => exact (hn hs.ofWith).elim
    | range hs => exact (hn hs.ofWith).elim
    | list hs => exact (hn hs.ofWith).elim
    | rowsInst hS => subst hS; exact (hn Shape.rowsInst).elim
    | rowsRow => exact (hn Shape.rowsRow).elim
  | bool =>
    cases h' with
    | wrong hn => exact (hn Shape.boolean).elim
    | bool => exact Ob.refl _
  | num hf =>
    cases h' with
    | wrong hn => exact (hn (Shape.number hf)).elim
    | num _ => exact Ob.refl _
  | text hs =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | text _ => exact Ob.refl _
  | amount hs hj hg ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | amount _ hj' hg' ho' =>
      exact strict_ob (Dom.append_sizes hR (PathsReadW.ob hext hnew hR (Ob.refl _) hj hj') hg hg')
        ho ho' (fun _ => rfl)
  | ratio hs ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | ratio _ ho' =>
      have := ho.symm.trans ho'
      cases this
      exact Ob.refl _
  | range hs ha hb ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | range _ ha' hb' ho' =>
      exact strict_ob (Dom.of_forall₂ (List.Forall₂.cons (ReadsSup.ob hext hnew hR ha ha')
        (List.Forall₂.cons (ReadsSup.ob hext hnew hR hb hb') List.Forall₂.nil))) ho ho' (fun _ => rfl)
  | list hs hi ho =>
    cases h' with
    | wrong hn => exact (hn hs.toWith).elim
    | list _ hi' ho' =>
      exact strict_ob (Dom.of_forall₂ (ReadsItems.ob hext hnew hR hi hi')) ho ho' (fun _ => rfl)
  | rowsInst hS =>
    cases h' with
    | wrong hn => subst hS; exact (hn Shape.rowsInst).elim
    | rowsInst hS' =>
      rw [hS] at hS'
      have := Finset.singleton_inj.mp hS'
      subst this
      exact Ob.refl _
  | rowsRow =>
    cases h' with
    | wrong hn => exact (hn Shape.rowsRow).elim
    | rowsRow => exact Ob.refl _

theorem ReadsItems.ob {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {M M' : Memo}
    (hR : M.Rel M')
    {Φ : Frame} {i : Instance} {l : Nat} {e : Elem} {xs : List ReqVal} {rs rs' : List Place}
    {os os' : List Outcome} (h : ReadsItems c M Φ i l Tm e xs rs os)
    (h' : ReadsItems (c.withReq r') M' Φ i l Tm e xs rs' os') : List.Forall₂ Ob os os' := by
  cases h with
  | nil => cases h' with | nil => exact List.Forall₂.nil
  | cons hx hr =>
    cases h' with
    | cons hx' hr' => exact List.Forall₂.cons (ReadsSup.ob hext hnew hR hx hx') (ReadsItems.ob hext hnew hR hr hr')

end

/-! ## Folds do not depend on the request -/

theorem foldOut_withReq (c : Ctx) (r : Key → Option ReqVal) (Φ : Frame) (op : Op) :
    ∀ (vs : List Value) (acc : Value),
      foldOut (c.withReq r) Φ op acc vs = foldOut c Φ op acc vs
  | [], acc => rfl
  | v :: vs, acc => by
    simp only [foldOut]
    have hδ : (c.withReq r).δ = c.δ := rfl
    rw [hδ]
    cases hm : op.apply c.δ [acc, v] with
    | none => rfl
    | some res =>
      cases res with
      | ok r' => exact foldOut_withReq c r Φ op vs r'
      | error cause => rfl

theorem sumOut_withReq (c : Ctx) (r : Key → Option ReqVal) (Φ : Frame) (ty : Elem)
    (vs : List Value) : sumOut (c.withReq r) Φ ty vs = sumOut c Φ ty vs := by
  unfold sumOut
  simp only [foldOut_withReq]

theorem productOut_withReq (c : Ctx) (r : Key → Option ReqVal) (Φ : Frame) (vs : List Value) :
    productOut (c.withReq r) Φ vs = productOut c Φ vs := by
  cases vs with
  | nil => rfl
  | cons v vs => exact foldOut_withReq c r Φ _ vs v

/-! ## The rule of a place -/

theorem needed_ob {os os' : List Outcome} {o o' : Outcome} (hD : Dom os os')
    (h : Outcome.needed os = some o) (h' : Outcome.needed os' = some o') : Ob o o' := by
  obtain ⟨hso, hne⟩ := violationOf_sources h
  refine ⟨fun v hv => ?_, fun s hs hfin => ?_⟩
  · subst hv
    simp [Outcome.sources] at hso
    exact (hne hso).elim
  · have hs' : s ∈ Sources.needed (Sources.dedup (os.flatMap Outcome.sources)) := by
      rw [← hso]; exact hs
    have hm := Sources.mem_dedup.mp (Sources.needed_subset hs')
    obtain ⟨x, hx, hsx⟩ := List.mem_flatMap.mp hm
    obtain ⟨x', hx', hsx'⟩ := hD.2 x hx s hsx hfin
    exact Outcome.needed_final ⟨x', hx', hsx'⟩ hfin h'

theorem mapM_inst_val {os : List Outcome} {js : List Instance} (h : os.mapM Outcome.inst? = some js) :
    ∀ y ∈ os, ∃ j, y = .val (.inst j) := by
  induction os generalizing js with
  | nil => simp
  | cons x os ih =>
    intro y hy
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, hj, rest, hrest, _⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · cases y with
      | val v =>
        cases v <;> simp [Outcome.inst?] at hj
        exact ⟨_, rfl⟩
      | violation S hS => simp [Outcome.inst?] at hj
    · exact ih hrest y hy

theorem all_isVal_of_inst {os : List Outcome} {js : List Instance}
    (h : os.mapM Outcome.inst? = some js) : os.all Outcome.IsVal = true := by
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨j, rfl⟩ := mapM_inst_val h y hy
  rfl

theorem Step.ob {c : Ctx} {r' : Key → Option ReqVal} {M M' : Memo} (hR : M.Rel M')
    (hP : M'.Pure) (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r')
    {π : Place}
    (hg : ∀ Φ l e, π = ⟨Φ, .given l (some e)⟩ → c.req (Φ.instance.path ++ [.label l]) = none →
      r' (Φ.instance.path ++ [.label l]) = none)
    {rs rs' : List Place} {o o' : Outcome} (h : Step c M π rs o)
    (h' : Step (c.withReq r') M' π rs' o') : Ob o o' := by
  cases h with
  | boolean => cases h'; exact Ob.refl _
  | number => cases h'; exact Ob.refl _
  | text => cases h'; exact Ob.refl _
  | self => cases h'; exact Ob.refl _
  | apply => cases h'; exact Ob.refl _
  | list => cases h'; exact Ob.refl _
  | givenPresent hb hr => exact raise_present_ob _ _ _
  | violate hg0 ho =>
    cases h' with
    | violate hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | name hD hm hh =>
    cases h' with
    | name hD' hm' hh' =>
      have e1 := hD.symm.trans hD'
      cases e1
      have e2 := hm.symm.trans hm'
      cases e2
      exact hR _ _ _ hh hh'
  | binder ht hf =>
    cases h' with
    | binder ht' hf' =>
      have e := ht.symm.trans ht'
      cases e
      exact hf.ob hR hf'
  | project he hD hm hh =>
    cases h' with
    | project he' hD' hm' hh' =>
      have e := hR.val he he'
      cases e
      have e1 := hD.symm.trans hD'
      cases e1
      have e2 := hm.symm.trans hm'
      cases e2
      exact hR _ _ _ hh hh'
    | projectNone he' hn => exact (hR.noValue he he' hn).elim
  | projectNone he hn =>
    cases h' with
    | project he' _ _ _ => exact Ob.triv hn (hR _ _ _ he he').no_final
    | projectNone he' hn' => exact hR _ _ _ he he'
  | givenBound hb hf =>
    cases h' with
    | givenBound hb' hf' =>
      have e := hb.symm.trans hb'
      cases e
      exact hf.ob hR hf'
    | givenSupplied hb' _ _ _ _ => have e := hb.symm.trans hb'; cases e
    | givenFallback hb' _ _ => have e := hb.symm.trans hb'; cases e
    | givenPresent hb' _ => have e := hb.symm.trans hb'; cases e
  | givenSupplied hb hD hm hr hs =>
    cases h' with
    | givenBound hb' _ => have e := hb.symm.trans hb'; cases e
    | givenSupplied hb' hD' hm' hr' hs' =>
      have e1 := hD.symm.trans hD'
      cases e1
      have e2 := hm.symm.trans hm'
      cases e2
      have e3 := (hext _ _ hr).symm.trans hr'
      cases e3
      exact ReadsSup.ob hext hnew hR hs hs'
    | givenFallback hb' hr' _ => have e := (hext _ _ hr).symm.trans hr'; cases e
    | givenPresent hb' hr' => have e := (hext _ _ hr).symm.trans hr'; cases e
  | givenFallback hb hr hh =>
    cases h' with
    | givenBound hb' _ => have e := hb.symm.trans hb'; cases e
    | givenSupplied hb' hD' hm' hr' _ =>
      have e := (hg _ _ _ rfl hr).symm.trans hr'
      cases e
    | givenFallback hb' hr' hh' => exact hR _ _ _ hh hh'
  | unit hg0 hs ho =>
    cases h' with
    | unit hg' hs' ho' =>
      have hob := Gets.ob hR hg0 hg'
      exact strict_ob (Dom.append_sizes hR hob hs hs') ho ho' (fun _ => rfl)
  | sizeOf hΦ hD he hh ho =>
    cases h' with
    | sizeOf hΦ' hD' he' hh' ho' =>
      rw [hD] at hD'
      cases hD'
      rw [he] at he'
      cases he'
      exact sizeOut_ob (hR _ _ _ hh hh') ho ho'
  | prim hg0 ho =>
    cases h' with
    | prim hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | range hg0 ho =>
    cases h' with
    | range hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | lower hg0 ho =>
    cases h' with
    | lower hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | upper hg0 ho =>
    cases h' with
    | upper hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | member hg0 ho =>
    cases h' with
    | member hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | and hg0 ho =>
    cases h' with
    | and hg' ho' => exact junction_ob hR hP hg0 hg' ho ho'
  | or hg0 ho =>
    cases h' with
    | or hg' ho' => exact junction_ob hR hP hg0 hg' ho ho'
  | choose hc =>
    cases h' with
    | choose hc' => exact hc.ob hR hc'
  | append hg0 ho =>
    cases h' with
    | append hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | map hl hv =>
    cases h' with
    | map hl' hv' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact Ob.refl _
    | mapNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | mapNone hl hn =>
    cases h' with
    | map hl' hv' => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | mapNone hl' hn' => exact hR _ _ _ hl hl'
  | filter hl hv hg0 ho =>
    cases h' with
    | filter hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
    | filterNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | filterNone hl hn =>
    cases h' with
    | filter hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | filterNone hl' hn' => exact hR _ _ _ hl hl'
  | sort hl hv hg0 ho =>
    cases h' with
    | sort hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
    | sortNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | sortNone hl hn =>
    cases h' with
    | sort hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | sortNone hl' hn' => exact hR _ _ _ hl hl'
  | find hl hv hf =>
    cases h' with
    | find hl' hv' hf' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact hf.ob hR hf'
    | findNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | findNone hl hn =>
    cases h' with
    | find hl' hv' _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | findNone hl' hn' => exact hR _ _ _ hl hl'
  | any hl hv hg0 ho =>
    cases h' with
    | any hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact junction_ob hR hP hg0 hg' ho ho'
    | anyNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | anyNone hl hn =>
    cases h' with
    | any hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | anyNone hl' hn' => exact hR _ _ _ hl hl'
  | all hl hv hg0 ho =>
    cases h' with
    | all hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact junction_ob hR hP hg0 hg' ho ho'
    | allNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | allNone hl hn =>
    cases h' with
    | all hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | allNone hl' hn' => exact hR _ _ _ hl hl'
  | sum hl hv hg0 ho =>
    cases h' with
    | sum hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (sumOut_withReq c r' _ _)
    | sumNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | sumNone hl hn =>
    cases h' with
    | sum hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | sumNone hl' hn' => exact hR _ _ _ hl hl'
  | product hl hv hg0 ho =>
    cases h' with
    | product hl' hv' hg' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (productOut_withReq c r' _)
    | productNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | productNone hl hn =>
    cases h' with
    | product hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | productNone hl' hn' => exact hR _ _ _ hl hl'
  | top hg0 ho =>
    cases h' with
    | top hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)
  | first hl hv hf =>
    cases h' with
    | first hl' hv' hf' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact hf.ob hR hf'
    | firstEmpty hl' hv' => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'
    | firstNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | firstEmpty hl hv =>
    cases h' with
    | first hl' hv' _ => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'
    | firstEmpty hl' hv' => exact Ob.refl _
    | firstNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | firstNone hl hn =>
    cases h' with
    | first hl' hv' _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | firstEmpty hl' hv' => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | firstNone hl' hn' => exact hR _ _ _ hl hl'
  | last hl hv ht hf =>
    cases h' with
    | last hl' hv' ht' hf' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      have e2 := ht.symm.trans ht'
      cases e2
      exact hf.ob hR hf'
    | lastEmpty hl' hv' => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'; simp at ht
    | lastNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | lastEmpty hl hv =>
    cases h' with
    | last hl' hv' ht' _ => have e := hR.val hl hl'; cases e; rw [hv] at hv'; cases hv'; simp at ht'
    | lastEmpty hl' hv' => exact Ob.refl _
    | lastNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | lastNone hl hn =>
    cases h' with
    | last hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | lastEmpty hl' hv' => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | lastNone hl' hn' => exact hR _ _ _ hl hl'
  | unique hl hv hk ho =>
    cases h' with
    | unique hl' hv' hk' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Keys.dom hR hk hk') ho ho' (fun _ => rfl)
    | uniqueNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | uniqueNone hl hn =>
    cases h' with
    | unique hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | uniqueNone hl' hn' => exact hR _ _ _ hl hl'
  | index hl hv hk ho =>
    cases h' with
    | index hl' hv' hk' ho' =>
      have e := hR.val hl hl'
      cases e
      rw [hv] at hv'
      cases hv'
      exact strict_ob (Keys.dom hR hk hk') ho ho' (fun _ => rfl)
    | indexNone hl' hn => exact (hR.noValue hl hl' hn).elim
  | indexNone hl hn =>
    cases h' with
    | index hl' hv' _ _ => exact Ob.triv hn (hR _ _ _ hl hl').no_final
    | indexNone hl' hn' => exact hR _ _ _ hl hl'
  | lookup hg0 ho =>
    cases h' with
    | lookup hg' ho' => exact strict_ob (Dom.of_forall₂ (Gets.ob hR hg0 hg')) ho ho' (fun _ => rfl)

/-! ## Two answers -/

theorem Memo.pure_take {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (i : Nat) :
    (Memo.ofEntries (es.take i)).Pure := by
  intro π o h
  obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take h
  rw [← hao]
  exact hA.pure k a hka

/-- A place that both answers have keeps what it owes. -/
theorem stability_core {c : Ctx} {r' : Key → Option ReqVal} {es es' : List Entry}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r')
    (hg : ∀ e ∈ es, ∀ Φ l fb, e.place = ⟨Φ, .given l (some fb)⟩ →
      c.req (Φ.instance.path ++ [.label l]) = none → r' (Φ.instance.path ++ [.label l]) = none)
    (hA : IsAnswer c es) (hA' : IsAnswer (c.withReq r') es') :
    ∀ e ∈ es, ∀ e' ∈ es', e.place = e'.place → Ob e.outcome e'.outcome := by
  intro e he e' he' hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  suffices key : ∀ n i j (e e' : Entry), i + j = n → es[i]? = some e → es'[j]? = some e' →
      e.place = e'.place → Ob e.outcome e'.outcome from key _ i j e e' rfl hi hj hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j e e' hn hi hj hp
    have s1 := hA.2 i e hi
    have s2 := hA'.2 j e' hj
    rw [hp] at s1
    have hR : (Memo.ofEntries (es.take i)).Rel (Memo.ofEntries (es'.take j)) := by
      intro π o o' ho ho'
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take ho
      obtain ⟨k', a', hk', hka', hap', hao'⟩ := Memo.ofEntries_take ho'
      have := ih (k + k') (by omega) k k' a a' rfl hka hka' (hap.trans hap'.symm)
      rw [← hao, ← hao']
      exact this
    refine Step.ob hR (Memo.pure_take hA' j) hext hnew ?_ s1 s2
    intro Φ l fb hπ hr
    exact hg e (List.mem_of_getElem? hi) Φ l fb (hp.trans hπ) hr

/-! ## Theorem 7 -/

/-- The instance of the frame of every place of an answer is at the site of its path: if the
evidence has a site for the path, it is the definition of the instance (7.2). -/
def FramesSited (c : Ctx) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ d, c.evidence.site e.place.frame.instance.path = some d →
    d = e.place.frame.instance.definition

theorem Ctx.eq_withReq {c c' : Ctx} (hprog : c'.prog = c.prog) (hδ : c'.δ = c.δ)
    (hev : c'.ann = c.ann) : c' = c.withReq c'.req := by
  obtain ⟨P, r, δ, ev⟩ := c
  obtain ⟨P', r', δ', ev'⟩ := c'
  simp only at hprog hδ hev
  subst hprog hδ hev
  rfl

/-- A `given` of a place of an answer is the expression of a member of the definition of its
instance (5.4, theorem 1). -/
theorem given_member {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hL : SweepLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hp : e.place = ⟨Φ, .given l fb⟩) :
    ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.expr = .given l fb := by
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness c A L es hS hL e he
  rw [hp] at hocc hF
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ :=
    infra.occGivenRoot c A L d Γ ns l fb a hS hocc
  subst hΓ hns
  cases hF with
  | mk hw hi hd hl hn hb =>
    have hnd := (hS.planned.haccepted.htyped.2.2 d D hD).1.1
    have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
    have hd' : Φ.instance.definition = d := hd
    rw [hd']
    exact ⟨D, m, hD, hmem, hmexpr⟩

/-- **Theorem 7, stability**, when the instances of the frames of the places of the first answer are
at their sites. -/
theorem stability_of_sited (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry)
    (hsited : FramesSited c es) : Stability c c' A L es es' := by
  intro hS hS' hL hL' hExt e he e' he' hp
  obtain ⟨hprog, hδ, hev, hreq, hnew⟩ := hExt
  have hc' := Ctx.eq_withReq hprog hδ hev
  have hA' : IsAnswer (c.withReq c'.req) es' := by
    rw [← hc']; exact hL'.1
  have hnew' : NewKeysOk c c'.req := by
    intro k hk hk'
    obtain ⟨p, l, d, D, m, hkk, hsite, hD, hm, hexpr⟩ := hnew k hk hk'
    obtain ⟨p', l', d', D', m', hkk', hsite', hD', hm', -, -, hseal⟩ := hS'.intake.1 k hk'
    have hev' : c'.evidence = c.evidence := by
      unfold Ctx.evidence
      rw [hprog, hev]
    rw [hev'] at hseal
    obtain ⟨rfl, hl⟩ := List.append_inj' (hkk.symm.trans hkk') (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    exact ⟨p, l, d, D, m, hkk, hsite, hD, hm, hexpr, hseal⟩
  have hg : ∀ e ∈ es, ∀ Φ l fb, e.place = ⟨Φ, .given l (some fb)⟩ →
      c.req (Φ.instance.path ++ [.label l]) = none →
      c'.req (Φ.instance.path ++ [.label l]) = none := by
    intro e he Φ l fb hpl hnone
    by_contra hne
    obtain ⟨p, l', d, D2, m2, hk, hsite, hD2, hm2, hexpr⟩ := hnew _ hnone hne
    have hk' := List.append_inj' hk (by simp)
    obtain ⟨rfl, hl'⟩ := hk'
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    have hsd := hsited e he d (by rw [hpl]; exact hsite)
    obtain ⟨D, m, hD, hmem, hmexpr⟩ := given_member hS hL he hpl
    rw [hpl] at hsd
    have hdd : d = Φ.instance.definition := hsd
    rw [← hdd] at hD
    rw [hD] at hD2
    cases hD2
    rw [hmem] at hm2
    cases hm2
    rw [hexpr] at hmexpr
    cases hmexpr
  have := stability_core hreq hnew' hg hL.1 hA' e he e' he' hp
  exact this

end Lemma.Ir
