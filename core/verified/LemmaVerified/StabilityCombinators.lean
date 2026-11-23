import LemmaVerified.RulesStability

/-! Stability of analyses (`CORE.md` 12, theorem 7): every combinator keeps it, and what is made of
the same values is the same outcome. -/

open Aeneas Aeneas.Std

namespace Lemma.Stability

open answers programs operators planning Rules Proofs

variable {F F' : List Frame}

/-! ## Stable analyses -/

/-- The same settled analysis in two answers. -/
def SameReading (F F' : List Frame) (a a' : Reading) : Prop :=
  SameOut F F' a.outcome a'.outcome ∧ a.openKeys = ∅ ∧ a'.openKeys = ∅

/-- Theorem 7 of two analyses of one thing, the second with more data. -/
def Stable (F F' : List Frame) (a a' : Reading) : Prop :=
  (a.openKeys = ∅ → SameOut F F' a.outcome a'.outcome ∧ a'.openKeys = ∅) ∧
  ((∃ r, a.outcome = .veto r) → a.askedKeys = ∅ → ∃ r, a'.outcome = .veto r)

theorem Stable.same {a a' : Reading} (h : Stable F F' a a') (hk : a.openKeys = ∅) :
    SameReading F F' a a' := ⟨(h.1 hk).1, hk, (h.1 hk).2⟩

theorem SameOut.veto_iff {o o' : Out} (h : SameOut F F' o o') :
    (∃ r, o = .veto r) ↔ ∃ r, o' = .veto r := by
  cases h <;> simp

theorem SameOut.vetoes {o o' : Out} (h : SameOut F F' o o') (hv : ∃ r, o = .veto r) :
    ∃ r, o' = .veto r := (SameOut.veto_iff h).mp hv

theorem SameOut.hasValue {o o' : Out} (h : SameOut F F' o o') {v : Val} (hv : o = .value v) :
    ∃ v', o' = .value v' ∧ SameVal F F' v v' := by
  subst hv
  cases h with
  | value h => exact ⟨_, rfl, h⟩

theorem SameOut.hasWhy {o o' : Out} (h : SameOut F F' o o') {r : Why} (hv : o = .veto r) :
    ∃ r', o' = .veto r' ∧ SameWhy F F' r r' := by
  subst hv
  cases h with
  | veto h => exact ⟨_, rfl, h⟩

theorem SameVal.boolean_iff {v v' : Val} (h : SameVal F F' v v') (b : Bool) :
    v = .boolean b ↔ v' = .boolean b := by
  cases h <;> simp

theorem SameOut.boolean_iff {o o' : Out} (h : SameOut F F' o o') (b : Bool) :
    o = .value (.boolean b) ↔ o' = .value (.boolean b) := by
  cases h with
  | value h => simpa using SameVal.boolean_iff h b
  | veto h => simp

theorem SameWhy.missing_iff {r r' : Why} (h : SameWhy F F' r r') :
    (∃ K, r = .missing K) ↔ ∃ K, r' = .missing K := by
  cases h <;> simp

theorem SameReading.stable {a a' : Reading} (h : SameReading F F' a a') : Stable F F' a a' :=
  ⟨fun _ => ⟨h.1, h.2.2⟩, fun hv _ => SameOut.vetoes h.1 hv⟩

theorem analysis_stable {o o' : Out} {K K' A A' : Set Place}
    (h1 : K = ∅ → SameOut F F' o o' ∧ K' = ∅)
    (h2 : (∃ r, o = .veto r) → A = ∅ → ∃ r, o' = .veto r) :
    Stable F F' (analysis o K A) (analysis o' K' A') := by
  constructor
  · intro hk
    have hk' : K = ∅ := by cases o <;> exact hk
    obtain ⟨a, b⟩ := h1 hk'
    cases o <;> cases o' <;> exact ⟨a, b⟩
  · rintro ⟨r, hr⟩ ha
    cases o with
    | value v => simp [analysis] at hr
    | veto r =>
      obtain ⟨r', hr'⟩ := h2 ⟨r, rfl⟩ ha
      subst hr'
      exact ⟨r', rfl⟩

@[simp] theorem outcome_analysis (o : Out) (K A : Set Place) : (analysis o K A).outcome = o := by
  cases o <;> rfl

@[simp] theorem open_analysis (o : Out) (K A : Set Place) : (analysis o K A).openKeys = K := by
  cases o <;> rfl

theorem asked_analysis {o : Out} (K A : Set Place) (h : ∃ r, o = .veto r) :
    (analysis o K A).askedKeys = A := by
  obtain ⟨r, rfl⟩ := h
  rfl

theorem constant_stable {o o' : Out} (h : SameOut F F' o o') :
    Stable F F' (constant o) (constant o') := SameReading.stable ⟨h, rfl, rfl⟩

theorem settledValue_stable {v v' : Val} (h : SameVal F F' v v') :
    Stable F F' (settledValue v) (settledValue v') := SameReading.stable ⟨.value h, rfl, rfl⟩

theorem fixed_stable {r r' : Why} (h : SameWhy F F' r r') :
    Stable F F' (fixed r) (fixed r') := SameReading.stable ⟨.veto h, rfl, rfl⟩

theorem veto_stable (k : VetoKind) (m : Usize) : Stable F F' (veto k m) (veto k m) := by
  cases k
  · exact fixed_stable .user
  · exact fixed_stable .computation

/-- A missing value with an open and an asked key may become anything. -/
theorem asked_stable {a a' : Reading} (ho : a.openKeys ≠ ∅) (ha : a.askedKeys ≠ ∅) :
    Stable F F' a a' := ⟨fun h => absurd h ho, fun _ h => absurd h ha⟩

theorem missing_stable (r : Why) (key : Place) (a' : Reading) :
    Stable F F' ⟨.veto r, {key}, {key}⟩ a' :=
  asked_stable (Set.singleton_ne_empty key) (Set.singleton_ne_empty key)

theorem probe_stable {a a' : Reading} (h : Stable F F' a a') :
    Stable F F' (probe a) (probe a') := by
  constructor
  · intro hk
    obtain ⟨ho, hk'⟩ := h.1 hk
    refine ⟨?_, hk'⟩
    unfold probe
    cases ho with
    | value hv => rename_i e e' ; simp only [← e, ← e']; exact .value .boolean
    | veto hr => rename_i e e' ; simp only [← e, ← e']; exact .value .boolean
  · rintro ⟨r, hr⟩
    cases hr

/-! ## Dependence -/

/-- What is computed from a value. The second analysis is known only when the first operand is
settled. -/
theorem dependent_stable {a b c' : Reading}
    (h : a.openKeys = ∅ → ∃ a' b', c' = dependent a' b' ∧ a'.openKeys = ∅ ∧ Stable F F' b b') :
    Stable F F' (dependent a b) c' := by
  constructor
  · intro hk
    simp only [dependent, open_analysis, Set.union_empty_iff] at hk
    obtain ⟨a', b', rfl, ha', hb⟩ := h hk.1
    obtain ⟨ho, hb'⟩ := hb.1 hk.2
    simp only [dependent, open_analysis, outcome_analysis]
    exact ⟨ho, by rw [ha', hb', Set.union_empty]⟩
  · intro hr ha
    simp only [dependent, outcome_analysis] at hr
    simp only [dependent] at ha
    rw [asked_analysis _ _ hr, Set.union_empty_iff] at ha
    obtain ⟨a', b', rfl, -, hb⟩ := h ha.1
    simp only [dependent, outcome_analysis]
    exact hb.2 hr ha.2

theorem dependent_stable' {a a' b b' : Reading} (ha : Stable F F' a a')
    (hb : a.openKeys = ∅ → Stable F F' b b') :
    Stable F F' (dependent a b) (dependent a' b') :=
  dependent_stable fun hk => ⟨a', b', rfl, (ha.1 hk).2, hb hk⟩

/-- A head without the value that something is computed from. `P` says that an outcome has none. -/
theorem head_stable {a a' c' : Reading} (ha : Stable F F' a a')
    (h : a.openKeys = ∅ → c' = a') (hv : (∃ r, a.outcome = .veto r) →
      (∃ r, a'.outcome = .veto r) → c' = a') : Stable F F' a c' := by
  constructor
  · intro hk
    rw [h hk]
    exact ha.1 hk
  · intro hr hk
    have := ha.2 hr hk
    rw [hv hr this]
    exact this

/-- A head, and what is computed from its value when it has one, in both answers. -/
theorem headed_stable {H : Type} {I : H → H → Prop} {get : Reading → Option H}
    {a a' c c' : Reading} {rest rest' : H → Reading}
    (ha : Stable F F' a a')
    (hveto : ∀ x : Reading, (∃ r, x.outcome = .veto r) → get x = none)
    (hnone : SameOut F F' a.outcome a'.outcome → get a = none → get a' = none)
    (hsome : SameOut F F' a.outcome a'.outcome → ∀ w, get a = some w → ∃ w', get a' = some w' ∧
      I w w')
    (hc : match get a with | none => c = a | some w => c = dependent a (rest w))
    (hc' : match get a' with | none => c' = a' | some w => c' = dependent a' (rest' w))
    (hrest : ∀ w w', a.openKeys = ∅ → get a = some w → get a' = some w' → I w w' →
      Stable F F' (rest w) (rest' w')) : Stable F F' c c' := by
  cases hg : get a with
  | none =>
    rw [hg] at hc
    subst hc
    refine head_stable ha (fun hk => ?_) fun _ hr => ?_
    · rw [hnone (ha.1 hk).1 hg] at hc'
      exact hc'
    · rw [hveto a' hr] at hc'
      exact hc'
  | some w =>
    rw [hg] at hc
    subst hc
    refine dependent_stable fun hk => ?_
    obtain ⟨w', hw', hI⟩ := hsome (ha.1 hk).1 w hg
    rw [hw'] at hc'
    exact ⟨a', rest' w', hc', (ha.1 hk).2, hrest w w' hk hg hw' hI⟩

/-! ## Walks over operands -/

/-- Two lists of analyses, the second with more data: those that both walks read are stable. -/
def Walked (F F' : List Frame) (stops : Reading → Prop) : List Reading → List Reading → Prop
  | [], [] => True
  | a :: ops, a' :: ops' => Stable F F' a a' ∧ (¬ stops a → ¬ stops a' → Walked F F' stops ops ops')
  | _, _ => False

theorem walked {stops : Reading → Prop} {ops ops' : List Reading}
    (hn : ops.length = ops'.length)
    (h : ∀ (i : Nat) a a', i < (readUntil stops ops).length → i < (readUntil stops ops').length →
      ops[i]? = some a → ops'[i]? = some a' → Stable F F' a a') : Walked F F' stops ops ops' := by
  induction ops generalizing ops' with
  | nil => cases ops' with
    | nil => trivial
    | cons => simp at hn
  | cons a ops ih => cases ops' with
    | nil => simp at hn
    | cons a' ops' =>
      have pos : ∀ (x : Reading) (l : List Reading), 0 < (readUntil stops (x :: l)).length := by
        intro x l
        unfold readUntil
        split <;> simp
      refine ⟨h 0 a a' (pos _ _) (pos _ _) rfl rfl, fun ha ha' => ih (by simpa using hn) ?_⟩
      intro i b b' hi hi' hb hb'
      refine h (i + 1) b b' ?_ ?_ (by simpa using hb) (by simpa using hb')
      · rw [readUntil, ite_eq_right ha]; simpa using hi
      · rw [readUntil, ite_eq_right ha']; simpa using hi'

theorem readUntil_subset (stops : Reading → Prop) (ops : List Reading) :
    ∀ a ∈ readUntil stops ops, a ∈ ops := by
  induction ops with
  | nil => simp [readUntil]
  | cons x ops ih =>
    intro a ha
    unfold readUntil at ha
    split at ha
    · simp_all
    · rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact List.mem_cons_of_mem _ (ih a ha)

/-- Without an operand that stops the walk, every operand is read. -/
theorem readUntil_all {stops : Reading → Prop} {ops : List Reading}
    (h : ∀ a ∈ readUntil stops ops, ¬ stops a) : readUntil stops ops = ops := by
  induction ops with
  | nil => rfl
  | cons x ops ih =>
    by_cases hx : stops x
    · exact absurd hx (h x (by simp [readUntil, hx]))
    · rw [readUntil, ite_eq_right hx] at h ⊢
      rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-- Where the first walk is settled, the second reads the same operands, with the same analyses.
The stops are those that sameness keeps. -/
theorem Walked.same {stops : Reading → Prop} {ops ops' : List Reading}
    (hstops : ∀ a a', SameReading F F' a a' → (stops a ↔ stops a'))
    (h : Walked F F' stops ops ops') (hk : ∀ a ∈ readUntil stops ops, a.openKeys = ∅) :
    List.Forall₂ (SameReading F F') (readUntil stops ops) (readUntil stops ops') := by
  induction ops generalizing ops' with
  | nil => cases ops' with
    | nil => exact .nil
    | cons => exact h.elim
  | cons a ops ih => cases ops' with
    | nil => exact h.elim
    | cons a' ops' =>
      have ha : a.openKeys = ∅ := hk a (by unfold readUntil; split <;> simp)
      have hs := h.1.same ha
      by_cases hx : stops a
      · rw [readUntil, ite_eq_left hx, readUntil, ite_eq_left ((hstops a a' hs).mp hx)]
        exact .cons hs .nil
      · have hx' : ¬ stops a' := fun c => hx ((hstops a a' hs).mpr c)
        rw [readUntil, ite_eq_right hx] at hk ⊢
        rw [readUntil, ite_eq_right hx']
        exact .cons hs (ih (h.2 hx hx') fun b hb => hk b (List.mem_cons_of_mem _ hb))

/-- An operand that the first walk reads is read by the second, or the second stopped before it. -/
theorem Walked.reads {stops : Reading → Prop} {ops ops' : List Reading}
    (h : Walked F F' stops ops ops') : ∀ a ∈ readUntil stops ops,
    (∃ a' ∈ readUntil stops ops', Stable F F' a a') ∨ ∃ a' ∈ readUntil stops ops', stops a' := by
  induction ops generalizing ops' with
  | nil => simp [readUntil]
  | cons x ops ih => cases ops' with
    | nil => exact h.elim
    | cons x' ops' =>
      intro a ha
      by_cases hx' : stops x'
      · exact .inr ⟨x', by simp [readUntil, hx'], hx'⟩
      · by_cases hx : stops x
        · rw [readUntil, ite_eq_left hx] at ha
          obtain rfl := List.mem_singleton.mp ha
          exact .inl ⟨x', by simp [readUntil, hx'], h.1⟩
        · rw [readUntil, ite_eq_right hx] at ha
          rw [readUntil, ite_eq_right hx']
          rcases List.mem_cons.mp ha with rfl | ha
          · exact .inl ⟨x', by simp, h.1⟩
          · rcases ih (h.2 hx hx') a ha with ⟨b, hb, hs⟩ | ⟨b, hb, hs⟩
            · exact .inl ⟨b, List.mem_cons_of_mem _ hb, hs⟩
            · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hs⟩

theorem union_empty {l : List (Set Place)} : Rules.union l = ∅ ↔ ∀ s ∈ l, s = ∅ := by
  simp only [Rules.union, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h s hs k hk => h k s hs hk, fun h k s hs hk => h s hs k hk⟩

theorem union_map_empty {l : List Reading} {f : Reading → Set Place} :
    Rules.union (l.map f) = ∅ ↔ ∀ a ∈ l, f a = ∅ := by
  rw [union_empty]
  simp

/-! ## Strict operators -/

theorem sameKeys_empty : SameKeys F F' ∅ ∅ := ⟨by simp, by simp⟩

theorem sameKeys_union {l l' : List (Set Place)} (h : List.Forall₂ (SameKeys F F') l l') :
    SameKeys F F' (Rules.union l) (Rules.union l') := by
  induction h with
  | nil => exact ⟨by simp [Rules.union], by simp [Rules.union]⟩
  | cons h _ ih =>
    constructor
    · rintro k ⟨s, hs, hk⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨k', hk', hp⟩ := h.1 k hk
        exact ⟨k', ⟨_, List.mem_cons_self, hk'⟩, hp⟩
      · obtain ⟨k', ⟨s', hs', hk'⟩, hp⟩ := ih.1 k ⟨s, hs, hk⟩
        exact ⟨k', ⟨s', List.mem_cons_of_mem _ hs', hk'⟩, hp⟩
    · rintro k ⟨s, hs, hk⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨k', hk', hp⟩ := h.2 k hk
        exact ⟨k', ⟨_, List.mem_cons_self, hk'⟩, hp⟩
      · obtain ⟨k', ⟨s', hs', hk'⟩, hp⟩ := ih.2 k ⟨s, hs, hk⟩
        exact ⟨k', ⟨s', List.mem_cons_of_mem _ hs', hk'⟩, hp⟩

theorem hard_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    (a.hard = none ∧ a'.hard = none) ∨
      ∃ r r', a.hard = some r ∧ a'.hard = some r' ∧ SameWhy F F' r r' := by
  unfold Reading.hard
  cases h with
  | value h => rename_i e e'; simp [← e, ← e']
  | veto h =>
    rename_i e e'
    rw [← e, ← e']
    cases h with
    | missing h => exact .inl ⟨rfl, rfl⟩
    | computation => exact .inr ⟨_, _, rfl, rfl, .computation⟩
    | invalidData h => exact .inr ⟨_, _, rfl, rfl, .invalidData h⟩
    | user => exact .inr ⟨_, _, rfl, rfl, .user⟩

theorem missing_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    SameKeys F F' a.missing a'.missing ∧ (a.isMissing ↔ a'.isMissing) := by
  unfold Reading.missing Reading.isMissing
  cases h with
  | value h => rename_i e e'; simp only [← e, ← e']; exact ⟨sameKeys_empty, by simp⟩
  | veto h =>
    rename_i e e'
    rw [← e, ← e']
    cases h with
    | missing h => exact ⟨h, by simp⟩
    | computation => exact ⟨sameKeys_empty, by simp⟩
    | invalidData h => exact ⟨sameKeys_empty, by simp⟩
    | user => exact ⟨sameKeys_empty, by simp⟩

theorem value_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    (a.value? = none ∧ a'.value? = none) ∨
      ∃ v v', a.value? = some v ∧ a'.value? = some v' ∧ SameVal F F' v v' := by
  unfold Reading.value?
  cases h with
  | value h => rename_i e e'; rw [← e, ← e']; exact .inr ⟨_, _, rfl, rfl, h⟩
  | veto h => rename_i e e'; rw [← e, ← e']; exact .inl ⟨rfl, rfl⟩

theorem why_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    (a.why? = none ∧ a'.why? = none) ∨
      ∃ r r', a.why? = some r ∧ a'.why? = some r' ∧ SameWhy F F' r r' := by
  unfold Reading.why?
  cases h with
  | value h => rename_i e e'; rw [← e, ← e']; exact .inl ⟨rfl, rfl⟩
  | veto h => rename_i e e'; rw [← e, ← e']; exact .inr ⟨_, _, rfl, rfl, h⟩

theorem filterMap_same {β : Type} {R : β → β → Prop} {f : Reading → Option β} {l l' : List Reading}
    (h : List.Forall₂ (SameReading F F') l l')
    (hf : ∀ a a', SameOut F F' a.outcome a'.outcome → (f a = none ∧ f a' = none) ∨
      ∃ x x', f a = some x ∧ f a' = some x' ∧ R x x') :
    List.Forall₂ R (l.filterMap f) (l'.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rcases hf _ _ h.1 with ⟨e, e'⟩ | ⟨x, x', e, e', hx⟩
    · rw [List.filterMap_cons_none e, List.filterMap_cons_none e']
      exact ih
    · rw [List.filterMap_cons_some e, List.filterMap_cons_some e']
      exact .cons hx ih

theorem strictOut_same {ops ops' : List Reading} {f f' : List Val → Out}
    (h : List.Forall₂ (SameReading F F') ops ops')
    (hf : ∀ vs vs', vs.length = ops.length → vs'.length = ops'.length →
      List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    SameOut F F' (strictOut ops f) (strictOut ops' f') := by
  have hhard := filterMap_same h (R := SameWhy F F') (f := Reading.hard) fun _ _ => hard_same
  have hmiss : (∃ a ∈ ops, a.isMissing) ↔ ∃ a ∈ ops', a.isMissing := by
    clear hf hhard
    induction h with
    | nil => simp
    | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp, ih, (missing_same h.1).2]
  have hkeys : List.Forall₂ (SameKeys F F') (ops.map Reading.missing)
      (ops'.map Reading.missing) := by
    clear hf hhard hmiss
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons (missing_same h.1).1 ih
  have hvals := filterMap_same h (R := SameVal F F') (f := Reading.value?) fun _ _ => value_same
  unfold strictOut
  generalize hA : ops.filterMap Reading.hard = A at hhard
  generalize hB : ops'.filterMap Reading.hard = B at hhard
  cases hhard with
  | cons h _ => exact .veto h
  | nil =>
    simp only [List.head?_nil]
    by_cases hm : ∃ a ∈ ops, a.isMissing
    · rw [ite_eq_left hm, ite_eq_left (hmiss.mp hm)]
      exact .veto (.missing (sameKeys_union hkeys))
    · rw [ite_eq_right hm, ite_eq_right fun c => hm (hmiss.mpr c)]
      have all : ∀ l : List Reading, l.filterMap Reading.hard = [] → (¬ ∃ a ∈ l, a.isMissing) →
          (l.filterMap Reading.value?).length = l.length := by
        intro l h1 h2
        induction l with
        | nil => rfl
        | cons a l ih =>
          have e1 : a.hard = none := by
            by_contra c
            obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp c
            rw [List.filterMap_cons_some hr] at h1
            cases h1
          have e2 : ∃ v, a.value? = some v := by
            unfold Reading.hard at e1
            unfold Reading.value?
            split at e1
            · rename_i e; simp [e]
            · rename_i K e; exact absurd ⟨a, by simp, K, e⟩ h2
            · cases e1
          obtain ⟨v, hv⟩ := e2
          rw [List.filterMap_cons_none e1] at h1
          rw [List.filterMap_cons_some hv, List.length_cons, List.length_cons,
            ih h1 fun ⟨x, hx, hm⟩ => h2 ⟨x, List.mem_cons_of_mem _ hx, hm⟩]
      exact hf _ _ (all ops hA hm) (all ops' hB fun c => hm (hmiss.mpr c)) hvals

/-- A strict operator with a veto among its operands vetoes. -/
theorem strictOut_vetoes {ops : List Reading} {f : List Val → Out} {a : Reading} (ha : a ∈ ops)
    (hv : ∃ r, a.outcome = .veto r) : ∃ r, strictOut ops f = .veto r := by
  obtain ⟨r, hr⟩ := hv
  unfold strictOut
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    have hnone : ops.filterMap Reading.hard = [] := by simpa using hn
    have h1 : a.hard = none := List.filterMap_eq_nil_iff.mp hnone a ha
    have hm : ∃ a ∈ ops, a.isMissing := by
      refine ⟨a, ha, ?_⟩
      unfold Reading.hard at h1
      rw [hr] at h1
      cases r with
      | missing K => exact ⟨K, hr⟩
      | _ => cases h1
    rw [ite_eq_left hm]
    exact ⟨_, rfl⟩

theorem strictOut_values {ops : List Reading} {f : List Val → Out}
    (h : ∀ a ∈ ops, a.isValue) : strictOut ops f = f (ops.filterMap Reading.value?) := by
  unfold strictOut
  have h1 : ops.filterMap Reading.hard = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    obtain ⟨v, hv⟩ := h a ha
    simp [Reading.hard, hv]
  rw [h1]
  simp only [List.head?_nil]
  rw [ite_eq_right]
  rintro ⟨a, ha, K, hK⟩
  obtain ⟨v, hv⟩ := h a ha
  rw [hv] at hK
  cases hK

theorem definitive_same {a a' : Reading} (h : SameReading F F' a a') :
    a.Definitive ↔ a'.Definitive := by
  unfold Reading.Definitive Reading.Settled
  rcases hard_same h.1 with ⟨e, e'⟩ | ⟨r, r', e, e', -⟩ <;> simp [e, e', h.2.1, h.2.2]

theorem definitive_vetoes {a : Reading} (h : a.Definitive) : ∃ r, a.outcome = .veto r := by
  have := h.2
  unfold Reading.hard at this
  split at this
  · exact absurd rfl this
  · exact absurd rfl this
  · rename_i r _ e; exact ⟨r, e⟩

/-- A settled strict operator reads the same operands in both answers. -/
theorem strict_reads {ops ops' : List Reading} {f : List Val → Out}
    (h : Walked F F' Reading.Definitive ops ops') (hk : (strict ops f).openKeys = ∅) :
    List.Forall₂ (SameReading F F') (readUntil Reading.Definitive ops)
      (readUntil Reading.Definitive ops') := by
  simp only [strict, open_analysis] at hk
  exact h.same (fun _ _ => definitive_same) (union_map_empty.mp hk)

theorem strict_stable_walked {ops ops' : List Reading} {f f' : List Val → Out}
    (h : Walked F F' Reading.Definitive ops ops')
    (hf : ∀ vs vs', vs.length = ops.length → vs'.length = ops'.length →
      List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    Stable F F' (strict ops f) (strict ops' f') := by
  have hout : List.Forall₂ (SameReading F F') (readUntil Reading.Definitive ops)
      (readUntil Reading.Definitive ops') →
      SameOut F F' (strictOut (readUntil Reading.Definitive ops) f)
        (strictOut (readUntil Reading.Definitive ops') f') := by
    intro hs
    by_cases hd : ∃ a ∈ readUntil Reading.Definitive ops, a.Definitive
    · have hne : strictOut (readUntil Reading.Definitive ops) f =
          strictOut (readUntil Reading.Definitive ops) (fun _ => .veto (.missing ∅)) ∧
          strictOut (readUntil Reading.Definitive ops') f' =
          strictOut (readUntil Reading.Definitive ops') (fun _ => .veto (.missing ∅)) := by
        have key : ∀ (l : List Reading) (g g' : List Val → Out), (∃ a ∈ l, a.Definitive) →
            strictOut l g = strictOut l g' := by
          rintro l g g' ⟨a, ha, hd⟩
          unfold strictOut
          split
          · rfl
          · rename_i hn
            have hnone : l.filterMap Reading.hard = [] := by simpa using hn
            exact absurd (List.filterMap_eq_nil_iff.mp hnone a ha) hd.2
        refine ⟨key _ _ _ hd, key _ _ _ ?_⟩
        obtain ⟨a, ha, hda⟩ := hd
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hi' := hs.length_eq ▸ hi
        exact ⟨_, List.getElem_mem hi', (definitive_same (hs.get hi hi')).mp hda⟩
      rw [hne.1, hne.2]
      exact strictOut_same hs fun _ _ _ _ _ => .veto (.missing sameKeys_empty)
    · have e : readUntil Reading.Definitive ops = ops :=
        readUntil_all fun a ha c => hd ⟨a, ha, c⟩
      have e' : readUntil Reading.Definitive ops' = ops' := by
        refine readUntil_all fun a ha c => hd ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hi' := hs.length_eq ▸ hi
        exact ⟨_, List.getElem_mem hi', (definitive_same (hs.get hi' hi)).mpr c⟩
      rw [e, e'] at hs ⊢
      exact strictOut_same hs hf
  refine analysis_stable (fun hk => ?_) fun hr hA => ?_
  · have hs := h.same (fun _ _ => definitive_same) (union_map_empty.mp hk)
    refine ⟨hout hs, union_map_empty.mpr fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (hs.get (hs.length_eq ▸ hi) hi).2.2
  · have hveto : ∀ a ∈ readUntil Reading.Definitive ops, (∃ r, a.outcome = .veto r) →
        a.askedKeys = ∅ ∨ a.openKeys = ∅ →
        ∃ r, strictOut (readUntil Reading.Definitive ops') f' = .veto r := by
      intro a ha hv hk
      rcases h.reads a ha with ⟨a', ha', hs⟩ | ⟨a', ha', hd⟩
      · refine strictOut_vetoes ha' ?_
        rcases hk with hk | hk
        · exact hs.2 hv hk
        · exact SameOut.vetoes (hs.1 hk).1 hv
      · exact strictOut_vetoes ha' (definitive_vetoes hd)
    by_cases hd : ∃ a ∈ readUntil Reading.Definitive ops, a.Definitive
    · obtain ⟨a, ha, hda⟩ := hd
      exact hveto a ha (definitive_vetoes hda) (.inr hda.1)
    · rw [ite_eq_right hd, union_map_empty] at hA
      by_cases hv : ∃ a ∈ readUntil Reading.Definitive ops, ∃ r, a.outcome = .veto r
      · obtain ⟨a, ha, r, hr⟩ := hv
        refine hveto a ha ⟨r, hr⟩ (.inl ?_)
        have := hA a ha
        unfold Reading.askOrOpen at this
        rw [hr] at this
        exact this
      · refine SameOut.vetoes (hout (h.same (fun _ _ => definitive_same) fun a ha => ?_)) hr
        have := hA a ha
        unfold Reading.askOrOpen at this
        cases ho : a.outcome with
        | value v => rw [ho] at this; exact this
        | veto r => exact absurd ⟨a, ha, r, ho⟩ hv

/-- `strict`: only the operands that both read are known. -/
theorem strict_stable {ops ops' : List Reading} {f f' : List Val → Out}
    (hn : ops.length = ops'.length)
    (h : ∀ (i : Nat) a a', i < (readUntil Reading.Definitive ops).length →
      i < (readUntil Reading.Definitive ops').length →
      ops[i]? = some a → ops'[i]? = some a' → Stable F F' a a')
    (hf : ∀ vs vs', vs.length = ops.length → vs'.length = ops'.length →
      List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    Stable F F' (strict ops f) (strict ops' f') :=
  strict_stable_walked (walked hn h) hf

/-! ## Junctions -/

theorem absorbs_same {β : Bool} {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    a.Absorbs β ↔ a'.Absorbs β := SameOut.boolean_iff h β

theorem decides_same {β : Bool} {a a' : Reading} (h : SameReading F F' a a') :
    a.Decides β ↔ a'.Decides β := by
  unfold Reading.Decides Reading.Settled
  rw [absorbs_same h.1]
  simp [h.2.1, h.2.2]

theorem junctionOut_same {β : Bool} {ops ops' : List Reading}
    (h : List.Forall₂ (SameReading F F') ops ops') :
    SameOut F F' (junctionOut β ops) (junctionOut β ops') := by
  have habs : (∃ a ∈ ops, a.Absorbs β) ↔ ∃ a ∈ ops', a.Absorbs β := by
    induction h with
    | nil => simp
    | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp, ih, absorbs_same h.1]
  have hwhy := filterMap_same h (R := SameWhy F F') (f := Reading.why?) fun _ _ => why_same
  unfold junctionOut
  by_cases ha : ∃ a ∈ ops, a.Absorbs β
  · rw [ite_eq_left ha, ite_eq_left (habs.mp ha)]
    exact .value .boolean
  · rw [ite_eq_right ha, ite_eq_right fun c => ha (habs.mpr c)]
    generalize ops.filterMap Reading.why? = A at hwhy
    generalize ops'.filterMap Reading.why? = B at hwhy
    cases hwhy with
    | nil => exact .value .boolean
    | cons h _ => exact .veto h

/-- A settled junction that no operand decides reads every operand, in both answers. -/
theorem junction_reads {β : Bool} {ops ops' : List Reading}
    (h : Walked F F' (Reading.Decides β) ops ops') (hk : (junction β ops).openKeys = ∅) :
    ((∃ a ∈ readUntil (Reading.Decides β) ops, a.Decides β) ∧
      ∃ a' ∈ readUntil (Reading.Decides β) ops', a'.Decides β) ∨
    ((¬ ∃ a ∈ readUntil (Reading.Decides β) ops, a.Decides β) ∧
      (¬ ∃ a' ∈ readUntil (Reading.Decides β) ops', a'.Decides β) ∧
      readUntil (Reading.Decides β) ops = ops ∧ readUntil (Reading.Decides β) ops' = ops' ∧
      List.Forall₂ (SameReading F F') ops ops') := by
  by_cases hd : ∃ a ∈ readUntil (Reading.Decides β) ops, a.Decides β
  · refine .inl ⟨hd, ?_⟩
    obtain ⟨a, ha, hda⟩ := hd
    rcases h.reads a ha with ⟨a', ha', hs⟩ | h'
    · exact ⟨a', ha', (decides_same (hs.same hda.1)).mp hda⟩
    · exact h'
  · right
    simp only [junction] at hk
    rw [ite_eq_right hd, open_analysis] at hk
    have hs := h.same (fun _ _ => decides_same) (union_map_empty.mp hk)
    have hd' : ¬ ∃ a' ∈ readUntil (Reading.Decides β) ops', a'.Decides β := by
      rintro ⟨a, ha, c⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' := hs.length_eq ▸ hi
      exact hd ⟨_, List.getElem_mem hi', (decides_same (hs.get hi' hi)).mpr c⟩
    have e := readUntil_all fun a ha c => hd ⟨a, ha, c⟩
    have e' := readUntil_all fun a ha c => hd' ⟨a, ha, c⟩
    exact ⟨hd, hd', e, e', by rw [e, e'] at hs; exact hs⟩

theorem junction_stable_walked {β : Bool} {ops ops' : List Reading}
    (h : Walked F F' (Reading.Decides β) ops ops') :
    Stable F F' (junction β ops) (junction β ops') := by
  have first : (junction β ops).openKeys = ∅ → SameOut F F' (junction β ops).outcome
      (junction β ops').outcome ∧ (junction β ops').openKeys = ∅ := by
    intro hk
    rcases junction_reads h hk with ⟨hd, hd'⟩ | ⟨hd, hd', e, e', hs⟩
    · simp only [junction]
      rw [ite_eq_left hd, ite_eq_left hd']
      exact ⟨.value .boolean, rfl⟩
    · simp only [junction]
      rw [ite_eq_right hd, ite_eq_right hd', e, e']
      simp only [outcome_analysis, open_analysis]
      refine ⟨junctionOut_same hs, union_map_empty.mpr fun a ha => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact (hs.get (hs.length_eq ▸ hi) hi).2.2
  refine ⟨first, fun hr hA => ?_⟩
  refine SameOut.vetoes (first ?_).1 hr
  simp only [junction] at hr hA ⊢
  split at hr
  · simp at hr
  · rename_i hd
    rw [ite_eq_right hd] at hA ⊢
    rw [open_analysis]
    rw [outcome_analysis] at hr
    rw [asked_analysis _ _ hr] at hA
    exact hA

/-- `junction`: only the operands that both read are known. -/
theorem junction_stable {β : Bool} {ops ops' : List Reading} (hn : ops.length = ops'.length)
    (h : ∀ (i : Nat) a a', i < (readUntil (Reading.Decides β) ops).length →
      i < (readUntil (Reading.Decides β) ops').length →
      ops[i]? = some a → ops'[i]? = some a' → Stable F F' a a') :
    Stable F F' (junction β ops) (junction β ops') := junction_stable_walked (walked hn h)

/-! ## Choices -/

/-- Whether a branch with this condition reads its body. -/
def ReadsBody (c : Reading) : Prop := c.Settled → c.outcome = .value (.boolean true)

/-- Whether a branch with this condition reads its continuation. -/
def ReadsRest (c : Reading) : Prop :=
  c.Settled → ∃ v, c.outcome = .value v ∧ v ≠ .boolean true

theorem readsBody_same {c c' : Reading} (h : SameReading F F' c c') :
    ReadsBody c ↔ ReadsBody c' := by
  simp only [ReadsBody, Reading.Settled, h.2.1, h.2.2, forall_const]
  exact SameOut.boolean_iff h.1 true

theorem readsRest_same {c c' : Reading} (h : SameReading F F' c c') :
    ReadsRest c ↔ ReadsRest c' := by
  simp only [ReadsRest, Reading.Settled, h.2.1, h.2.2, forall_const]
  have ho := h.1
  cases ho with
  | value hv =>
    simp only [Out.value.injEq, exists_eq_left', ne_eq, SameVal.boolean_iff hv true]
  | veto hr => simp

theorem branch_true {c b d : Reading} (hk : c.Settled) (h : c.outcome = .value (.boolean true)) :
    branch c b d = b := by simp [branch, hk, h]

theorem branch_rest {c b d : Reading} (hk : c.Settled) {v : Val} (h : c.outcome = .value v)
    (hv : v ≠ .boolean true) : branch c b d = d := by
  unfold branch
  rw [ite_eq_left hk, h]
  split
  · simp_all
  · rfl
  · simp_all

theorem branch_veto {c b d : Reading} (hk : c.Settled) {r : Why} (h : c.outcome = .veto r) :
    branch c b d = fixed r := by simp [branch, hk, h]

/-- What the condition of a branch decides. -/
theorem branch_cases (o : Out) : o = .value (.boolean true) ∨
    (∃ v, o = .value v ∧ v ≠ .boolean true) ∨ ∃ r, o = .veto r := by
  cases o with
  | veto r => exact .inr (.inr ⟨r, rfl⟩)
  | value v =>
    by_cases h : v = .boolean true
    · exact .inl (by rw [h])
    · exact .inr (.inl ⟨v, rfl, h⟩)

/-- When neither continuation of a branch can yield a value, the branch vetoes. -/
theorem branch_vetoes {c b d : Reading} (hb : ReadsBody c → ∃ r, b.outcome = .veto r)
    (hd : ReadsRest c → ∃ r, d.outcome = .veto r) : ∃ r, (branch c b d).outcome = .veto r := by
  by_cases hk : c.Settled
  · rcases branch_cases c.outcome with h | ⟨v, h, hv⟩ | ⟨r, h⟩
    · rw [branch_true hk h]
      exact hb fun _ => h
    · rw [branch_rest hk h hv]
      exact hd fun _ => ⟨v, h, hv⟩
    · rw [branch_veto hk h]
      exact ⟨r, rfl⟩
  · unfold branch
    rw [ite_eq_right hk, outcome_analysis]
    split
    · exact hb fun c => absurd c hk
    · exact hd fun c => absurd c hk
    · exact ⟨_, rfl⟩

/-- `branch`: the body and the continuation are known when both answers read them. -/
theorem branch_stable {c c' b b' d d' : Reading} (hc : Stable F F' c c')
    (hb : ReadsBody c → ReadsBody c' → Stable F F' b b')
    (hd : ReadsRest c → ReadsRest c' → Stable F F' d d') :
    Stable F F' (branch c b d) (branch c' b' d') := by
  by_cases hk : c.Settled
  · have hs := hc.same hk
    have hk' : c'.Settled := hs.2.2
    rcases branch_cases c.outcome with h | ⟨v, h, hv⟩ | ⟨r, h⟩
    · have h' := (SameOut.boolean_iff hs.1 true).mp h
      rw [branch_true hk h, branch_true hk' h']
      exact hb (fun _ => h) fun _ => h'
    · obtain ⟨v', h', hsv⟩ := SameOut.hasValue hs.1 h
      have hv' : v' ≠ .boolean true := fun e => hv ((SameVal.boolean_iff hsv true).mpr e)
      rw [branch_rest hk h hv, branch_rest hk' h' hv']
      exact hd (fun _ => ⟨v, h, hv⟩) fun _ => ⟨v', h', hv'⟩
    · obtain ⟨r', h', hw⟩ := SameOut.hasWhy hs.1 h
      rw [branch_veto hk h, branch_veto hk' h']
      exact fixed_stable hw
  · constructor
    · intro ho
      simp only [branch] at ho
      rw [ite_eq_right hk, open_analysis, Set.union_empty_iff, Set.union_empty_iff] at ho
      exact absurd ho.1.1 hk
    · intro hr hA
      unfold branch at hr hA
      rw [ite_eq_right hk] at hr hA
      rw [outcome_analysis] at hr
      rw [asked_analysis _ _ hr] at hA
      split at hA
      · rw [Set.union_empty_iff, Set.union_empty_iff] at hA
        exact absurd hA.1.1 hk
      · rename_i hy
        simp only [Reading.CanYield, not_or, not_not] at hy
        have veto_of : ∀ x : Reading, ¬ x.isValue → ∃ r, x.outcome = .veto r := by
          intro x hx
          cases ho : x.outcome with
          | veto r => exact ⟨r, rfl⟩
          | value v => exact absurd ⟨v, ho⟩ hx
        refine branch_vetoes (fun h' => ?_) fun h' => ?_
        · exact (hb (fun c => absurd c hk) h').2 (veto_of b hy.1.1) hy.1.2
        · exact (hd (fun c => absurd c hk) h').2 (veto_of d hy.2.1) hy.2.2

/-! ## Predicates -/

theorem check_stable {r r' : Why} {a a' : Reading} (hr : SameWhy F F' r r')
    (h : Stable F F' a a') : Stable F F' (check r a) (check r' a') := by
  unfold check
  constructor
  · intro hk
    have hk' : a.openKeys = ∅ := by split at hk <;> exact hk
    obtain ⟨ho, ho'⟩ := h.1 hk'
    by_cases hf : a.outcome = .value (.boolean false)
    · rw [ite_eq_left hf, ite_eq_left ((SameOut.boolean_iff ho false).mp hf)]
      exact ⟨.veto hr, ho'⟩
    · rw [ite_eq_right hf, ite_eq_right fun c => hf ((SameOut.boolean_iff ho false).mpr c)]
      exact ⟨ho, ho'⟩
  · intro hv hA
    by_cases hf : a.outcome = .value (.boolean false)
    · rw [ite_eq_left hf] at hA
      rw [ite_eq_left ((SameOut.boolean_iff (h.1 hA).1 false).mp hf)]
      exact ⟨r', rfl⟩
    · rw [ite_eq_right hf] at hv hA
      split
      · exact ⟨r', rfl⟩
      · exact h.2 hv hA

/-- 7.8: an analysis that is refined. -/
def Refined (a : Reading) (checks : Val → List Reading → Prop) (empty : Prop) (b : Reading) :
    Prop :=
  (((∀ v, a.outcome ≠ .value v) ∨ empty) ∧ b = a) ∨
    ∃ v cs, a.outcome = .value v ∧ ¬ empty ∧ checks v cs ∧ b = dependent a (strict cs fun _ => .value v)

/-- `refine`: the checks are known when the first analysis is a settled value. -/
theorem refined_stable {a a' b b' : Reading} {checks checks' : Val → List Reading → Prop}
    {empty : Prop} (ha : Stable F F' a a') (hb : Refined a checks empty b)
    (hb' : Refined a' checks' empty b')
    (h : ∀ v v' cs cs', SameReading F F' a a' → a.outcome = .value v → a'.outcome = .value v' →
      SameVal F F' v v' → checks v cs → checks' v' cs' → Walked F F' Reading.Definitive cs cs') :
    Stable F F' b b' := by
  rcases hb with ⟨hn, rfl⟩ | ⟨v, cs, hv, he, hcs, rfl⟩
  · rcases hb' with ⟨-, rfl⟩ | ⟨v', cs', hv', he', -, rfl⟩
    · exact ha
    · rcases hn with hn | hn
      · refine head_stable ha (fun hk => ?_) fun _ ⟨r, hr⟩ => ?_
        · have := (ha.1 hk).1
          rw [hv'] at this
          generalize ho : b.outcome = o at this
          cases this
          exact absurd ho (hn _)
        · rw [hv'] at hr
          cases hr
      · exact absurd hn he'
  · refine dependent_stable fun hk => ?_
    have hs := ha.same hk
    obtain ⟨v', hv', hsv⟩ := SameOut.hasValue hs.1 hv
    rcases hb' with ⟨hn, -⟩ | ⟨w, cs', hw, -, hcs', rfl⟩
    · rcases hn with hn | hn
      · exact absurd hv' (hn v')
      · exact absurd hn he
    · rw [hv'] at hw
      cases hw
      exact ⟨a', _, rfl, hs.2.2, strict_stable_walked (h v v' cs cs' hs hv hv' hsv hcs hcs')
        fun _ _ _ _ _ => .value hsv⟩

end Lemma.Stability
