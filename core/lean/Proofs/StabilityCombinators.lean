import Proofs.Basic
import Specification.Stability

/-! Stability of analyses (`CORE.md` 12, theorem 7): every combinator keeps it, and what is made of
the same values is the same outcome. -/

open Aeneas Aeneas.Std

namespace Lemma.Stability

open evaluation.values evaluation.answer ir.program evaluation.request planning.operators planning planning.rejections planning.layout Specification Proofs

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
    generalize a.outcome = o at ho
    generalize a'.outcome = o' at ho
    cases ho <;> exact .value .boolean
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

/-- A head, and what is computed from what `get` finds in it, when it finds something. -/
def Headed {H : Type} (get : Reading → Option H) (D : H → Reading → Prop) (a c : Reading) : Prop :=
  match get a with
  | none => c = a
  | some w => ∃ b, D w b ∧ c = dependent a b

theorem Headed.none {H : Type} {get : Reading → Option H} {D : H → Reading → Prop} {a c : Reading}
    (h : Headed get D a c) (hg : get a = none) : c = a := by
  unfold Headed at h
  rw [hg] at h
  exact h

theorem Headed.some {H : Type} {get : Reading → Option H} {D : H → Reading → Prop} {a c : Reading}
    {w : H} (h : Headed get D a c) (hg : get a = some w) : ∃ b, D w b ∧ c = dependent a b := by
  unfold Headed at h
  rw [hg] at h
  exact h

theorem headed_stable {H : Type} {I : H → H → Prop} {get : Reading → Option H}
    {D D' : H → Reading → Prop} {a a' c c' : Reading} (ha : Stable F F' a a')
    (hveto : ∀ x : Reading, (∃ r, x.outcome = .veto r) → get x = none)
    (hget : SameOut F F' a.outcome a'.outcome → Option.Rel I (get a) (get a'))
    (hc : Headed get D a c) (hc' : Headed get D' a' c')
    (hrest : ∀ w w' b b', SameReading F F' a a' → get a = some w → get a' = some w' → I w w' →
      D w b → D' w' b' → Stable F F' b b') : Stable F F' c c' := by
  cases hg : get a with
  | none =>
    obtain rfl := hc.none hg
    refine head_stable ha (fun hk => ?_) fun _ hr => hc'.none (hveto a' hr)
    have hrel := hget (ha.1 hk).1
    rw [hg] at hrel
    generalize hg' : get a' = o at hrel
    cases hrel
    exact hc'.none hg'
  | some w =>
    obtain ⟨b, hb, rfl⟩ := hc.some hg
    refine dependent_stable fun hk => ?_
    have hrel := hget (ha.1 hk).1
    rw [hg] at hrel
    generalize hg' : get a' = o at hrel
    cases hrel with
    | some hI =>
      obtain ⟨b', hb', rfl⟩ := hc'.some hg'
      exact ⟨a', b', rfl, (ha.1 hk).2, hrest _ _ _ _ (ha.same hk) hg hg' hI hb hb'⟩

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

theorem union_empty {l : List (Set Place)} : Specification.union l = ∅ ↔ ∀ s ∈ l, s = ∅ := by
  simp only [Specification.union, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h s hs k hk => h k s hs hk, fun h k s hs hk => h s hs k hk⟩

theorem union_map_empty {l : List Reading} {f : Reading → Set Place} :
    Specification.union (l.map f) = ∅ ↔ ∀ a ∈ l, f a = ∅ := by
  rw [union_empty]
  simp

/-! ## Strict operators -/

theorem sameKeys_empty : SameKeys F F' ∅ ∅ := ⟨by simp, by simp⟩

theorem sameKeys_union {l l' : List (Set Place)} (h : List.Forall₂ (SameKeys F F') l l') :
    SameKeys F F' (Specification.union l) (Specification.union l') := by
  induction h with
  | nil => exact ⟨by simp [Specification.union], by simp [Specification.union]⟩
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
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => exact .inl ⟨rfl, rfl⟩
  | veto h =>
    cases h with
    | missing h => exact .inl ⟨rfl, rfl⟩
    | computation => exact .inr ⟨_, _, rfl, rfl, .computation⟩
    | invalidData h => exact .inr ⟨_, _, rfl, rfl, .invalidData h⟩
    | user => exact .inr ⟨_, _, rfl, rfl, .user⟩

theorem missing_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    SameKeys F F' a.missing a'.missing ∧ (a.isMissing ↔ a'.isMissing) := by
  unfold Reading.missing Reading.isMissing
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => exact ⟨sameKeys_empty, by simp⟩
  | veto h =>
    cases h with
    | missing h => exact ⟨h, by simp⟩
    | computation => exact ⟨sameKeys_empty, by simp⟩
    | invalidData h => exact ⟨sameKeys_empty, by simp⟩
    | user => exact ⟨sameKeys_empty, by simp⟩

theorem value_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    (a.value? = none ∧ a'.value? = none) ∨
      ∃ v v', a.value? = some v ∧ a'.value? = some v' ∧ SameVal F F' v v' := by
  unfold Reading.value?
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => exact .inr ⟨_, _, rfl, rfl, h⟩
  | veto h => exact .inl ⟨rfl, rfl⟩

theorem why_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    (a.why? = none ∧ a'.why? = none) ∨
      ∃ r r', a.why? = some r ∧ a'.why? = some r' ∧ SameWhy F F' r r' := by
  unfold Reading.why?
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => exact .inl ⟨rfl, rfl⟩
  | veto h => exact .inr ⟨_, _, rfl, rfl, h⟩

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
  generalize c.outcome = o at ho
  generalize c'.outcome = o' at ho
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
    (h : Stable F F' a a') : Stable F F' (Specification.check r a) (Specification.check r' a') := by
  unfold Specification.check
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
    ∃ v cs, a.outcome = .value v ∧ ¬ empty ∧ checks v cs ∧
      b = dependent a (strict cs fun _ => .value v)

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

/-! ## Values made of the same values -/

/-- The same owner in two answers. -/
def SameOwner (F F' : List Frame) : Option Usize → Option Usize → Prop :=
  Option.Rel fun w w' => Same F F' w.val w'.val

/-- A value that has no frames. -/
def Scalar : Val → Prop
  | .boolean _ => True
  | .number _ => True
  | .ratio _ => True
  | .text _ => True
  | .date _ => True
  | .time _ => True
  | _ => False

theorem scalar_same {v v' : Val} (h : SameVal F F' v v') (hs : Scalar v) : v = v' := by
  cases h <;> first | rfl | exact hs.elim

theorem scalar_refl {v : Val} (hs : Scalar v) : SameVal F F' v v := by
  cases v <;> first | exact hs.elim | constructor

theorem scalars_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs')
    (hs : ∀ v ∈ vs, Scalar v) : vs = vs' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [scalar_same h (hs _ (by simp)), ih fun v hv => hs v (List.mem_cons_of_mem _ hv)]

/-- An outcome without frames. -/
def Plain : Out → Prop
  | .value v => Scalar v ∨ ∃ a b, v = .range a b ∧ Scalar a ∧ Scalar b
  | .veto (.missing K) => K = ∅
  | .veto (.computation _) => True
  | .veto _ => False

theorem plain_refl {o : Out} (h : Plain o) : SameOut F F' o o := by
  cases o with
  | value v =>
    rcases h with h | ⟨a, b, rfl, ha, hb⟩
    · exact .value (scalar_refl h)
    · exact .value (.range (scalar_refl ha) (scalar_refl hb))
  | veto r =>
    cases r with
    | missing K =>
      obtain rfl : K = ∅ := h
      exact .veto (.missing sameKeys_empty)
    | computation m => exact .veto .computation
    | invalidData => exact h.elim
    | user => exact h.elim

/-- The kinds of numbers. -/
def Amounts (kind : ℚ → Val) : Prop := ∀ q, Scalar (kind q)

theorem amounts_number : Amounts .number := fun _ => trivial

theorem amounts_ratio : Amounts .ratio := fun _ => trivial

theorem plain_exact {kind : ℚ → Val} (hk : Amounts kind) (q : ℚ) : Plain (exact kind q) := by
  unfold exact
  split
  · exact .inl (hk q)
  · trivial

theorem plain_divided {kind : ℚ → Val} (hk : Amounts kind) (q r : ℚ) :
    Plain (divided kind q r) := by
  unfold divided
  split
  · trivial
  · exact plain_exact hk q

theorem plain_stepped {kind : ℚ → Val} (hk : Amounts kind) (f : ℚ → Int) (q r : ℚ) :
    Plain (stepped kind f q r) := by
  unfold stepped
  split
  · exact plain_exact hk _
  · trivial

/-- The plain outcomes that there are. -/
def Plains (o : Option Out) : Prop := ∀ x, o = some x → Plain x

theorem plains_refl {o : Option Out} (h : Plains o) : Option.Rel (SameOut F F') o o := by
  cases o with
  | none => exact .none
  | some x => exact .some (plain_refl (h x rfl))

theorem plains_some {x : Out} (h : Plain x) : Plains (some x) := by
  rintro y hy
  cases hy
  exact h

theorem plains_none : Plains none := by rintro _ ⟨⟩

theorem plains_arithmetic {kind : ℚ → Val} (hk : Amounts kind) (op : Operator) (a b : ℚ) :
    Plains (arithmetic kind op a b) := by
  unfold arithmetic
  split
  all_goals first
    | exact plains_some (plain_exact hk _)
    | exact plains_some (plain_divided hk _ _)
    | exact plains_some (plain_stepped hk _ _ _)
    | exact plains_some (.inl trivial)
    | exact plains_none

theorem plains_single {kind : ℚ → Val} (hk : Amounts kind) (op : Operator) (a : ℚ) :
    Plains (single kind op a) := by
  unfold single
  split
  all_goals first
    | exact plains_some (.inl (hk _))
    | exact plains_some (plain_stepped hk _ _ _)
    | exact plains_none

theorem compareVals_same {a a' b b' : Val} (ha : SameVal F F' a a') (hb : SameVal F F' b b') :
    compareVals a b = compareVals a' b' := by
  cases ha <;> cases hb <;> rfl

theorem plains_ordered (op : Operator) (o : Option Ordering) : Plains (ordered op o) := by
  intro x hx
  unfold ordered at hx
  split at hx
  · rw [Option.map_eq_some_iff] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact .inl trivial
  · rw [Option.map_eq_some_iff] at hx
    obtain ⟨b, -, rfl⟩ := hx
    trivial

theorem plain_dateOut (P : math.calendar.Date → Prop) : Plain (dateOut P) := by
  unfold dateOut
  split
  · exact .inl trivial
  · trivial

theorem plain_dateRangeOut (P : math.calendar.DateRange → Prop) : Plain (dateRangeOut P) := by
  unfold dateRangeOut
  split
  · exact .inr ⟨_, _, rfl, trivial, trivial⟩
  · trivial

theorem plain_shiftDuration (d : math.calendar.Date) (q : ℚ) : Plain (shiftDuration d q) := by
  unfold shiftDuration
  split
  · exact plain_dateOut _
  · trivial

theorem plain_shiftCalendar (d : math.calendar.Date) (q : ℚ) : Plain (shiftCalendar d q) := by
  unfold shiftCalendar
  split
  · exact plain_dateOut _
  · trivial

theorem plain_toTime (d : math.calendar.Date) : Plain (toTime d) := by
  unfold toTime
  split
  · exact .inl trivial
  · rfl

theorem plains_calendarOut (op : Operator) (d : math.calendar.Date) : Plains (calendarOut op d) := by
  unfold calendarOut
  split
  all_goals first
    | exact plains_some (plain_dateRangeOut _)
    | exact plains_some (plain_toTime _)
    | exact plains_none

theorem plain_approximated {kind : ℚ → Val} (hk : Amounts kind)
    (x : Result math.approximate.Approximation) : Plain (approximated kind x) := by
  unfold approximated
  split
  · unfold approximation
    split
    · exact .inl (hk _)
    all_goals trivial
  · rfl

theorem one_same {a : Val} {vs' : List Val} (h : List.Forall₂ (SameVal F F') [a] vs') :
    ∃ a', vs' = [a'] ∧ SameVal F F' a a' := by
  cases h with
  | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem two_same {a b : Val} {vs' : List Val} (h : List.Forall₂ (SameVal F F') [a, b] vs') :
    ∃ a' b', vs' = [a', b'] ∧ SameVal F F' a a' ∧ SameVal F F' b b' := by
  cases h with
  | cons h h' =>
    obtain ⟨b', rfl, hb⟩ := one_same h'
    exact ⟨_, b', rfl, h, hb⟩

theorem one_same' {a' : Val} {vs : List Val} (h : List.Forall₂ (SameVal F F') vs [a']) :
    ∃ a, vs = [a] ∧ SameVal F F' a a' := by
  cases h with
  | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem two_same' {a' b' : Val} {vs : List Val} (h : List.Forall₂ (SameVal F F') vs [a', b']) :
    ∃ a b, vs = [a, b] ∧ SameVal F F' a a' ∧ SameVal F F' b b' := by
  cases h with
  | cons h h' =>
    obtain ⟨b, rfl, hb⟩ := one_same' h'
    exact ⟨_, b, rfl, h, hb⟩

theorem approximates_scalars {op : Operator} {vs : List Val} (h : approximates op vs ≠ none) :
    (∀ v ∈ vs, Scalar v) ∧ Plains (approximates op vs) := by
  unfold approximates at h ⊢
  split at h
  all_goals first
    | exact absurd rfl h
    | exact ⟨by simp [Scalar], plains_some (plain_approximated amounts_number _)⟩
    | exact ⟨by simp [Scalar], plains_some (plain_approximated amounts_ratio _)⟩

theorem sameVals_symm_scalars {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs')
    (hs : ∀ v ∈ vs', Scalar v) : vs = vs' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [ih fun v hv => hs v (List.mem_cons_of_mem _ hv)]
    have := hs _ List.mem_cons_self
    cases h <;> first | rfl | exact this.elim

theorem approximates_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (approximates op vs) (approximates op vs') := by
  by_cases hn : approximates op vs = none
  · by_cases hn' : approximates op vs' = none
    · rw [hn, hn']
      exact .none
    · obtain ⟨hs, hp⟩ := approximates_scalars hn'
      obtain rfl := sameVals_symm_scalars h hs
      exact plains_refl hp
  · obtain ⟨hs, hp⟩ := approximates_scalars hn
    obtain rfl := scalars_same h hs
    exact plains_refl hp

/-- Values that a primitive on dates or ranges may be applied to, but for scalars. -/
inductive Ranged : Operator → List Val → Prop
  | spanDuration {a b} : Ranged .SpanDuration [.range (.date a) (.date b)]
  | spanCalendar {a b} : Ranged .SpanCalendar [.range (.date a) (.date b)]
  | lower {a b} : Ranged .Lower [.range a b]
  | upper {a b} : Ranged .Upper [.range a b]
  | range {a b} : Ranged .Range [a, b]
  | member {a lo hi} : Ranged .Member [a, .range lo hi]

theorem applyDates_cases {op : Operator} {vs : List Val} (h : applyDates op vs ≠ none) :
    Ranged op vs ∨ ((∀ v ∈ vs, Scalar v) ∧ Plains (applyDates op vs)) := by
  unfold applyDates at h ⊢
  split at h
  all_goals first
    | exact absurd rfl h
    | exact .inl (by constructor)
    | exact .inr ⟨by simp [Scalar], plains_some (.inl trivial)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_shiftDuration _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_shiftCalendar _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_calendarOut _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_ordered _ _⟩

theorem ranged_same {op : Operator} {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    Ranged op vs ↔ Ranged op vs' := by
  constructor
  · intro hr
    cases hr with
    | spanDuration =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanDuration
    | spanCalendar =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanCalendar
    | lower => obtain ⟨a', rfl, hv⟩ := one_same h; cases hv; exact .lower
    | upper => obtain ⟨a', rfl, hv⟩ := one_same h; cases hv; exact .upper
    | range => obtain ⟨a', b', rfl, -, -⟩ := two_same h; exact .range
    | member => obtain ⟨a', b', rfl, -, hv⟩ := two_same h; cases hv; exact .member
  · intro hr
    cases hr with
    | spanDuration =>
      obtain ⟨a', rfl, hv⟩ := one_same' h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanDuration
    | spanCalendar =>
      obtain ⟨a', rfl, hv⟩ := one_same' h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanCalendar
    | lower => obtain ⟨a', rfl, hv⟩ := one_same' h; cases hv; exact .lower
    | upper => obtain ⟨a', rfl, hv⟩ := one_same' h; cases hv; exact .upper
    | range => obtain ⟨a', b', rfl, -, -⟩ := two_same' h; exact .range
    | member => obtain ⟨a', b', rfl, -, hv⟩ := two_same' h; cases hv; exact .member

theorem range_same {a a' b b' : Val} (ha : SameVal F F' a a') (hb : SameVal F F' b b') :
    Option.Rel (SameOut F F') (applyDates .Range [a, b]) (applyDates .Range [a', b']) := by
  simp only [applyDates]
  rw [compareVals_same ha hb]
  refine .some ?_
  split
  · exact .veto .computation
  · exact .value (.range hb ha)
  · exact .value (.range ha hb)

theorem applyDates_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (applyDates op vs) (applyDates op vs') := by
  by_cases hr : Ranged op vs
  · cases hr with
    | spanDuration =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => cases h1; cases h2; exact .some (.value .number)
    | spanCalendar =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => cases h1; cases h2; exact .some (.value .number)
    | lower =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => simp only [applyDates]; exact .some (.value h1)
    | upper =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => simp only [applyDates]; exact .some (.value h2)
    | range =>
      obtain ⟨a', b', rfl, h1, h2⟩ := two_same h
      exact range_same h1 h2
    | member =>
      obtain ⟨a', b', rfl, h1, h2⟩ := two_same h
      cases h2 with
      | range h3 h4 =>
        simp only [applyDates]
        rw [compareVals_same h3 h1, compareVals_same h4 h1]
        refine .some ?_
        split
        · exact .value .boolean
        · exact .veto .computation
  · by_cases hn : applyDates op vs = none
    · by_cases hn' : applyDates op vs' = none
      · rw [hn, hn']
        exact .none
      · rcases applyDates_cases hn' with hr' | ⟨hs, hp⟩
        · exact absurd ((ranged_same h).mpr hr') hr
        · obtain rfl := sameVals_symm_scalars h hs
          exact plains_refl hp
    · rcases applyDates_cases hn with hr' | ⟨hs, hp⟩
      · exact absurd hr' hr
      · obtain rfl := scalars_same h hs
        exact plains_refl hp

theorem sameThunks_iff {ts ts' : List Thunk} :
    SameThunks F F' ts ts' ↔ List.Forall₂ (SameThunk F F') ts ts' := by
  constructor
  · intro h
    induction ts generalizing ts' with
    | nil => cases h; exact .nil
    | cons t ts ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)
  · intro h
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a b : List α} {a' b' : List β}
    (h1 : List.Forall₂ R a a') (h2 : List.Forall₂ R b b') :
    List.Forall₂ R (a ++ b) (a' ++ b') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem forall₂_take {α β : Type} {R : α → β → Prop} {a : List α} {a' : List β}
    (h : List.Forall₂ R a a') (n : Nat) : List.Forall₂ R (a.take n) (a'.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons h _ ih => cases n with
    | zero => simp
    | succ n => exact .cons h (ih n)

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {a : List α} {a' : List β}
    (h : List.Forall₂ R a a') (i : Nat) : Option.Rel R a[i]? a'[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons h _ ih => cases i with
    | zero => exact .some h
    | succ n => exact ih n

theorem forall₂_map {α β α' β' : Type} {R : α → β → Prop} {S : α' → β' → Prop} {f : α → α'}
    {g : β → β'} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (hf : ∀ x y, R x y → S (f x) (g y)) : List.Forall₂ S (a.map f) (b.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hf _ _ h) ih

theorem forall₂_reverse {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) : List.Forall₂ R a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact forall₂_append ih (.cons h .nil)

theorem forall₂_self {α : Type} {R : α → α → Prop} {l : List α} (h : ∀ x ∈ l, R x x) :
    List.Forall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem top_same {es es' : List Thunk} (h : SameThunks F F' es es') (q : ℚ) :
    SameOut F F' (top es q) (top es' q) := by
  unfold top
  split
  · exact .value (.list (sameThunks_iff.mpr (forall₂_take (sameThunks_iff.mp h) _)))
  · exact .veto .computation

theorem append_same {a a' b b' : List Thunk} (ha : SameThunks F F' a a')
    (hb : SameThunks F F' b b') : SameThunks F F' (a ++ b) (a' ++ b') :=
  sameThunks_iff.mpr (forall₂_append (sameThunks_iff.mp ha) (sameThunks_iff.mp hb))

/-- Values that a primitive on lists may be applied to. -/
inductive Listed : Operator → List Val → Prop
  | append {a b} : Listed .Append [.list a, .list b]
  | top {es q} : Listed .Top [.list es, .number q]

theorem applyPlain_cases {op : Operator} {vs : List Val} (h : applyPlain op vs ≠ none) :
    Listed op vs ∨ ((∀ v ∈ vs, Scalar v) ∧ Plains (applyPlain op vs)) := by
  unfold applyPlain at h ⊢
  split at h
  all_goals first
    | exact absurd rfl h
    | exact .inl (by constructor)
    | exact .inr ⟨by simp [Scalar], plains_some (.inl trivial)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_exact amounts_number _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_exact amounts_ratio _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_divided amounts_number _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_divided amounts_ratio _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_arithmetic amounts_number _ _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_arithmetic amounts_ratio _ _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_single amounts_number _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_single amounts_ratio _ _⟩

theorem listed_same {op : Operator} {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs')
    (hl : Listed op vs') : Listed op vs := by
  cases hl with
  | append => obtain ⟨a, b, rfl, h1, h2⟩ := two_same' h; cases h1; cases h2; exact .append
  | top => obtain ⟨a, b, rfl, h1, h2⟩ := two_same' h; cases h1; cases h2; exact .top

theorem applyPlain_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (applyPlain op vs) (applyPlain op vs') := by
  by_cases hl : Listed op vs
  · cases hl with
    | append =>
      obtain ⟨a, b, rfl, h1, h2⟩ := two_same h
      cases h1 with
      | list h1 => cases h2 with
        | list h2 => exact .some (.value (.list (append_same h1 h2)))
    | top =>
      obtain ⟨a, b, rfl, h1, h2⟩ := two_same h
      cases h1 with
      | list h1 => cases h2; exact .some (top_same h1 _)
  · by_cases hn : applyPlain op vs = none
    · by_cases hn' : applyPlain op vs' = none
      · rw [hn, hn']
        exact .none
      · rcases applyPlain_cases hn' with hl' | ⟨hs, hp⟩
        · exact absurd (listed_same h hl') hl
        · obtain rfl := sameVals_symm_scalars h hs
          exact plains_refl hp
    · rcases applyPlain_cases hn with hl' | ⟨hs, hp⟩
      · exact absurd hl' hl
      · obtain rfl := scalars_same h hs
        exact plains_refl hp

theorem or_same {a a' b b' : Option Out} (ha : Option.Rel (SameOut F F') a a')
    (hb : Option.Rel (SameOut F F') b b') : Option.Rel (SameOut F F') (a.or b) (a'.or b') := by
  cases ha with
  | none => exact hb
  | some h => exact .some h

/-! ### Indices -/

theorem keyEnd_same {v v' : Val} (h : SameVal F F' v v') : keyEnd v = keyEnd v' := by
  cases h <;> rfl

theorem keyPart_same {v v' : Val} (h : SameVal F F' v v') : keyPart v = keyPart v' := by
  cases h with
  | range h1 h2 => simp only [keyPart, keyEnd_same h1, keyEnd_same h2]
  | _ => rfl

theorem keyParts_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    vs.mapM keyPart = vs'.mapM keyPart := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons, List.mapM_cons, keyPart_same h, ih]

theorem sameEntries_iff {es es' : List (Usize × List Val)} : SameEntries F F' es es' ↔
    List.Forall₂ (fun e e' => Same F F' e.1.val e'.1.val ∧ e.2 = e'.2) es es' := by
  constructor
  · intro h
    induction es generalizing es' with
    | nil => cases h; exact .nil
    | cons e es ih => cases h with
      | cons h1 h2 => exact .cons ⟨h1, rfl⟩ (ih h2)
  · intro h
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      rename_i e e' _ _ _
      obtain ⟨i, key⟩ := e
      obtain ⟨i', key'⟩ := e'
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h2
      exact .cons h1 ih

/-- The keys of the same entries. -/
theorem sameEntries_keys {es es' : List (Usize × List Val)} (h : SameEntries F F' es es') :
    es.map (·.2) = es'.map (·.2) := by
  rw [sameEntries_iff] at h
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.2, ih]

theorem exists_key (es : List (Usize × List Val)) (P : List Val → Prop) :
    (∃ e ∈ es, P e.2) ↔ ∃ k ∈ es.map (·.2), P k := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e.2, List.mem_map_of_mem he, h⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact ⟨e, he, h⟩

theorem unordered_iff (es : List (Usize × List Val)) : Unordered es ↔
    ∃ a ∈ es.map (·.2), ∃ b ∈ es.map (·.2), compareKeys a b = none := by
  unfold Unordered
  rw [exists_key es fun a => ∃ b ∈ es, compareKeys a b.2 = none]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  exact exists_key es fun b => compareKeys a b = none

theorem distinct_iff (es : List (Usize × List Val)) : Distinct es ↔
    (es.map (·.2)).Pairwise fun a b => ¬ Conflict a b := by
  unfold Distinct
  rw [List.pairwise_map]

theorem keys_unordered {es es' : List (Usize × List Val)} (h : SameEntries F F' es es') :
    Unordered es ↔ Unordered es' := by
  rw [unordered_iff, unordered_iff, sameEntries_keys h]

theorem keys_distinct {es es' : List (Usize × List Val)} (h : SameEntries F F' es es') :
    Distinct es ↔ Distinct es' := by
  rw [distinct_iff, distinct_iff, sameEntries_keys h]

theorem entryOut_same {i i' : Usize} (key : List Val) (h : Same F F' i.val i'.val) :
    SameOut F F' (entryOut i key) (entryOut i' key) := by
  unfold entryOut
  split_ifs
  · exact .veto .computation
  · exact .value (.index (.cons h .nil))

theorem lookupOut_same {es es' : List (Usize × List Val)} (vs : List Val)
    (h : SameEntries F F' es es') : SameOut F F' (lookupOut es vs) (lookupOut es' vs) := by
  unfold lookupOut
  have hu : (∃ e ∈ es, compareKeys e.2 vs = none) ↔ ∃ e ∈ es', compareKeys e.2 vs = none := by
    rw [exists_key es fun k => compareKeys k vs = none,
      exists_key es' fun k => compareKeys k vs = none, sameEntries_keys h]
  by_cases hn : ∃ e ∈ es, compareKeys e.2 vs = none
  · rw [ite_eq_left hn, ite_eq_left (hu.mp hn)]
    exact .veto .computation
  · rw [ite_eq_right hn, ite_eq_right (mt hu.mpr hn)]
    clear hu hn
    rw [sameEntries_iff] at h
    induction h with
    | nil => exact .veto .computation
    | cons h _ ih =>
      rename_i e e' _ _ _
      rw [List.find?_cons, List.find?_cons, ← h.2]
      by_cases hm : KeyMatches e.2 vs
      · simp only [hm, decide_true]
        exact .value (.instance' h.1)
      · simp only [hm, decide_false]
        exact ih

theorem entriesOf_same {v v' : Val} (h : SameVal F F' v v') :
    SameEntries F F' (entriesOf v) (entriesOf v') := by
  cases h with
  | index h => exact h
  | _ => exact .nil

theorem allEntries_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    SameEntries F F' (vs.flatMap entriesOf) (vs'.flatMap entriesOf) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact sameEntries_iff.mpr (forall₂_append (sameEntries_iff.mp (entriesOf_same h))
      (sameEntries_iff.mp ih))

theorem uniqueOut_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (uniqueOut vs) (uniqueOut vs') := by
  have he := allEntries_same h
  unfold uniqueOut
  have hu := keys_unordered he
  have hd := keys_distinct he
  simp only
  by_cases hn : Unordered (vs'.flatMap entriesOf)
  · simp only [hu.mpr hn, hn, ite_true]
    exact .veto .computation
  · simp only [mt hu.mp hn, hn, ite_false]
    rw [decide_eq_decide.mpr hd]
    exact .value .boolean

theorem indexOut_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (indexOut vs) (indexOut vs') := by
  have he := allEntries_same h
  unfold indexOut
  have hu := keys_unordered he
  have hd := keys_distinct he
  simp only
  by_cases hn : Unordered (vs'.flatMap entriesOf)
  · simp only [hu.mpr hn, hn, ite_true]
    exact .veto .computation
  · by_cases hs : Distinct (vs'.flatMap entriesOf)
    · simp only [mt hu.mp hn, hn, hd.mpr hs, hs, ite_false, ite_true]
      exact .value (.index he)
    · simp only [mt hu.mp hn, hn, mt hd.mp hs, hs, ite_false]
      exact .veto .computation

theorem applyIndex_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (applyIndex op vs) (applyIndex op vs') := by
  cases h with
  | nil => cases op <;> exact .none
  | cons hv hs =>
    cases op with
    | Entry =>
      cases hv with
      | instance' hi =>
        simp only [applyIndex, keyParts_same hs]
        cases List.mapM keyPart _ with
        | none => exact .none
        | some key => exact .some (entryOut_same key hi)
      | _ => exact .none
    | Lookup =>
      cases hv with
      | index he =>
        simp only [applyIndex, keyParts_same hs]
        cases List.mapM keyPart _ with
        | none => exact .none
        | some key => exact .some (lookupOut_same key he)
      | _ => exact .none
    | _ => exact .none

/-- A primitive on the same values. -/
theorem apply_same (op : Operator) {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (apply op vs) (apply op vs') :=
  or_same (or_same (approximates_same op h) (or_same (applyDates_same op h) (applyPlain_same op h)))
    (applyIndex_same op h)

theorem getD_same {a a' : Option Out} (h : Option.Rel (SameOut F F') a a') :
    SameOut F F' (a.getD (.veto (.missing ∅))) (a'.getD (.veto (.missing ∅))) := by
  cases h with
  | none => exact .veto (.missing sameKeys_empty)
  | some h => exact h

theorem base_same {v v' : Val} (h : SameVal F F' v v') : SameVal F F' (base v) (base v') := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => exact .date
  | time => exact .time
  | instance' h => exact .instance' h
  | unowned => exact .number
  | owned => exact .number
  | range h1 h2 => exact .range h1 h2
  | list h => exact .list h
  | index h => exact .index h

theorem bases_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    List.Forall₂ (SameVal F F') (vs.map base) (vs'.map base) :=
  forall₂_map h fun _ _ => base_same

theorem applyBases_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (applyBases op vs) (applyBases op vs') := by
  unfold applyBases
  refine getD_same (apply_same op ?_)
  split
  · exact h
  · exact bases_same h

theorem measure_same (q : ℚ) (family : Usize) {owner owner' : Option Usize}
    (h : SameOwner F F' owner owner') :
    SameVal F F' (.measure q family owner) (.measure q family owner') := by
  cases h with
  | none => exact .unowned
  | some h => exact .owned h

theorem measured_same (family : Usize) {owner owner' : Option Usize} {o o' : Out}
    (h : SameOwner F F' owner owner') (ho : SameOut F F' o o') :
    SameOut F F' (measured family owner o) (measured family owner' o') := by
  cases ho with
  | value hv =>
    cases hv with
    | number => exact .value (measure_same _ _ h)
    | _ => exact .veto (.missing sameKeys_empty)
  | veto hr => exact .veto hr

theorem applySized_same (op : Operator) (sizing : Sizing) {owner owner' : Option Usize}
    {vs vs' : List Val} (ho : SameOwner F F' owner owner')
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (applySized op sizing owner vs) (applySized op sizing owner' vs') := by
  unfold applySized
  cases sizing with
  | Keep j =>
    simp only
    have hj := forall₂_getElem? h j.val
    generalize vs[j.val]? = x at hj
    generalize vs'[j.val]? = x' at hj
    cases hj with
    | none => exact .veto (.missing sameKeys_empty)
    | some hv =>
      cases hv with
      | unowned => exact measured_same _ .none (applyBases_same op h)
      | owned hw => exact measured_same _ (.some hw) (applyBases_same op h)
      | _ => exact .veto (.missing sameKeys_empty)
  | Fresh family e => exact measured_same _ ho (applyBases_same op h)

theorem foldOut_same (op : Operator) {v v' : Val} {vs vs' : List Val} (hv : SameVal F F' v v')
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (foldOut op v vs) (foldOut op v' vs') := by
  unfold foldOut
  have ho : SameOut F F' (.value v) (.value v') := .value hv
  generalize Out.value v = o at ho
  generalize Out.value v' = o' at ho
  induction h generalizing o o' with
  | nil => exact ho
  | cons h _ ih =>
    refine ih _ _ ?_
    cases ho with
    | value ha => exact getD_same (apply_same op (.cons ha (.cons h .nil)))
    | veto hr => exact .veto hr

theorem amount_same (kind : Amount) (q : ℚ) : SameVal F F' (amount kind q) (amount kind q) := by
  cases kind
  · exact .number
  · exact .ratio

theorem sumOut_same (total : Total) {owner owner' : Option Usize} {vs vs' : List Val}
    (ho : SameOwner F F' owner owner') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (sumOut total owner vs) (sumOut total owner' vs') := by
  cases total with
  | Amount kind => exact foldOut_same .Add (amount_same kind 0) h
  | Loose family => exact measured_same _ ho (foldOut_same .Add .number (bases_same h))
  | Owned family e => exact measured_same _ ho (foldOut_same .Add .number (bases_same h))

theorem productOut_same (kind : Amount) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (if vs = [] then .veto (.computation .ListEmpty)
        else foldOut .Multiply (amount kind 1) vs)
      (if vs' = [] then .veto (.computation .ListEmpty)
        else foldOut .Multiply (amount kind 1) vs') := by
  cases h with
  | nil => exact .veto .computation
  | cons h1 h2 => exact foldOut_same .Multiply (amount_same kind 1) (.cons h1 h2)

/-- The same key and element in two answers. -/
def SameKeyed (F F' : List Frame) (x x' : Val × Thunk) : Prop :=
  SameVal F F' x.1 x'.1 ∧ SameThunk F F' x.2 x'.2

theorem zip_same {vs vs' : List Val} {es es' : List Thunk}
    (h : List.Forall₂ (SameVal F F') vs vs') (he : SameThunks F F' es es') :
    List.Forall₂ (SameKeyed F F') (vs.zip es) (vs'.zip es') := by
  rw [sameThunks_iff] at he
  induction h generalizing es es' with
  | nil => exact .nil
  | cons h _ ih => cases he with
    | nil => exact .nil
    | cons h1 h2 => exact .cons ⟨h, h1⟩ (ih h2)

theorem insertElement_same (descending : Bool) {x x' : Val × Thunk} {l l' : List (Val × Thunk)}
    (hx : SameKeyed F F' x x') (h : List.Forall₂ (SameKeyed F F') l l') :
    List.Forall₂ (SameKeyed F F') (insertElement descending x l)
      (insertElement descending x' l') := by
  induction h with
  | nil => exact .cons hx .nil
  | @cons y y' _ _ h hl ih =>
    unfold insertElement
    rw [compareVals_same hx.1 h.1]
    by_cases hc : compareVals x'.1 y'.1 = some (if descending then Ordering.gt else .lt)
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact .cons hx (.cons h hl)
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact .cons h ih

theorem sortElements_same (descending : Bool) {es es' : List Thunk} {vs vs' : List Val}
    (he : SameThunks F F' es es') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameThunks F F' (sortElements descending es vs) (sortElements descending es' vs') := by
  unfold sortElements
  rw [sameThunks_iff]
  refine forall₂_map (R := SameKeyed F F') ?_ fun _ _ h => h.2
  have key : ∀ {l l' s s' : List (Val × Thunk)}, List.Forall₂ (SameKeyed F F') l l' →
      List.Forall₂ (SameKeyed F F') s s' → List.Forall₂ (SameKeyed F F')
        (l.foldl (fun sorted x => insertElement descending x sorted) s)
        (l'.foldl (fun sorted x => insertElement descending x sorted) s') := by
    intro l l' s s' hl hs
    induction hl generalizing s s' with
    | nil => exact hs
    | cons h _ ih => exact ih (insertElement_same descending h hs)
  exact key (zip_same h he) .nil

theorem unordered_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    (∃ a ∈ vs, ∃ b ∈ vs, compareVals a b = none) ↔
      ∃ a ∈ vs', ∃ b ∈ vs', compareVals a b = none := by
  have get : ∀ (i j : Nat) a b a' b', vs[i]? = some a → vs[j]? = some b → vs'[i]? = some a' →
      vs'[j]? = some b' → compareVals a b = compareVals a' b' := by
    intro i j a b a' b' h1 h2 h3 h4
    have e1 := forall₂_getElem? h i
    have e2 := forall₂_getElem? h j
    rw [h1, h3] at e1
    rw [h2, h4] at e2
    cases e1 with
    | some e1 => cases e2 with
      | some e2 => exact compareVals_same e1 e2
  constructor
  · rintro ⟨a, ha, b, hb, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hi' := h.length_eq ▸ hi
    have hj' := h.length_eq ▸ hj
    refine ⟨_, List.getElem_mem hi', _, List.getElem_mem hj', ?_⟩
    rw [← get i j _ _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
      (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')]
    exact hn
  · rintro ⟨a, ha, b, hb, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hi' := h.length_eq ▸ hi
    have hj' := h.length_eq ▸ hj
    refine ⟨_, List.getElem_mem hi', _, List.getElem_mem hj', ?_⟩
    rw [get i j _ _ _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)]
    exact hn

theorem sortOut_same (descending : Bool) {es es' : List Thunk} {vs vs' : List Val}
    (he : SameThunks F F' es es') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (sortOut descending es vs) (sortOut descending es' vs') := by
  unfold sortOut
  by_cases hu : ∃ a ∈ vs, ∃ b ∈ vs, compareVals a b = none
  · rw [ite_eq_left hu, ite_eq_left ((unordered_same h).mp hu)]
    exact .veto .computation
  · rw [ite_eq_right hu, ite_eq_right fun c => hu ((unordered_same h).mpr c)]
    exact .value (.list (sortElements_same descending he h))

theorem keepElements_same {es es' : List Thunk} {vs vs' : List Val}
    (he : SameThunks F F' es es') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameThunks F F' (keepElements es vs) (keepElements es' vs') := by
  unfold keepElements
  rw [sameThunks_iff]
  refine forall₂_map (R := SameKeyed F F') ?_ fun _ _ h => h.2
  have hz := zip_same h he
  generalize vs.zip es = l at hz
  generalize vs'.zip es' = l' at hz
  induction hz with
  | nil => exact .nil
  | @cons x x' _ _ h _ ih =>
    have hb := SameVal.boolean_iff h.1 true
    by_cases hx : x.1 = .boolean true
    · simp only [List.filter_cons, hx, hb.mp hx, decide_true, ite_true]
      exact .cons h ih
    · simp only [List.filter_cons, hx, mt hb.mpr hx, decide_false, Bool.false_eq_true, ite_false]
      exact ih

/-! ### Measures and request values -/

theorem inUnit_same (family : Usize) {owner owner' : Option Usize} (n scale : ℚ)
    (h : SameOwner F F' owner owner') :
    SameOut F F' (inUnit family owner n scale) (inUnit family owner' n scale) := by
  unfold inUnit
  split
  · split
    · exact .value (measure_same _ _ h)
    · exact .veto .computation
  · exact .veto .computation

theorem magnitudeIn_same (q scale : ℚ) :
    SameOut F F' (magnitudeIn q scale) (magnitudeIn q scale) := by
  unfold magnitudeIn
  split
  · split
    · exact .value .number
    · exact .veto .computation
  · exact .veto .computation

theorem scaleOf_same (p : Program) (family : Usize) (units : List Usize) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    scaleOf p family units vs = scaleOf p family units vs' := by
  have key : ∀ u, Option.Rel (fun x x' : Usize × Val => SameVal F F' x.2 x'.2)
      ((units.zip vs).find? (fun x => x.1 = u)) ((units.zip vs').find? (fun x => x.1 = u)) := by
    intro u
    induction h generalizing units with
    | nil => simp
    | cons h _ ih => cases units with
      | nil => exact .none
      | cons w units =>
        rw [List.zip_cons_cons, List.zip_cons_cons, List.find?_cons, List.find?_cons]
        by_cases hw : w = u
        · simp only [hw, decide_true]
          exact .some h
        · simp only [hw, decide_false]
          exact ih units
  funext u
  unfold scaleOf
  split
  · split
    · rfl
    · have hk := key u
      generalize (units.zip vs).find? (fun x => x.1 = u) = x at hk
      generalize (units.zip vs').find? (fun x => x.1 = u) = x' at hk
      cases hk with
      | none => rfl
      | @some y y' h =>
        obtain ⟨y1, y2⟩ := y
        obtain ⟨z1, z2⟩ := y'
        simp only at h
        cases h <;> rfl
  · rfl

/-- Two readers of one request value. -/
structure SameReader (F F' : List Frame) (x x' : Reader) : Prop where
  family : x.family = x'.family
  owner : SameOwner F F' x.owner x'.owner
  scale : x.scale = x'.scale
  offset : x.offset = x'.offset

theorem reader_same {family : Usize} {owner owner' : Option Usize} {scale : Usize → ℚ}
    {offset : I64} (h : SameOwner F F' owner owner') :
    SameReader F F' ⟨family, owner, scale, offset⟩ ⟨family, owner', scale, offset⟩ :=
  ⟨rfl, h, rfl, rfl⟩

theorem givenEnd_same {x x' : Reader} (h : SameReader F F' x x') (g : GivenEnd) :
    SameOut F F' (givenEnd x g) (givenEnd x' g) := by
  cases g with
  | Number r => exact .value .number
  | Ratio r => exact .value .ratio
  | Date d => simp only [givenEnd, h.offset]; exact .value .date
  | Time t => simp only [givenEnd, h.offset]; exact .value .time
  | Magnitude n u => simp only [givenEnd, h.family, h.scale]; exact inUnit_same _ _ _ h.owner

theorem rangeOut_same {a a' b b' : Out} (ha : SameOut F F' a a') (hb : SameOut F F' b b') :
    SameOut F F' (rangeOut a b) (rangeOut a' b') := by
  cases ha with
  | value ha => cases hb with
    | value hb => exact getD_same (range_same ha hb)
    | veto hb => exact .veto hb
  | veto ha => exact .veto ha

theorem givenItem_same {x x' : Reader} (h : SameReader F F' x x') (g : GivenItem) :
    SameOut F F' (givenItem x g) (givenItem x' g) := by
  cases g with
  | Boolean b => exact .value .boolean
  | Number r => exact .value .number
  | Ratio r => exact .value .ratio
  | Text t => exact .value .text
  | Date d => simp only [givenItem, h.offset]; exact .value .date
  | Time t => simp only [givenItem, h.offset]; exact .value .time
  | Magnitude n u => simp only [givenItem, h.family, h.scale]; exact inUnit_same _ _ _ h.owner
  | Range a b => exact rangeOut_same (givenEnd_same h a) (givenEnd_same h b)

theorem listOut_same {os os' : List Out} (h : List.Forall₂ (SameOut F F') os os') :
    SameOut F F' (listOut os) (listOut os') := by
  unfold listOut
  have h1 : Option.Rel (SameWhy F F')
      (os.findSome? fun o => match o with | .veto r => some r | .value _ => none)
      (os'.findSome? fun o => match o with | .veto r => some r | .value _ => none) := by
    induction h with
    | nil => exact .none
    | cons h _ ih => cases h with
      | value h => exact ih
      | veto h => exact .some h
  have h2 : SameThunks F F'
      (os.filterMap fun o => match o with | .value v => some (.ready v) | .veto _ => none)
      (os'.filterMap fun o => match o with | .value v => some (.ready v) | .veto _ => none) := by
    clear h1
    induction h with
    | nil => exact .nil
    | cons h _ ih => cases h with
      | value h => exact .cons (.ready h) ih
      | veto h => exact ih
  generalize (os.findSome? fun o => match o with | .veto r => some r | .value _ => none) = x at h1
  generalize (os'.findSome? fun o => match o with | .veto r => some r | .value _ => none) = y at h1
  cases h1 with
  | none => exact .value (.list h2)
  | some h => exact .veto h

theorem givenOut_same {x x' : Reader} (h : SameReader F F' x x') (g : Given) :
    SameOut F F' (givenOut x g) (givenOut x' g) := by
  cases g with
  | Item i => exact givenItem_same h i
  | List is => exact listOut_same (forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl)
      fun i _ e => e ▸ givenItem_same h i)
  | Rows ns => exact .veto (.missing sameKeys_empty)

/-! ### What is found in outcomes -/

theorem instanceOf_veto (a : Reading) (h : ∃ r, a.outcome = .veto r) : instanceOf a = none := by
  obtain ⟨r, hr⟩ := h
  simp [instanceOf, hr]

theorem instanceOf_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    SameOwner F F' (instanceOf a) (instanceOf a') := by
  unfold instanceOf
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => cases h with
    | instance' h => exact .some h
    | _ => exact .none
  | veto h => exact .none

/-- The elements of the list that a term has as its value. -/
def listOf (a : Reading) : Option (List Thunk) :=
  match a.outcome with
  | .value (.list es) => some es
  | _ => none

theorem listOf_veto (a : Reading) (h : ∃ r, a.outcome = .veto r) : listOf a = none := by
  obtain ⟨r, hr⟩ := h
  simp [listOf, hr]

theorem listOf_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    Option.Rel (SameThunks F F') (listOf a) (listOf a') := by
  unfold listOf
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => cases h with
    | list h => exact .some h
    | _ => exact .none
  | veto h => exact .none

/-- The magnitude and the owner of the measure that a term has as its value. -/
def magnitudeOf (a : Reading) : Option (ℚ × Option Usize) :=
  match a.outcome with
  | .value (.measure q _ owner) => some (q, owner)
  | _ => none

theorem magnitudeOf_veto (a : Reading) (h : ∃ r, a.outcome = .veto r) : magnitudeOf a = none := by
  obtain ⟨r, hr⟩ := h
  simp [magnitudeOf, hr]

theorem magnitudeOf_same {a a' : Reading} (h : SameOut F F' a.outcome a'.outcome) :
    Option.Rel (fun x x' => x.1 = x'.1 ∧ SameOwner F F' x.2 x'.2) (magnitudeOf a)
      (magnitudeOf a') := by
  unfold magnitudeOf
  generalize a.outcome = o at h
  generalize a'.outcome = o' at h
  cases h with
  | value h => cases h with
    | unowned => exact .some ⟨rfl, .none⟩
    | owned h => exact .some ⟨rfl, .some h⟩
    | _ => exact .none
  | veto h => exact .none

/-! ## Places

`Known` says of two lists of reads that the places that are in both are stable. -/

/-- The places that both answers read are stable. -/
def Known (F F' : List Frame) (α α' : Analyses) (reads reads' : List (Place × Bool)) : Prop :=
  ∀ x ∈ reads, ∀ x' ∈ reads', SamePlace F F' x.1 x'.1 → Stable F F' (α x.1) (α' x'.1)

variable {α α' : Analyses}

theorem Known.mono {reads reads' more more' : List (Place × Bool)}
    (h : Known F F' α α' more more') (h1 : reads ⊆ more) (h2 : reads' ⊆ more') :
    Known F F' α α' reads reads' := fun x hx x' hx' => h x (h1 hx) x' (h2 hx')

theorem Known.tail {x x' : Place × Bool} {reads reads' : List (Place × Bool)}
    (h : Known F F' α α' (x :: reads) (x' :: reads')) : Known F F' α α' reads reads' :=
  h.mono (List.subset_cons_self _ _) (List.subset_cons_self _ _)

theorem Known.head {x x' : Place × Bool} {reads reads' : List (Place × Bool)}
    (h : Known F F' α α' (x :: reads) (x' :: reads')) (hp : SamePlace F F' x.1 x'.1) :
    Stable F F' (α x.1) (α' x'.1) := h x (by simp) x' (by simp) hp

theorem demandUntil_count (ends : Reading → Prop) (ops : List Reading) :
    (demandUntil ends ops).length = ops.length := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    unfold demandUntil
    split <;> simp [ih]

/-- An operand that is read is among the reads of its walk. -/
theorem read_of {ι : Type} {pl : ι → Place} {op : ι → Reading} {stops ends : Reading → Prop}
    {items : List ι} {i : Nat} {x : ι} (hi : i < (readUntil stops (items.map op)).length)
    (hx : items[i]? = some x) : ∃ b,
      (pl x, b) ∈ (items.map pl).zip (demandUntil ends (readUntil stops (items.map op))) := by
  have hd : i < (demandUntil ends (readUntil stops (items.map op))).length := by
    rw [demandUntil_count]; exact hi
  refine ⟨(demandUntil ends (readUntil stops (items.map op)))[i], List.mem_of_getElem? (i := i) ?_⟩
  rw [List.getElem?_zip_eq_some]
  exact ⟨by simp [hx], List.getElem?_eq_getElem hd⟩

/-- A walk of which the operands that are read in both answers are stable. -/
theorem walked_items {ι ι' : Type} {R : ι → ι' → Prop} {pl : ι → Place} {pl' : ι' → Place}
    {op : ι → Reading} {op' : ι' → Reading} {stops ends : Reading → Prop} {items : List ι}
    {items' : List ι'} (hR : List.Forall₂ R items items')
    (h : ∀ x x' b b', R x x' →
      (pl x, b) ∈ (items.map pl).zip (demandUntil ends (readUntil stops (items.map op))) →
      (pl' x', b') ∈ (items'.map pl').zip (demandUntil ends (readUntil stops (items'.map op'))) →
      Stable F F' (op x) (op' x')) :
    Walked F F' stops (items.map op) (items'.map op') := by
  refine walked (by simpa using hR.length_eq) fun i a a' hi hi' ha ha' => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha ha'
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨x', hx', rfl⟩ := ha'
  have hr := forall₂_getElem? hR i
  rw [hx, hx'] at hr
  obtain ⟨b, hb⟩ := read_of (pl := pl) (ends := ends) hi hx
  obtain ⟨b', hb'⟩ := read_of (pl := pl') (ends := ends) hi' hx'
  cases hr with
  | some hr => exact h x x' b b' hr hb hb'

theorem walked_places {stops ends : Reading → Prop} {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (walkReads α stops ends ps) (walkReads α' stops ends ps')) :
    Walked F F' stops (ps.map α) (ps'.map α') := by
  refine walked_items (pl := id) (pl' := id) (ends := ends) hs fun x x' b b' hR hx hx' => ?_
  rw [List.map_id] at hx hx'
  exact h (x, b) hx (x', b') hx' hR

/-- Places of terms in two frames that are the same. -/
theorem samePlaces {φ φ' : Usize} (h : Same F F' φ.val φ'.val) (es : List Usize) :
    List.Forall₂ (SamePlace F F') (es.map (⟨φ, ·⟩ : Usize → Place))
      (es.map (⟨φ', ·⟩ : Usize → Place)) :=
  forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl) fun _ _ e => ⟨e, h⟩

theorem strict_places {ps ps' : List Place} {f f' : List Val → Out}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (primitiveReads α ps) (primitiveReads α' ps'))
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    Stable F F' (strict (ps.map α) f) (strict (ps'.map α') f') :=
  strict_stable_walked (walked_places hs h) fun _ _ _ _ => hf _ _

theorem primitive_stable (op : Operator) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (primitiveReads α ps) (primitiveReads α' ps')) :
    Stable F F' (primitive α op ps) (primitive α' op ps') :=
  strict_places hs h fun _ _ => applyBases_same op

theorem junctionOf_stable (β : Bool) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (junctionReads α β ps) (junctionReads α' β ps')) :
    Stable F F' (junctionOf α β ps) (junctionOf α' β ps') :=
  junction_stable_walked (walked_places hs h)

/-- The reads of a choice, by what the condition of its first branch reads. -/
theorem chooseReads_cons (c b : Place) (rest : List (Place × Place)) (d : Option Place) (w : Bool) :
    ∃ v v', chooseReads α ((c, b) :: rest) d w ⊇ [(c, w)] ∧
      (ReadsBody (α c) → (b, v) ∈ chooseReads α ((c, b) :: rest) d w) ∧
      (ReadsRest (α c) → chooseReads α rest d v' ⊆ chooseReads α ((c, b) :: rest) d w) := by
  classical
  simp only [chooseReads]
  by_cases hk : (α c).Settled
  · rw [ite_eq_left hk]
    by_cases hy : (α c).outcome = .value (.boolean true)
    · rw [ite_eq_left hy]
      refine ⟨w, w, by simp, by simp, fun hr => ?_⟩
      obtain ⟨v, hv, hne⟩ := hr hk
      rw [hy] at hv
      cases hv
      exact absurd rfl hne
    · rw [ite_eq_right hy]
      refine ⟨w, w, by simp, fun hb => absurd (hb hk) hy, fun hr => ?_⟩
      rw [ite_eq_left (hr hk)]
      exact List.subset_cons_self _ _
  · rw [ite_eq_right hk]
    exact ⟨_, _, by simp, fun _ => List.mem_cons_of_mem _ List.mem_cons_self,
      fun _ => List.subset_cons_of_subset _ (List.subset_cons_self _ _)⟩

/-- The same branch in two answers. -/
def SameBranch (F F' : List Frame) (x x' : Place × Place) : Prop :=
  SamePlace F F' x.1 x'.1 ∧ SamePlace F F' x.2 x'.2

theorem choose_stable {cs cs' : List (Place × Place)} {d d' : Option Place} {w w' : Bool}
    (hs : List.Forall₂ (SameBranch F F') cs cs') (hd : Option.Rel (SamePlace F F') d d')
    (h : Known F F' α α' (chooseReads α cs d w) (chooseReads α' cs' d' w')) :
    Stable F F' (choose α cs d) (choose α' cs' d') := by
  induction hs generalizing w w' with
  | nil =>
    cases hd with
    | none => exact fixed_stable .computation
    | @some e e' hd =>
      have h1 : (e, w) ∈ chooseReads α [] (some e) w := by simp [chooseReads, endingReads]
      have h2 : (e', w') ∈ chooseReads α' [] (some e') w' := by simp [chooseReads, endingReads]
      exact h _ h1 _ h2 hd
  | @cons x x' rest rest' hx _ ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := x'
    obtain ⟨v1, v2, hc, hb, hr⟩ := chooseReads_cons (α := α) c b rest d w
    obtain ⟨v1', v2', hc', hb', hr'⟩ := chooseReads_cons (α := α') c' b' rest' d' w'
    refine branch_stable (h _ (hc List.mem_cons_self) _ (hc' List.mem_cons_self) hx.1)
      (fun h1 h2 => h _ (hb h1) _ (hb' h2) hx.2) fun h1 h2 => ih (h.mono (hr h1) (hr' h2))

/-- A settled choice reads the same places in both answers. -/
theorem choose_reads {cs cs' : List (Place × Place)} {d d' : Option Place} {w : Bool}
    (hs : List.Forall₂ (SameBranch F F') cs cs') (hd : Option.Rel (SamePlace F F') d d')
    (h : Known F F' α α' (chooseReads α cs d w) (chooseReads α' cs' d' w))
    (hk : (choose α cs d).openKeys = ∅) :
    List.Forall₂ (fun x x' => SamePlace F F' x.1 x'.1 ∧ x.2 = x'.2) (chooseReads α cs d w)
      (chooseReads α' cs' d' w) := by
  classical
  induction hs generalizing w with
  | nil =>
    cases hd with
    | none => exact .nil
    | some hd => exact .cons ⟨hd, rfl⟩ .nil
  | @cons x x' rest rest' hx _ ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := x'
    obtain ⟨-, v2, hc, -, hr⟩ := chooseReads_cons (α := α) c b rest d w
    obtain ⟨-, v2', hc', -, hr'⟩ := chooseReads_cons (α := α') c' b' rest' d' w
    have hcs := h _ (hc List.mem_cons_self) _ (hc' List.mem_cons_self) hx.1
    by_cases hck : (α c).Settled
    · have hs := hcs.same hck
      have hck' : (α' c').Settled := hs.2.2
      have hb := SameOut.boolean_iff hs.1 true
      simp only [chooseReads]
      rw [ite_eq_left hck, ite_eq_left hck']
      by_cases hy : (α c).outcome = .value (.boolean true)
      · rw [ite_eq_left hy, ite_eq_left (hb.mp hy)]
        exact .cons ⟨hx.1, rfl⟩ (.cons ⟨hx.2, rfl⟩ .nil)
      · rw [ite_eq_right hy, ite_eq_right fun c => hy (hb.mpr c)]
        have hrest := readsRest_same hs
        have e1 : ReadsRest (α c) ↔ ∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true :=
          ⟨fun h => h hck, fun h _ => h⟩
        have e2 : ReadsRest (α' c') ↔ ∃ v, (α' c').outcome = .value v ∧ v ≠ .boolean true :=
          ⟨fun h => h hck', fun h _ => h⟩
        by_cases hn : ∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true
        · have hn' := e2.mp (hrest.mp (e1.mpr hn))
          rw [ite_eq_left hn, ite_eq_left hn']
          refine .cons ⟨hx.1, rfl⟩ (ih (h.mono ?_ ?_) ?_)
          · simp only [chooseReads]
            rw [ite_eq_left hck, ite_eq_right hy, ite_eq_left hn]
            exact List.subset_cons_self _ _
          · simp only [chooseReads]
            rw [ite_eq_left hck', ite_eq_right (fun c => hy (hb.mpr c)), ite_eq_left hn']
            exact List.subset_cons_self _ _
          · obtain ⟨v, hv, hne⟩ := hn
            rw [Specification.choose, branch_rest hck hv hne] at hk
            exact hk
        · rw [ite_eq_right hn, ite_eq_right fun c => hn (e1.mp (hrest.mpr (e2.mpr c)))]
          exact .cons ⟨hx.1, rfl⟩ .nil
    · simp only [Specification.choose, branch] at hk
      rw [ite_eq_right hck, open_analysis, Set.union_empty_iff, Set.union_empty_iff] at hk
      exact absurd hk.1.1 hck

/-! ### Heads -/

theorem Known.headed {H : Type} {I : H → H → Prop} {get : Reading → Option H}
    {D D' : H → Reading → Prop} {head head' : Place} {c c' : Reading}
    {reads reads' : List (Place × Bool)} (h : Known F F' α α' reads reads')
    (hp : SamePlace F F' head head') (hr : (head, true) ∈ reads) (hr' : (head', true) ∈ reads')
    (hveto : ∀ x : Reading, (∃ r, x.outcome = .veto r) → get x = none)
    (hget : SameOut F F' (α head).outcome (α' head').outcome →
      Option.Rel I (get (α head)) (get (α' head')))
    (hc : Headed get D (α head) c) (hc' : Headed get D' (α' head') c')
    (hrest : ∀ w w' b b', SameReading F F' (α head) (α' head') → get (α head) = some w →
      get (α' head') = some w' → I w w' → D w b → D' w' b' → Stable F F' b b') :
    Stable F F' c c' :=
  headed_stable (h _ hr _ hr' hp) hveto hget hc hc' hrest

theorem force_stable {t t' : Thunk} (ht : SameThunk F F' t t')
    (h : Known F F' α α' (force α t).2 (force α' t').2) :
    Stable F F' (force α t).1 (force α' t').1 := by
  cases ht with
  | ready hv => exact settledValue_stable hv
  | @place pl pl' h1 h2 =>
    exact h (pl, true) (by simp [force]) (pl', true) (by simp [force]) ⟨h1, h2⟩

theorem follows_stable {pl pl' : Place} {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hp : SamePlace F F' pl pl') (hf : Follows α pl a reads) (hf' : Follows α' pl' a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hf'
  exact h.head hp

/-! ### Scales -/

theorem Same.scope {i i' : Nat} (h : Same F F' i i') : ∃ f f' : Frame, F[i]? = some f ∧
    F'[i']? = some f' ∧ f.scope = f'.scope := by
  cases h with
  | mk h1 h2 h3 => exact ⟨_, _, h1, h2, h3⟩

theorem ownedBy_same {p : Program} {w w' d d' : Usize} (h : Same F F' w.val w'.val)
    (hd : OwnedBy p F w d) (hd' : OwnedBy p F' w' d') : d = d' := by
  obtain ⟨f, f', h1, h2, h3⟩ := Same.scope h
  obtain ⟨g, s, e1, e2, e3⟩ := hd
  obtain ⟨g', s', e1', e2', e3'⟩ := hd'
  rw [h1] at e1
  rw [h2] at e1'
  cases e1
  cases e1'
  rw [h3, e2'] at e2
  cases e2
  rw [e3] at e3'
  exact Option.some.inj e3'

theorem definitionAt_same {p : Program} {i i' : Usize} (h : Same F F' i.val i'.val) :
    definitionAt p F i = definitionAt p F' i' := by
  obtain ⟨f, f', h1, h2, h3⟩ := Same.scope h
  simp [definitionAt, h1, h2, h3]

theorem scalePlaces_same (p : Program) (d family : Usize) (units : List Usize) {w w' : Usize}
    (h : Same F F' w.val w'.val) : List.Forall₂ (SamePlace F F') (scalePlaces p d family units w)
      (scalePlaces p d family units w') := by
  have e : ∀ w : Usize, scalePlaces p d family units w =
      (units.filterMap fun u => do
        let unit ← unitOf p family u
        match unit.scale with
        | Scale.Dynamic declarers => declarerOf declarers.val d
        | Scale.Literal _ => none).map (⟨w, ·⟩ : Usize → Place) := by
    intro w
    unfold scalePlaces
    rw [List.map_filterMap]
    congr 1
    funext u
    cases unitOf p family u with
    | none => rfl
    | some unit =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases unit.scale <;> rfl
  rw [e w, e w']
  exact samePlaces h _

theorem scaled_stable {p : Program} {d family : Usize} {units : List Usize} {w w' : Usize}
    {f f' : (Usize → ℚ) → Out} (hw : Same F F' w.val w'.val)
    (h : Known F F' α α' (scaled p α d family units w f).2 (scaled p α' d family units w' f').2)
    (hf : ∀ scale, SameOut F F' (f scale) (f' scale)) :
    Stable F F' (scaled p α d family units w f).1 (scaled p α' d family units w' f').1 := by
  refine strict_places (scalePlaces_same p d family _ hw) h fun vs vs' hvs => ?_
  rw [scaleOf_same p family _ hvs]
  exact hf _

/-! ## Specification -/

theorem headed_fst {a : Reading} {reads : List (Place × Bool)} {head : Place}
    {rest : Reading × List (Place × Bool)} (h : (a, reads) = headed α head rest) :
    a = dependent (α head) rest.1 ∧ reads = (head, true) :: rest.2 := by
  unfold headed at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- A rule with an owner path: a head that is an instance, and what is computed with it. -/
theorem owner_stable {head head' : Place} {a a' : Reading} {reads reads' : List (Place × Bool)}
    {D D' : Usize → Reading × List (Place × Bool) → Prop} (hp : SamePlace F F' head head')
    (hr : match instanceOf (α head) with
      | none => a = α head ∧ reads = [(head, true)]
      | some w => ∃ rest, D w rest ∧ (a, reads) = headed α head rest)
    (hr' : match instanceOf (α' head') with
      | none => a' = α' head' ∧ reads' = [(head', true)]
      | some w => ∃ rest, D' w rest ∧ (a', reads') = headed α' head' rest)
    (h : Known F F' α α' reads reads')
    (hrest : ∀ w w' rest rest', Same F F' w.val w'.val → D w rest → D' w' rest' →
      Known F F' α α' rest.2 rest'.2 → Stable F F' rest.1 rest'.1) : Stable F F' a a' := by
  have hc : Headed instanceOf (fun w b => ∃ rest, D w rest ∧ b = rest.1 ∧
      reads = (head, true) :: rest.2) (α head) a ∧ (head, true) ∈ reads := by
    unfold Headed
    cases hi : instanceOf (α head) with
    | none => rw [hi] at hr; exact ⟨hr.1, by simp [hr.2]⟩
    | some w =>
      rw [hi] at hr
      obtain ⟨rest, hD, he⟩ := hr
      obtain ⟨e1, e2⟩ := headed_fst he
      exact ⟨⟨rest.1, ⟨rest, hD, rfl, e2⟩, e1⟩, by simp [e2]⟩
  have hc' : Headed instanceOf (fun w b => ∃ rest, D' w rest ∧ b = rest.1 ∧
      reads' = (head', true) :: rest.2) (α' head') a' ∧ (head', true) ∈ reads' := by
    unfold Headed
    cases hi : instanceOf (α' head') with
    | none => rw [hi] at hr'; exact ⟨hr'.1, by simp [hr'.2]⟩
    | some w =>
      rw [hi] at hr'
      obtain ⟨rest, hD, he⟩ := hr'
      obtain ⟨e1, e2⟩ := headed_fst he
      exact ⟨⟨rest.1, ⟨rest, hD, rfl, e2⟩, e1⟩, by simp [e2]⟩
  refine h.headed hp hc.2 hc'.2 instanceOf_veto instanceOf_same hc.1 hc'.1 ?_
  rintro w w' b b' - - - hw ⟨rest, hD, rfl, e⟩ ⟨rest', hD', rfl, e'⟩
  subst e e'
  exact hrest w w' rest rest' hw hD hD' h.tail

theorem quantity_stable {p : Program} {place place' : Place} {q : Quantity} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : QuantityRule p F α place q a reads) (hr' : QuantityRule p F' α' place' q a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  unfold QuantityRule at hr hr'
  cases ho : q.owner with
  | none =>
    rw [ho] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact constant_stable (inUnit_same _ _ _ .none)
  | some e =>
    rw [ho] at hr hr'
    refine owner_stable (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
      (D := fun w rest => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d q.family [q.unit] w
        fun scale => inUnit q.family (some w) (rational q.number) (scale q.unit))
      (D' := fun w rest => ∃ d, OwnedBy p F' w d ∧ rest = scaled p α' d q.family [q.unit] w
        fun scale => inUnit q.family (some w) (rational q.number) (scale q.unit))
      ⟨rfl, hp⟩ ?_ ?_ h ?_
    · simp only at hr
      split at hr
      · rename_i e
        rw [e]
        exact hr
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · simp only at hr'
      split at hr'
      · rename_i e
        rw [e]
        exact hr'
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr'
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · rintro w w' rest rest' hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
      obtain rfl := ownedBy_same hw hd hd'
      exact scaled_stable hw hk fun _ => inUnit_same _ _ _ (.some hw)

theorem givenMeasure_stable {p : Program} {place place' : Place} {offset : I64} {family : Usize}
    {owner : Option Usize} {g : Given} {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : GivenMeasure p F α place offset family owner g a reads)
    (hr' : GivenMeasure p F' α' place' offset family owner g a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  unfold GivenMeasure at hr hr'
  cases owner with
  | none =>
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact constant_stable (givenOut_same (reader_same .none) _)
  | some e =>
    refine owner_stable (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
      (D := fun w rest => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d family (givenUnits g) w
        fun scale => givenOut ⟨family, some w, scale, offset⟩ g)
      (D' := fun w rest => ∃ d, OwnedBy p F' w d ∧ rest = scaled p α' d family (givenUnits g) w
        fun scale => givenOut ⟨family, some w, scale, offset⟩ g)
      ⟨rfl, hp⟩ ?_ ?_ h ?_
    · simp only at hr
      split at hr
      · rename_i e
        rw [e]
        exact hr
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · simp only at hr'
      split at hr'
      · rename_i e
        rw [e]
        exact hr'
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr'
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · rintro w w' rest rest' hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
      obtain rfl := ownedBy_same hw hd hd'
      exact scaled_stable hw hk fun _ => givenOut_same (reader_same (.some hw)) _

theorem sized_stable {place place' : Place} {op : Operator} {es : List Usize} {sizing : Sizing}
    {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : SizedRule α place op es sizing a reads)
    (hr' : SizedRule α' place' op es sizing a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  have hrest : ∀ (owner owner' : Option Usize), SameOwner F F' owner owner' →
      Known F F' α α' (primitiveReads α (es.map (⟨place.frame, ·⟩ : Usize → Place)))
        (primitiveReads α' (es.map (⟨place'.frame, ·⟩ : Usize → Place))) →
      Stable F F' (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
        (applySized op sizing owner)) (strict ((es.map (⟨place'.frame, ·⟩ : Usize → Place)).map α')
        (applySized op sizing owner')) := fun owner owner' ho hk =>
    strict_places (samePlaces hp es) hk fun _ _ => applySized_same op sizing ho
  unfold SizedRule at hr hr'
  simp only at hr hr'
  cases sizing with
  | Keep j =>
    simp only [Prod.mk.injEq] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact hrest _ _ .none h
  | Fresh family o =>
    cases o with
    | none =>
      simp only [Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨rfl, rfl⟩ := hr'
      exact hrest _ _ .none h
    | some e =>
      simp only at hr hr'
      refine owner_stable (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        (D := fun w rest => rest = (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
          (applySized op (.Fresh family (some e)) (some w)),
          primitiveReads α (es.map (⟨place.frame, ·⟩ : Usize → Place))))
        (D' := fun w rest => rest = (strict ((es.map (⟨place'.frame, ·⟩ : Usize → Place)).map α')
          (applySized op (.Fresh family (some e)) (some w)),
          primitiveReads α' (es.map (⟨place'.frame, ·⟩ : Usize → Place))))
        ⟨rfl, hp⟩ ?_ ?_ h ?_
      · split at hr
        · rename_i e
          rw [e]
          exact hr
        · rename_i e
          rw [e]
          exact ⟨_, rfl, hr⟩
      · split at hr'
        · rename_i e
          rw [e]
          exact hr'
        · rename_i e
          rw [e]
          exact ⟨_, rfl, hr'⟩
      · rintro w w' rest rest' hw rfl rfl hk
        exact hrest _ _ (.some hw) hk

theorem sumRule_stable {frame frame' : Usize} {total : Total} {ps ps' : List Place}
    (hp : Same F F' frame.val frame'.val) (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (sumRule α frame total ps).2 (sumRule α' frame' total ps').2) :
    Stable F F' (sumRule α frame total ps).1 (sumRule α' frame' total ps').1 := by
  have hrest : ∀ (owner owner' : Option Usize), SameOwner F F' owner owner' →
      Known F F' α α' (primitiveReads α ps) (primitiveReads α' ps') →
      Stable F F' (strict (ps.map α) (sumOut total owner))
        (strict (ps'.map α') (sumOut total owner')) := fun owner owner' ho hk =>
    strict_places hs hk fun _ _ => sumOut_same total ho
  cases total with
  | Amount kind => exact hrest _ _ .none h
  | Loose family => exact hrest _ _ .none h
  | Owned family e =>
    refine owner_stable (head := ⟨frame, e⟩) (head' := ⟨frame', e⟩)
      (D := fun w rest => rest = (strict (ps.map α) (sumOut (.Owned family e) (some w)),
        primitiveReads α ps))
      (D' := fun w rest => rest = (strict (ps'.map α') (sumOut (.Owned family e) (some w)),
        primitiveReads α' ps')) ⟨rfl, hp⟩ ?_ ?_ h ?_
    · simp only [sumRule]
      cases instanceOf (α ⟨frame, e⟩) with
      | none => exact ⟨rfl, rfl⟩
      | some w => exact ⟨_, rfl, rfl⟩
    · simp only [sumRule]
      cases instanceOf (α' ⟨frame', e⟩) with
      | none => exact ⟨rfl, rfl⟩
      | some w => exact ⟨_, rfl, rfl⟩
    · rintro w w' rest rest' hw rfl rfl hk
      exact hrest _ _ (.some hw) hk

/-- The same frames in two answers. -/
def SameFrames (F F' : List Frame) : List Usize → List Usize → Prop :=
  List.Forall₂ fun k k' => Same F F' k.val k'.val

theorem eachOf_stable {frame frame' : Usize} {op : ListOperator} {es es' : List Thunk}
    {ks ks' : List Usize} {body : Usize} (hp : Same F F' frame.val frame'.val)
    (he : SameThunks F F' es es') (hk : SameFrames F F' ks ks')
    (h : Known F F' α α' (eachOf α frame op es ks body).2 (eachOf α' frame' op es' ks' body).2) :
    Stable F F' (eachOf α frame op es ks body).1 (eachOf α' frame' op es' ks' body).1 := by
  have hs : List.Forall₂ (SamePlace F F') (ks.map (⟨·, body⟩ : Usize → Place))
      (ks'.map (⟨·, body⟩ : Usize → Place)) := forall₂_map hk fun _ _ h => ⟨rfl, h⟩
  cases op with
  | Map => exact settledValue_stable (.list (sameThunks_iff.mpr
      (forall₂_map hs fun _ _ h => .place h.1 h.2)))
  | Filter => exact strict_places hs h fun _ _ hvs => .value (.list (keepElements_same he hvs))
  | «Sort» descending => exact strict_places hs h fun _ _ hvs => sortOut_same descending he hvs
  | Find y => exact choose_stable (forall₂_map hk fun _ _ h => ⟨⟨rfl, h⟩, ⟨rfl, h⟩⟩) .none h
  | Junction β => exact junctionOf_stable β hs h
  | Sum total => exact sumRule_stable hp hs h
  | Product kind => exact strict_places hs h fun _ _ => productOut_same kind
  | Unique => exact strict_places hs h fun _ _ => uniqueOut_same
  | Index => exact strict_places hs h fun _ _ => indexOut_same

/-- A rule over the elements of a list. -/
theorem list_stable {head head' : Place} {a a' : Reading} {reads reads' : List (Place × Bool)}
    {D D' : List Thunk → Reading × List (Place × Bool) → Prop} (hp : SamePlace F F' head head')
    (hr : match (α head).outcome with
      | .value (.list es) => ∃ r, D es r ∧ a = dependent (α head) r.1 ∧
          reads = (head, true) :: r.2
      | _ => a = α head ∧ reads = [(head, true)])
    (hr' : match (α' head').outcome with
      | .value (.list es) => ∃ r, D' es r ∧ a' = dependent (α' head') r.1 ∧
          reads' = (head', true) :: r.2
      | _ => a' = α' head' ∧ reads' = [(head', true)])
    (h : Known F F' α α' reads reads')
    (hrest : ∀ es es' r r', SameReading F F' (α head) (α' head') →
      (α head).outcome = .value (.list es) → (α' head').outcome = .value (.list es') →
      SameThunks F F' es es' → D es r → D' es' r' →
      Known F F' α α' r.2 r'.2 → Stable F F' r.1 r'.1) : Stable F F' a a' := by
  have outcomeOf : ∀ {x : Reading} {es : List Thunk}, listOf x = some es →
      x.outcome = .value (.list es) := by
    intro x es hx
    unfold listOf at hx
    split at hx
    · rename_i e; cases hx; exact e
    · cases hx
  have hc : ∀ {α : Analyses} {head : Place} {a : Reading} {reads : List (Place × Bool)}
      {D : List Thunk → Reading × List (Place × Bool) → Prop},
      (match (α head).outcome with
      | .value (.list es) => ∃ r, D es r ∧ a = dependent (α head) r.1 ∧
          reads = (head, true) :: r.2
      | _ => a = α head ∧ reads = [(head, true)]) →
      Headed listOf (fun es b => ∃ r, D es r ∧ b = r.1 ∧ reads = (head, true) :: r.2) (α head) a ∧
        (head, true) ∈ reads := by
    intro α head a reads D hr
    unfold Headed listOf
    generalize α head = x at hr ⊢
    split at hr
    · obtain ⟨r, hD, e1, e2⟩ := hr
      exact ⟨⟨r.1, ⟨r, hD, rfl, e2⟩, e1⟩, by simp [e2]⟩
    · exact ⟨hr.1, by simp [hr.2]⟩
  refine h.headed hp (hc hr).2 (hc hr').2 listOf_veto listOf_same (hc hr).1 (hc hr').1 ?_
  rintro es es' b b' hs hes hes' hI ⟨r, hD, rfl, e⟩ ⟨r', hD', rfl, e'⟩
  subst e e'
  exact hrest es es' r r' hs (outcomeOf hes) (outcomeOf hes') hI hD hD' h.tail

/-- A list operator. The frames of the elements are the same when the lists are. -/
theorem each_stable {place place' : Place} {each : Each} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : EachRule F α place each a reads) (hr' : EachRule F' α' place' each a' reads')
    (hk : ∀ es es' ks ks', (α ⟨place.frame, each.list⟩).outcome = .value (.list es) →
      SameThunks F F' es es' → AreElements F ks place each.scope es →
      AreElements F' ks' place' each.scope es' → SameFrames F F' ks ks')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  refine list_stable (head := ⟨place.frame, each.list⟩) (head' := ⟨place'.frame, each.list⟩)
    (D := fun es r => ∃ ks, AreElements F ks place each.scope es ∧
      r = eachOf α place.frame each.operator es ks each.body)
    (D' := fun es r => ∃ ks, AreElements F' ks place' each.scope es ∧
      r = eachOf α' place'.frame each.operator es ks each.body) ⟨rfl, hp⟩ ?_ ?_ h ?_
  · unfold EachRule at hr
    simp only at hr
    split at hr
    · rename_i es e
      rw [e]
      obtain ⟨ks, h1, h2, h3⟩ := hr
      exact ⟨_, ⟨ks, h1, rfl⟩, h2, h3⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr
  · unfold EachRule at hr'
    simp only at hr'
    split at hr'
    · rename_i es e
      rw [e]
      obtain ⟨ks, h1, h2, h3⟩ := hr'
      exact ⟨_, ⟨ks, h1, rfl⟩, h2, h3⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr'
  · rintro es es' r r' - hlist - hes ⟨ks, h1, rfl⟩ ⟨ks', h1', rfl⟩ hk'
    exact eachOf_stable hp hes (hk es es' ks ks' hlist hes h1 h1') hk'

/-- What the end of a list is. -/
def endOf (α : Analyses) (last : Bool) (es : List Thunk) : Reading × List (Place × Bool) :=
  match (if last then es.getLast? else es.head?) with
  | some e => force α e
  | none => (fixed (.computation .ListEmpty), [])

theorem end_same {es es' : List Thunk} (last : Bool) (h : SameThunks F F' es es') :
    Option.Rel (SameThunk F F') (if last then es.getLast? else es.head?)
      (if last then es'.getLast? else es'.head?) := by
  rw [sameThunks_iff] at h
  have first : ∀ {l l' : List Thunk}, List.Forall₂ (SameThunk F F') l l' →
      Option.Rel (SameThunk F F') l.head? l'.head? := by
    intro l l' hl
    cases hl with
    | nil => exact .none
    | cons h _ => exact .some h
  cases last with
  | false => exact first h
  | true =>
    simp only [ite_true]
    rw [← List.head?_reverse, ← List.head?_reverse]
    exact first (forall₂_reverse h)

theorem end_stable {list list' : Place} {last : Bool} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : SamePlace F F' list list')
    (hr : EndRule α list last a reads) (hr' : EndRule α' list' last a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  refine list_stable (head := list) (head' := list')
    (D := fun es r => r = endOf α last es) (D' := fun es r => r = endOf α' last es)
    hp ?_ ?_ h ?_
  · unfold EndRule at hr
    split at hr
    · rename_i es e
      rw [e]
      exact ⟨_, rfl, hr⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr
  · unfold EndRule at hr'
    split at hr'
    · rename_i es e
      rw [e]
      exact ⟨_, rfl, hr'⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr'
  · rintro es es' r r' - - - hes rfl rfl hk
    have he := end_same last hes
    unfold endOf at hk ⊢
    generalize (if last then es.getLast? else es.head?) = x at he hk ⊢
    generalize (if last then es'.getLast? else es'.head?) = x' at he hk ⊢
    cases he with
    | none => exact fixed_stable .computation
    | some he => exact force_stable he hk

theorem magnitude_stable {p : Program} {place place' : Place} {m : Magnitude} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : MagnitudeRule p F α place m a reads) (hr' : MagnitudeRule p F' α' place' m a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  have hc : ∀ {F : List Frame} {α : Analyses} {place : Place} {a : Reading}
      {reads : List (Place × Bool)}, MagnitudeRule p F α place m a reads →
      Headed magnitudeOf (fun x b => ∃ rest : Reading × List (Place × Bool), b = rest.1 ∧
        reads = (⟨place.frame, m.measure⟩, true) :: rest.2 ∧
        match x.2 with
        | some w => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d m.family [m.unit] w fun scale =>
            magnitudeIn x.1 (scale m.unit)
        | none => rest = (constant (magnitudeIn x.1 (scaleOf p m.family [] [] m.unit)), []))
        (α ⟨place.frame, m.measure⟩) a ∧ (⟨place.frame, m.measure⟩, true) ∈ reads := by
    intro F α place a reads hr
    unfold MagnitudeRule at hr
    simp only at hr
    unfold Headed magnitudeOf
    split at hr
    · rename_i q f w e
      obtain ⟨d, hd, he⟩ := hr
      obtain ⟨e1, e2⟩ := headed_fst he
      rw [e]
      exact ⟨⟨_, ⟨_, rfl, e2, d, hd, rfl⟩, e1⟩, by simp [e2]⟩
    · rename_i q f e
      obtain ⟨e1, e2⟩ := headed_fst hr
      rw [e]
      exact ⟨⟨_, ⟨_, rfl, e2, rfl⟩, e1⟩, by simp [e2]⟩
    · rename_i h1 h2
      split
      · exact ⟨hr.1, by simp [hr.2]⟩
      · rename_i x e
        split at e
        · rename_i q f o e'
          cases o with
          | none => exact absurd e' (h2 q f)
          | some w => exact absurd e' (h1 q f w)
        · cases e
  refine h.headed (head := ⟨place.frame, m.measure⟩) (head' := ⟨place'.frame, m.measure⟩)
    ⟨rfl, hp⟩ (hc hr).2 (hc hr').2 magnitudeOf_veto magnitudeOf_same (hc hr).1
    (hc hr').1 ?_
  rintro ⟨q, o⟩ ⟨q', o'⟩ b b' - - - ⟨hq, ho⟩ ⟨rest, rfl, e, hb⟩ ⟨rest', rfl, e', hb'⟩
  obtain rfl : q = q' := hq
  subst e e'
  simp only at ho
  cases ho with
  | none =>
    obtain rfl := hb
    obtain rfl := hb'
    exact constant_stable (magnitudeIn_same _ _)
  | some hw =>
    obtain ⟨d, hd, rfl⟩ := hb
    obtain ⟨d', hd', rfl⟩ := hb'
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_stable hw h.tail fun _ => magnitudeIn_same _ _

theorem project_stable {p : Program} {operand operand' : Place} {label : Usize} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : SamePlace F F' operand operand')
    (hr : ProjectRule p F α operand label a reads)
    (hr' : ProjectRule p F' α' operand' label a' reads')
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  refine owner_stable (head := operand) (head' := operand')
    (D := fun w rest => ∃ definition f, definitionAt p F w = some definition ∧
      fieldOf definition label = some f ∧ rest = (α ⟨w, f.2.2⟩, [(⟨w, f.2.2⟩, true)]))
    (D' := fun w rest => ∃ definition f, definitionAt p F' w = some definition ∧
      fieldOf definition label = some f ∧ rest = (α' ⟨w, f.2.2⟩, [(⟨w, f.2.2⟩, true)]))
    hp ?_ ?_ h ?_
  · unfold ProjectRule at hr
    split at hr
    · rename_i e
      rw [e]
      exact hr
    · rename_i e
      rw [e]
      obtain ⟨definition, f, h1, h2, rfl, rfl⟩ := hr
      exact ⟨_, ⟨definition, f, h1, h2, rfl⟩, rfl⟩
  · unfold ProjectRule at hr'
    split at hr'
    · rename_i e
      rw [e]
      exact hr'
    · rename_i e
      rw [e]
      obtain ⟨definition, f, h1, h2, rfl, rfl⟩ := hr'
      exact ⟨_, ⟨definition, f, h1, h2, rfl⟩, rfl⟩
  · rintro w w' rest rest' hw ⟨definition, f, h1, h2, rfl⟩ ⟨definition', f', h1', h2', rfl⟩ hk
    rw [← definitionAt_same hw, h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact hk.head ⟨rfl, hw⟩

/-- The refinement of a parameter: what it is before its predicates is stable, and the frames of
its predicates are the same when its values are. -/
theorem refine_stable {place place' : Place} {parameter : Parameter} {r r' : Raw}
    {a a' : Reading} {reads reads' : List (Place × Bool)} (hp : SamePlace F F' place place')
    (hprov : r.reading.openKeys = ∅ → r.provided = r'.provided)
    (hr : (((∀ v, r.reading.outcome ≠ .value v) ∨ parameter.predicates.val = []) ∧
        a = r.reading ∧ reads = r.reads) ∨
      (∃ v k, r.reading.outcome = .value v ∧ parameter.predicates.val ≠ [] ∧
        IsPredicate F k place parameter.scope v ∧
        let cs : List Place := parameter.predicates.val.map fun c => ⟨k, c.condition⟩
        let checks := parameter.predicates.val.map fun c =>
          Specification.check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)
        a = dependent r.reading (strict checks fun _ => .value v) ∧
        reads = r.reads ++
          cs.zip (demandUntil Reading.Hard (readUntil Reading.Definitive checks))))
    (hr' : (((∀ v, r'.reading.outcome ≠ .value v) ∨ parameter.predicates.val = []) ∧
        a' = r'.reading ∧ reads' = r'.reads) ∨
      (∃ v k, r'.reading.outcome = .value v ∧ parameter.predicates.val ≠ [] ∧
        IsPredicate F' k place' parameter.scope v ∧
        let cs : List Place := parameter.predicates.val.map fun c => ⟨k, c.condition⟩
        let checks := parameter.predicates.val.map fun c =>
          Specification.check (refusal place' r'.provided c.message) (α' ⟨k, c.condition⟩)
        a' = dependent r'.reading (strict checks fun _ => .value v) ∧
        reads' = r'.reads ++
          cs.zip (demandUntil Reading.Hard (readUntil Reading.Definitive checks))))
    (hraw : Stable F F' r.reading r'.reading)
    (hk : ∀ k k' v v', SameVal F F' v v' → IsPredicate F k place parameter.scope v →
      IsPredicate F' k' place' parameter.scope v' → Same F F' k.val k'.val)
    (h : Known F F' α α' reads reads') : Stable F F' a a' := by
  refine refined_stable (empty := parameter.predicates.val = [])
    (checks := fun v cs => ∃ k, IsPredicate F k place parameter.scope v ∧
      cs = (parameter.predicates.val.map fun c =>
        Specification.check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)) ∧
      (parameter.predicates.val.map fun c => (⟨k, c.condition⟩ : Place)).zip
        (demandUntil Reading.Hard (readUntil Reading.Definitive cs)) ⊆ reads)
    (checks' := fun v cs => ∃ k, IsPredicate F' k place' parameter.scope v ∧
      cs = (parameter.predicates.val.map fun c =>
        Specification.check (refusal place' r'.provided c.message) (α' ⟨k, c.condition⟩)) ∧
      (parameter.predicates.val.map fun c => (⟨k, c.condition⟩ : Place)).zip
        (demandUntil Reading.Hard (readUntil Reading.Definitive cs)) ⊆ reads')
    hraw ?_ ?_ ?_
  · rcases hr with ⟨hn, e, -⟩ | ⟨v, k, hv, hne, hP, e, hreads⟩
    · exact .inl ⟨hn, e⟩
    · exact .inr ⟨v, _, hv, hne, ⟨k, hP, rfl, hreads ▸ List.subset_append_right _ _⟩, e⟩
  · rcases hr' with ⟨hn, e, -⟩ | ⟨v, k, hv, hne, hP, e, hreads⟩
    · exact .inl ⟨hn, e⟩
    · exact .inr ⟨v, _, hv, hne, ⟨k, hP, rfl, hreads ▸ List.subset_append_right _ _⟩, e⟩
  · rintro v v' cs cs' hs hv hv' hsv ⟨k, hP, rfl, hsub⟩ ⟨k', hP', rfl, hsub'⟩
    have hframe := hk k k' v v' hsv hP hP'
    refine walked_items (R := Eq) (pl := fun c : Predicate => (⟨k, c.condition⟩ : Place))
      (pl' := fun c : Predicate => (⟨k', c.condition⟩ : Place)) (ends := Reading.Hard)
      (forall₂_self fun _ _ => rfl) ?_
    rintro c _ b b' rfl hb hb'
    refine check_stable ?_ (h _ (hsub hb) _ (hsub' hb') ⟨rfl, hframe⟩)
    rw [hprov hs.2.1]
    unfold refusal
    split
    · exact .invalidData hp
    · exact .computation

/-! ### Lists of places and of instances -/

theorem places_same {ps ps' : List Place} (h : List.Forall₂ (SamePlace F F') ps ps') :
    SameVal F F' (.list (ps.map .place)) (.list (ps'.map .place)) :=
  .list (sameThunks_iff.mpr (forall₂_map h fun _ _ h => .place h.1 h.2))

theorem rows_same {is is' : List Usize} (h : SameFrames F F' is is') :
    SameVal F F' (.list (is.map fun i => .ready (.instance i)))
      (.list (is'.map fun i => .ready (.instance i))) :=
  .list (sameThunks_iff.mpr (forall₂_map h fun _ _ h => .ready (.instance' h)))

end Lemma.Stability
