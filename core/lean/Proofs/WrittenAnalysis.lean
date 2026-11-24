import Proofs.Theorems
import Proofs.Written
import Specification.WrittenAnalysis

/-! The analyses and the reads of the answers are those of `Specification/Analysis.lean`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## Keys -/

section Combinators

variable {p : Program} {request : Request} {frames : List Frame} {P : Meaning.Program}
  {σ : Meaning.Request} {α : Analyses}

theorem keys_none : WrittenKeys p request frames ∅ ∅ := by
  refine ⟨fun _ h => absurd h (Set.notMem_empty _), ?_⟩
  ext k
  constructor
  · exact fun h => absurd h (Set.notMem_empty _)
  · rintro ⟨q, hq, -⟩
    exact absurd hq (Set.notMem_empty _)

theorem keys_both {K K' : Set Place} {L L' : Set Meaning.Key}
    (h : WrittenKeys p request frames K L) (h' : WrittenKeys p request frames K' L') :
    WrittenKeys p request frames (K ∪ K') (L ∪ L') := by
  refine ⟨fun q hq => hq.elim (h.1 q) (h'.1 q), ?_⟩
  rw [h.2, h'.2]
  ext k
  constructor
  · rintro (⟨q, hq, hk⟩ | ⟨q, hq, hk⟩)
    · exact ⟨q, .inl hq, hk⟩
    · exact ⟨q, .inr hq, hk⟩
  · rintro ⟨q, hq | hq, hk⟩
    · exact .inl ⟨q, hq, hk⟩
    · exact .inr ⟨q, hq, hk⟩

theorem keys_empty {K : Set Place} {L : Set Meaning.Key} (h : WrittenKeys p request frames K L) :
    K = ∅ ↔ L = ∅ := by
  rw [h.2, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro hK k ⟨q, hq, -⟩
    exact hK q hq
  · intro hL q hq
    obtain ⟨k, hk⟩ := h.1 q hq
    exact hL k ⟨q, hq, hk⟩

theorem keys_ite {c c' : Prop} (hc : c ↔ c') [Decidable c] [Decidable c'] {K K' : Set Place}
    {L L' : Set Meaning.Key} (h : WrittenKeys p request frames K L)
    (h' : WrittenKeys p request frames K' L') :
    WrittenKeys p request frames (if c then K else K') (if c' then L else L') := by
  by_cases hp : c
  · rw [ite_eq_left hp, ite_eq_left (hc.mp hp)]
    exact h
  · rw [ite_eq_right hp, ite_eq_right fun hn => hp (hc.mpr hn)]
    exact h'

theorem union_cons (s : Set Place) (l : List (Set Place)) :
    Specification.union (s :: l) = s ∪ Specification.union l := by
  ext k
  constructor
  · rintro ⟨t, ht, hk⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl hk
    · exact .inr ⟨t, ht, hk⟩
  · rintro (hk | ⟨t, ht, hk⟩)
    · exact ⟨s, List.mem_cons_self, hk⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, hk⟩

theorem union_cons' (s : Set Meaning.Key) (l : List (Set Meaning.Key)) :
    Meaning.union (s :: l) = s ∪ Meaning.union l := by
  ext k
  constructor
  · rintro ⟨t, ht, hk⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl hk
    · exact .inr ⟨t, ht, hk⟩
  · rintro (hk | ⟨t, ht, hk⟩)
    · exact ⟨s, List.mem_cons_self, hk⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, hk⟩

theorem keys_all {A B : Type} {R : A → B → Prop} {f : A → Set Place} {g : B → Set Meaning.Key}
    (hfg : ∀ a b, R a b → WrittenKeys p request frames (f a) (g b)) {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') :
    WrittenKeys p request frames (Specification.union (l.map f)) (Meaning.union (l'.map g)) := by
  induction h with
  | nil =>
    have h1 : Specification.union ([] : List (Set Place)) = ∅ := by
      ext k
      exact ⟨fun ⟨_, hs, _⟩ => by simp at hs, fun h => absurd h (Set.notMem_empty _)⟩
    have h2 : Meaning.union ([] : List (Set Meaning.Key)) = ∅ := by
      ext k
      exact ⟨fun ⟨_, hs, _⟩ => by simp at hs, fun h => absurd h (Set.notMem_empty _)⟩
    rw [List.map_nil, List.map_nil, h1, h2]
    exact keys_none
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, union_cons, union_cons']
    exact keys_both (hfg _ _ hab) ih

/-! ## Analyses -/

theorem analysis_means {o : Out} {o' : Meaning.Outcome} {K A : Set Place} {L B : Set Meaning.Key}
    (ho : WrittenOut p request frames o o') (hk : WrittenKeys p request frames K L)
    (ha : WrittenKeys p request frames A B) :
    WrittenAnalysis p request frames (Specification.analysis o K A) (Meaning.mk o' L B) := by
  cases ho with
  | value hv => exact ⟨.value hv, hk, keys_none⟩
  | missing hm => exact ⟨.missing hm, hk, ha⟩
  | computation hc => exact ⟨.computation hc, hk, ha⟩
  | invalidData hq => exact ⟨.invalidData hq, hk, ha⟩
  | user => exact ⟨.user, hk, ha⟩

theorem settled_means {v : Val} {w : Meaning.Value} (h : WrittenValue p request frames v w) :
    WrittenAnalysis p request frames (Specification.settledValue v) (Meaning.settledValue w) :=
  ⟨.value h, keys_none, keys_none⟩

theorem constant_means {o : Out} {o' : Meaning.Outcome} (h : WrittenOut p request frames o o') :
    WrittenAnalysis p request frames (Specification.constant o) (Meaning.constant o') :=
  ⟨h, keys_none, keys_none⟩

theorem fixed_means {r : Why} {r' : Meaning.Reason}
    (h : WrittenOut p request frames (.veto r) (.veto r')) :
    WrittenAnalysis p request frames (Specification.fixed r) (Meaning.fixed r') :=
  ⟨h, keys_none, keys_none⟩

section Same

variable {a : Reading} {b : Meaning.Analysis}

theorem settled_iff (h : WrittenAnalysis p request frames a b) : a.Settled ↔ b.Settled :=
  keys_empty h.opened

theorem hard_iff (h : WrittenAnalysis p request frames a b) : a.Hard ↔ b.Hard := by
  have ho := h.outcome
  unfold Reading.Hard Reading.hard Meaning.Analysis.Hard
  generalize a.outcome = x at ho
  generalize b.outcome = y at ho
  cases ho <;> simp [Meaning.Reason.Hard]

theorem definitive_iff (h : WrittenAnalysis p request frames a b) :
    a.Definitive ↔ b.Definitive :=
  and_congr (settled_iff h) (hard_iff h)

theorem value_iff (h : WrittenAnalysis p request frames a b) : a.isValue ↔ b.IsValue := by
  have ho := h.outcome
  unfold Reading.isValue Meaning.Analysis.IsValue
  generalize a.outcome = x at ho
  generalize b.outcome = y at ho
  cases ho <;> simp

theorem yield_iff (h : WrittenAnalysis p request frames a b) : a.CanYield ↔ b.CanYield :=
  or_congr (value_iff h) (not_congr (keys_empty h.asked))

theorem absorbs_iff {β : Bool} (h : WrittenAnalysis p request frames a b) :
    a.Absorbs β ↔ b.Absorbs β := by
  have ho := h.outcome
  unfold Reading.Absorbs Meaning.Analysis.Absorbs
  generalize a.outcome = x at ho
  generalize b.outcome = y at ho
  cases ho with
  | value hv => cases hv <;> simp
  | _ => simp

theorem decides_iff {β : Bool} (h : WrittenAnalysis p request frames a b) :
    a.Decides β ↔ b.Decides β :=
  and_congr (settled_iff h) (absorbs_iff h)

theorem boolean_means (h : WrittenAnalysis p request frames a b)
    (hb : ∀ v, a.outcome = .value v → ∃ x, v = .boolean x) : b.Boolean := by
  intro w hw
  have ho := h.outcome
  rw [hw] at ho
  generalize a.outcome = x at ho hb
  cases ho with
  | value hv =>
    obtain ⟨x, rfl⟩ := hb _ rfl
    cases hv
    exact ⟨_, rfl⟩

theorem asking_means (h : WrittenAnalysis p request frames a b) :
    WrittenKeys p request frames a.askOrOpen b.askOrOpen := by
  have ho := h.outcome
  have h1 := h.opened
  have h2 := h.asked
  unfold Reading.askOrOpen Meaning.Analysis.askOrOpen
  generalize a.outcome = x at ho
  generalize b.outcome = y at ho
  cases ho <;> simpa using ‹_›

theorem missing_means (h : WrittenAnalysis p request frames a b) :
    WrittenKeys p request frames a.missing
      {k | ∃ K, b.outcome = .veto (.missing K) ∧ k ∈ K} := by
  have ho := h.outcome
  unfold Reading.missing
  generalize a.outcome = x at ho
  generalize b.outcome = y at ho
  have hnone : ∀ {y : Meaning.Outcome}, (∀ K, y ≠ .veto (.missing K)) →
      WrittenKeys p request frames ∅ {k | ∃ K, y = .veto (.missing K) ∧ k ∈ K} := by
    intro y hy
    have : {k : Meaning.Key | ∃ K, y = .veto (.missing K) ∧ k ∈ K} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k ⟨K, hK, -⟩
      exact hy K hK
    rw [this]
    exact keys_none
  cases ho with
  | @missing K hk =>
    refine ⟨hk, ?_⟩
    ext k
    constructor
    · rintro ⟨K', hK', hk'⟩
      cases hK'
      exact hk'
    · exact fun hk' => ⟨_, rfl, hk'⟩
  | value _ => exact hnone (by simp)
  | computation _ => exact hnone (by simp)
  | invalidData _ => exact hnone (by simp)
  | user => exact hnone (by simp)

theorem checked_means {r : Why} {r' : Meaning.Reason} (h : WrittenAnalysis p request frames a b)
    (hr : WrittenOut p request frames (.veto r) (.veto r')) :
    WrittenAnalysis p request frames (Specification.check r a) (Meaning.checked r' b) := by
  unfold Specification.check
  by_cases hf : a.outcome = .value (.boolean false)
  · have hb : b.outcome = .value (.boolean false) := (absorbs_iff (β := false) h).mp hf
    rw [ite_eq_left hf]
    unfold Meaning.checked
    rw [hb]
    exact ⟨hr, h.opened, h.opened⟩
  · have hb : b.outcome ≠ .value (.boolean false) := fun hb =>
      hf ((absorbs_iff (β := false) h).mpr hb)
    rw [ite_eq_right hf]
    have : Meaning.checked r' b = b := by
      unfold Meaning.checked
      split
      · next hb' => exact absurd hb' hb
      · rfl
    rw [this]
    exact h

theorem probe_means (h : WrittenAnalysis p request frames a b) :
    WrittenAnalysis p request frames (Specification.probe a) (Meaning.probe b) := by
  refine ⟨?_, h.opened, keys_none⟩
  have ho := h.outcome
  unfold Specification.probe Meaning.probe
  generalize a.outcome = x at ho
  generalize b.outcome = y at ho
  cases ho <;> exact .value .boolean

theorem dependent_means {a' : Reading} {b' : Meaning.Analysis}
    (h : WrittenAnalysis p request frames a b) (h' : WrittenAnalysis p request frames a' b') :
    WrittenAnalysis p request frames (Specification.dependent a a') (Meaning.dependent b b') :=
  analysis_means h'.outcome (keys_both h.opened h'.opened) (keys_both h.opened h'.asked)

theorem branch_means {c d : Reading} {c' d' : Meaning.Analysis}
    (hc : WrittenAnalysis p request frames c c') (h : WrittenAnalysis p request frames a b)
    (hd : WrittenAnalysis p request frames d d') (hs : ¬ c.Settled)
    (hb : ∀ v, c.outcome = .value v → ∃ x, v = .boolean x) :
    WrittenAnalysis p request frames (Specification.branch c a d) (Meaning.branchOf c' b d') := by
  classical
  unfold Specification.branch Meaning.branchOf
  rw [ite_eq_right hs]
  refine analysis_means ?_ (keys_both (keys_both hc.opened h.opened) hd.opened)
    (keys_ite (or_congr (yield_iff h) (yield_iff hd)) (keys_both (keys_both hc.opened
      (keys_ite (yield_iff h) h.asked keys_none)) (keys_ite (yield_iff hd) hd.asked keys_none))
      keys_none)
  have ho := hc.outcome
  unfold Meaning.branchOut
  generalize c.outcome = x at ho hb
  generalize c'.outcome = y at ho
  cases ho with
  | value hv =>
    obtain ⟨x, rfl⟩ := hb _ rfl
    cases hv
    cases x
    · exact hd.outcome
    · exact h.outcome
  | missing hk => exact .missing hk
  | computation hc => exact .computation hc
  | invalidData hk => exact .invalidData hk
  | user => exact .user

end Same

/-! ## Sites and reads -/

/-- The site that is read at a place has the analysis. -/
structure IsRead (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (α : Analyses) (q : Place) (s : Meaning.Site) (b : Meaning.Analysis) :
    Prop where
  site : WrittenReadSite p request frames q s
  analysis : WrittenAnalysis p request frames (α q) b
  derived : Meaning.Derives P σ s b

/-- A place that is read, with its demand, as it is written. -/
def ReadIs (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (α : Analyses) (r : Place × Bool) (x : Meaning.Read) : Prop :=
  IsRead p request frames P σ α r.1 x.site x.analysis ∧ (r.2 = true ↔ x.demanded)

theorem IsRead.demanded {q : Place} {s : Meaning.Site} {b : Meaning.Analysis}
    (h : IsRead p request frames P σ α q s b) :
    ReadIs p request frames P σ α (q, true) ⟨s, b, True⟩ := ⟨h, by simp⟩

theorem IsRead.with {q : Place} {s : Meaning.Site} {b : Meaning.Analysis}
    (h : IsRead p request frames P σ α q s b) {w : Bool} {W : Prop} (hw : w = true ↔ W) :
    ReadIs p request frames P σ α (q, w) ⟨s, b, W⟩ := ⟨h, hw⟩

theorem forall_of_get {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (hl : l.length = l'.length)
    (h : ∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → R a b) : List.Forall₂ R l l' :=
  List.forall₂_iff_get.mpr ⟨hl, fun i h1 h2 =>
    h i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)⟩

theorem get_of_forall {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') {i : Nat} {a : A} {b : B} (ha : l[i]? = some a)
    (hb : l'[i]? = some b) : R a b := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact (List.forall₂_iff_get.mp h).2 i h1 h2

theorem forall_append {A B : Type} {R : A → B → Prop} {l m : List A} {l' m' : List B}
    (h : List.Forall₂ R l l') (hm : List.Forall₂ R m m') : List.Forall₂ R (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact hm
  | cons hab _ ih => exact .cons hab ih

theorem forall_exists {A B : Type} {R : A → B → Prop} {f : A → Prop} {g : B → Prop}
    (hfg : ∀ a b, R a b → (f a ↔ g b)) {l : List A} {l' : List B} (h : List.Forall₂ R l l') :
    (∃ a ∈ l, f a) ↔ ∃ b ∈ l', g b := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.mem_cons, exists_eq_or_imp, hfg _ _ hab, ih]

theorem forall_mem {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem forall_mem' {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ## Walks -/

open Classical in
/-- The demand of operands that are read, when evaluation gets to them or not. -/
noncomputable def demandFrom (ends : Reading → Prop) (w : Bool) (l : List Reading) : List Bool :=
  if w = true then demandUntil ends l else l.map fun _ => false

open Classical in
theorem demand_cons (ends : Reading → Prop) (w : Bool) (a : Reading) (l : List Reading) :
    demandFrom ends w (a :: l) = w :: demandFrom ends (w && !decide (ends a)) l := by
  cases w with
  | false => simp [demandFrom]
  | true =>
    by_cases h : ends a <;> simp [demandFrom, demandUntil, h]

theorem demand_length (ends : Reading → Prop) : ∀ l : List Reading,
    (demandUntil ends l).length = l.length
  | [] => rfl
  | a :: l => by
    by_cases h : ends a <;> simp [demandUntil, h, demand_length ends l]

theorem read_get {stops : Reading → Prop} : ∀ {l : List Reading} {i : Nat} {a : Reading},
    (readUntil stops l)[i]? = some a → l[i]? = some a
  | [], _, _, h => by simp [readUntil] at h
  | b :: l, i, a, h => by
    by_cases hs : stops b
    · rw [readUntil, ite_eq_left hs] at h
      cases i with
      | zero => simpa using h
      | succ i => simp at h
    · rw [readUntil, ite_eq_right hs] at h
      cases i with
      | zero => simpa using h
      | succ i =>
        rw [List.getElem?_cons_succ] at h ⊢
        exact read_get h

theorem read_mem {stops : Reading → Prop} {l : List Reading} {a : Reading}
    (h : a ∈ readUntil stops l) : a ∈ l := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact List.mem_of_getElem? (read_get hi)

/-- What a walk reads. -/
theorem walk_reads {stops ends : Reading → Prop} {stops' ends' : Meaning.Analysis → Prop}
    (hs : ∀ a b, WrittenAnalysis p request frames a b → (stops a ↔ stops' b))
    (he : ∀ a b, WrittenAnalysis p request frames a b → (ends a ↔ ends' b)) :
    ∀ (xs : List Reading) (ss : List Meaning.Site) (Q : Nat → Meaning.Analysis → Prop) (w : Bool)
      (W : Prop), xs.length = ss.length → (w = true ↔ W) →
    (∀ (i : Nat) a, (readUntil stops xs)[i]? = some a →
      ∃ b, WrittenAnalysis p request frames a b ∧ Q i b) →
    ∃ rs, Meaning.Walk stops' ends' W ss rs ∧
      List.Forall₂ (WrittenAnalysis p request frames) (readUntil stops xs) (Meaning.analyses rs) ∧
      (∀ (i : Nat) x, rs[i]? = some x → ss[i]? = some x.site ∧ Q i x.analysis) ∧
      List.Forall₂ (fun (d : Bool) (x : Meaning.Read) => d = true ↔ x.demanded)
        (demandFrom ends w (readUntil stops xs)) rs
  | [], [], _, w, _, _, _, _ =>
    ⟨[], .done, .nil, by simp, by cases w <;> simp [demandFrom, readUntil, demandUntil]⟩
  | [], _ :: _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _ => by simp at h
  | a :: xs, s :: ss, Q, w, W, hl, hw, h => by
    classical
    by_cases hst : stops a
    · rw [readUntil, ite_eq_left hst] at h ⊢
      obtain ⟨b, hb, hq⟩ := h 0 a rfl
      refine ⟨[⟨s, b, W⟩], .stop ((hs _ _ hb).mp hst), .cons hb .nil, ?_, ?_⟩
      · intro i x hx
        cases i with
        | zero =>
          obtain rfl : _ = x := by simpa using hx
          exact ⟨rfl, hq⟩
        | succ i => simp at hx
      · rw [demand_cons]
        refine .cons hw ?_
        cases (w && !decide (ends a)) <;> simp [demandFrom, demandUntil]
    · rw [readUntil, ite_eq_right hst] at h ⊢
      obtain ⟨b, hb, hq⟩ := h 0 a rfl
      obtain ⟨rs, h1, h2, h3, h4⟩ := walk_reads hs he xs ss (fun i => Q (i + 1))
        (w && !decide (ends a)) (W ∧ ¬ ends' b) (by simpa using hl)
        (by rw [Bool.and_eq_true, hw, Bool.not_eq_true', decide_eq_false_iff_not, he a b hb])
        fun i c hc => h (i + 1) c (by simpa using hc)
      refine ⟨⟨s, b, W⟩ :: rs, .go (fun hn => hst ((hs _ _ hb).mpr hn)) h1, .cons hb h2, ?_, ?_⟩
      · intro i x hx
        cases i with
        | zero =>
          obtain rfl : _ = x := by simpa using hx
          exact ⟨rfl, hq⟩
        | succ i =>
          rw [List.getElem?_cons_succ] at hx ⊢
          exact h3 i x hx
      · rw [demand_cons]
        exact .cons hw h4

/-- What a walk over places reads. -/
theorem walk_places {stops ends : Reading → Prop} {stops' ends' : Meaning.Analysis → Prop}
    (hs : ∀ a b, WrittenAnalysis p request frames a b → (stops a ↔ stops' b))
    (he : ∀ a b, WrittenAnalysis p request frames a b → (ends a ↔ ends' b))
    {ps : List Place} {ss : List Meaning.Site} (hl : ps.length = ss.length)
    (h : ∀ (i : Nat) q s d, ps[i]? = some q → ss[i]? = some s →
      (q, d) ∈ walkReads α stops ends ps → ∃ b, IsRead p request frames P σ α q s b) :
    ∃ rs, Meaning.Walk stops' ends' True ss rs ∧
      List.Forall₂ (WrittenAnalysis p request frames) (readUntil stops (ps.map α))
        (Meaning.analyses rs) ∧
      List.Forall₂ (ReadIs p request frames P σ α) (walkReads α stops ends ps) rs := by
  obtain ⟨rs, h1, h2, h3, h4⟩ := walk_reads hs he (ps.map α) ss
    (fun i b => ∃ q s, ps[i]? = some q ∧ ss[i]? = some s ∧ IsRead p request frames P σ α q s b)
    true True (by simpa using hl) (by simp) (fun i a ha => by
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      have hget := read_get ha
      rw [List.getElem?_map] at hget
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hget
      have hil := (List.getElem?_eq_some_iff.mp hq).1
      have hsi := List.getElem?_eq_getElem (l := ss) (i := i) (by omega)
      obtain ⟨b, hb⟩ := h i q _ _ hq hsi (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
        ⟨hq, List.getElem?_eq_getElem (i := i) (by rw [demand_length]; exact hi)⟩))
      exact ⟨b, hb.analysis, q, _, hq, hsi, hb⟩)
  refine ⟨rs, h1, h2, forall_of_get ?_ ?_⟩
  · have hlen := h4.length_eq
    have hle : (readUntil stops (ps.map α)).length ≤ ps.length := by
      by_contra hc
      have := read_get (List.getElem?_eq_getElem (l := readUntil stops (ps.map α))
        (i := ps.length) (by omega))
      simp at this
    simp only [demandFrom, ite_true] at hlen
    rw [walkReads, List.length_zip, ← hlen, demand_length]
    omega
  · intro i r x hr hx
    obtain ⟨hq, hd⟩ := List.getElem?_zip_eq_some.mp hr
    obtain ⟨hsite, q, s, hq', hs', hread⟩ := h3 i x hx
    rw [hq] at hq'
    obtain rfl := Option.some.inj hq'
    rw [hsite] at hs'
    obtain rfl := Option.some.inj hs'
    exact ⟨hread, get_of_forall h4 hd hx⟩

/-! ## Strict operators -/

theorem first_hard {l : List Reading} {l' : List Meaning.Analysis}
    (h : List.Forall₂ (WrittenAnalysis p request frames) l l') :
    (∃ r r', (l.filterMap Reading.hard).head? = some r ∧
      WrittenOut p request frames (.veto r) (.veto r') ∧ r'.Hard ∧
      ∃ before a after, l' = before ++ a :: after ∧ (∀ b ∈ before, ¬ b.Hard) ∧
        a.outcome = .veto r') ∨
    ((∀ a ∈ l, a.hard = none) ∧ ∀ b ∈ l', ¬ b.Hard) := by
  induction h with
  | nil => exact .inr ⟨by simp, by simp⟩
  | @cons a b l l' hab hrest ih =>
    cases hh : a.hard with
    | some r =>
      obtain ⟨hr, hhard⟩ := Provenance.hard_eq.mp hh
      have ho := hab.outcome
      rw [hr] at ho
      obtain ⟨r', hr', hhard'⟩ := written_hard ho hhard
      rw [hr'] at ho
      exact .inl ⟨r, r', by rw [List.filterMap_cons_some hh]; rfl, ho, hhard', [], b, l', rfl,
        by simp, hr'⟩
    | none =>
      have hn : ¬ b.Hard := fun hb => (hard_iff hab).mpr hb hh
      rcases ih with ⟨r, r', h1, h2, h3, before, c, after, rfl, h4, h5⟩ | ⟨h1, h2⟩
      · refine .inl ⟨r, r', by rw [List.filterMap_cons_none hh]; exact h1, h2, h3, b :: before, c,
          after, rfl, ?_, h5⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hn
        · exact h4 x hx
      · refine .inr ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hh
          · exact h1 x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hn
          · exact h2 x hx

theorem all_values {l : List Reading} {l' : List Meaning.Analysis}
    (h : List.Forall₂ (WrittenAnalysis p request frames) l l')
    (hv : ∀ a ∈ l, ∃ v, a.outcome = .value v) :
    ∃ ws, l'.map (·.outcome) = ws.map Meaning.Outcome.value ∧
      List.Forall₂ (WrittenValue p request frames) (l.filterMap Reading.value?) ws := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons a b l l' hab hrest ih =>
    obtain ⟨ws, h1, h2⟩ := ih fun x hx => hv x (List.mem_cons_of_mem _ hx)
    obtain ⟨v, hav⟩ := hv a List.mem_cons_self
    have ho := hab.outcome
    rw [hav] at ho
    generalize hb : b.outcome = y at ho
    cases ho with
    | @value _ w hw =>
      have hv' : a.value? = some v := by unfold Reading.value?; rw [hav]
      refine ⟨w :: ws, by rw [List.map_cons, List.map_cons, hb, h1], ?_⟩
      rw [List.filterMap_cons_some hv']
      exact .cons hw h2

/-- 7.4, 10.2: a strict operator, with a function that is written. -/
theorem strict_written {xs : List Reading} {l' : List Meaning.Analysis}
    (hl : List.Forall₂ (WrittenAnalysis p request frames) (readUntil Reading.Definitive xs) l')
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request frames) vs ws →
      (∀ v ∈ vs, ∃ a ∈ xs, a.outcome = .value v) → (strict xs f).outcome = f vs →
      ∃ o, g ws = some o ∧ WrittenOut p request frames (f vs) o) :
    ∃ o, Meaning.StrictOut g l' o ∧
      WrittenAnalysis p request frames (strict xs f) (Meaning.strictOf l' o) := by
  have hout : (strict xs f).outcome = strictOut (readUntil Reading.Definitive xs) f := by
    simp [strict]
  have hmade : ∀ {o}, Meaning.StrictOut g l' o → WrittenOut p request frames
      (strictOut (readUntil Reading.Definitive xs) f) o → ∃ o, Meaning.StrictOut g l' o ∧
      WrittenAnalysis p request frames (strict xs f) (Meaning.strictOf l' o) := by
    classical
    intro o hs hw
    refine ⟨o, hs, ?_⟩
    unfold strict Meaning.strictOf
    exact analysis_means hw (keys_all (fun _ _ h => h.opened) hl)
      (keys_ite (forall_exists (R := WrittenAnalysis p request frames) (f := Reading.Definitive)
        (g := Meaning.Analysis.Definitive) (fun _ _ h => definitive_iff h) hl) keys_none
        (keys_all (f := Reading.askOrOpen) (g := Meaning.Analysis.askOrOpen)
          (fun _ _ h => asking_means h) hl))
  rcases first_hard hl with ⟨r, r', h1, h2, h3, before, a, after, rfl, h4, h5⟩ | ⟨h1, h2⟩
  · exact hmade (.stop h4 h5 h3) (by rw [strictOut, h1]; exact h2)
  · have hnone : (readUntil Reading.Definitive xs).filterMap Reading.hard = [] := by
      rw [List.filterMap_eq_nil_iff]; exact h1
    by_cases hm : ∃ a ∈ readUntil Reading.Definitive xs, a.isMissing
    · refine hmade (.missing h2 ?_) ?_
      · obtain ⟨a, ha, K, hK⟩ := hm
        obtain ⟨b, hb, hab⟩ := forall_mem' hl a ha
        refine ⟨b, hb, fun hv => ?_⟩
        obtain ⟨v, hv⟩ := (value_iff hab).mpr hv
        rw [hK] at hv
        cases hv
      · rw [strictOut, hnone]
        simp only [List.head?_nil]
        rw [ite_eq_left hm]
        have hk := keys_all (p := p) (request := request) (frames := frames)
          (f := Reading.missing)
          (g := fun b => {k | ∃ K, b.outcome = Meaning.Outcome.veto (.missing K) ∧ k ∈ K})
          (fun _ _ h => missing_means h) hl
        have hset : {k | ∃ a ∈ l', ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K} =
            Meaning.union (l'.map fun b => {k | ∃ K, b.outcome = .veto (.missing K) ∧ k ∈ K}) := by
          ext k
          constructor
          · rintro ⟨a, ha, hk⟩
            exact ⟨_, List.mem_map_of_mem ha, hk⟩
          · rintro ⟨s, hs, hk⟩
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
            exact ⟨a, ha, hk⟩
        rw [hset, hk.2]
        exact .missing hk.1
    · have hval : ∀ a ∈ readUntil Reading.Definitive xs, ∃ v, a.outcome = .value v := fun a ha =>
        (hard_none (h1 a ha)).resolve_right fun ⟨K, hK⟩ => hm ⟨a, ha, K, hK⟩
      obtain ⟨ws, hws, hvw⟩ := all_values hl hval
      have hso : strictOut (readUntil Reading.Definitive xs) f =
          f ((readUntil Reading.Definitive xs).filterMap Reading.value?) := by
        rw [strictOut, hnone]
        simp only [List.head?_nil]
        rw [ite_eq_right hm]
      obtain ⟨o, ho, hwo⟩ := hf _ ws hvw (fun v hv => by
        obtain ⟨a, ha, hav⟩ := List.mem_filterMap.mp hv
        obtain ⟨w, hw⟩ := hval a ha
        simp only [Reading.value?, hw, Option.some.injEq] at hav
        exact ⟨a, read_mem ha, by rw [hw, hav]⟩) (by rw [hout, hso])
      exact hmade (.value hws ho) (by rw [hso]; exact hwo)

/-- 7.4, 10.2: a strict operator over places. -/
theorem strictly_means {ps : List Place} {ss : List Meaning.Site} (hl : ps.length = ss.length)
    (h : ∀ (i : Nat) q s d, ps[i]? = some q → ss[i]? = some s →
      (q, d) ∈ primitiveReads α ps → ∃ b, IsRead p request frames P σ α q s b)
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request frames) vs ws →
      (∀ v ∈ vs, ∃ a ∈ ps.map α, a.outcome = .value v) →
      (strict (ps.map α) f).outcome = f vs →
      ∃ o, g ws = some o ∧ WrittenOut p request frames (f vs) o) :
    ∃ a rs, Meaning.Strictly ss g a rs ∧
      WrittenAnalysis p request frames (strict (ps.map α) f) a ∧
      List.Forall₂ (ReadIs p request frames P σ α) (primitiveReads α ps) rs := by
  obtain ⟨rs, h1, h2, h3⟩ := walk_places (fun _ _ => definitive_iff) (fun _ _ => hard_iff) hl h
  obtain ⟨o, ho, hw⟩ := strict_written h2 hf
  exact ⟨_, rs, .mk h1 ho, hw, h3⟩

/-! ## Junctions -/

theorem first_veto {l : List Reading} {l' : List Meaning.Analysis}
    (h : List.Forall₂ (WrittenAnalysis p request frames) l l') :
    (∃ r r', (l.filterMap Reading.why?).head? = some r ∧
      WrittenOut p request frames (.veto r) (.veto r') ∧
      ∃ before a after, l' = before ++ a :: after ∧ (∀ b ∈ before, b.IsValue) ∧
        a.outcome = .veto r') ∨
    ((l.filterMap Reading.why?).head? = none ∧ ∀ b ∈ l', b.IsValue) := by
  induction h with
  | nil => exact .inr ⟨rfl, by simp⟩
  | @cons a b l l' hab hrest ih =>
    have ho := hab.outcome
    cases hq : a.outcome with
    | veto r =>
      rw [hq] at ho
      have hwhy : a.why? = some r := by unfold Reading.why?; rw [hq]
      have : ∃ r', b.outcome = .veto r' := by
        generalize b.outcome = y at ho
        cases ho <;> exact ⟨_, rfl⟩
      obtain ⟨r', hr'⟩ := this
      rw [hr'] at ho
      exact .inl ⟨r, r', by rw [List.filterMap_cons_some hwhy]; rfl, ho, [], b, l', rfl, by simp,
        hr'⟩
    | value v =>
      have hwhy : a.why? = none := by unfold Reading.why?; rw [hq]
      have hv : b.IsValue := (value_iff hab).mp ⟨v, hq⟩
      rw [List.filterMap_cons_none hwhy]
      rcases ih with ⟨r, r', h1, h2, before, c, after, rfl, h4, h5⟩ | ⟨h1, h2⟩
      · refine .inl ⟨r, r', h1, h2, b :: before, c, after, rfl, ?_, h5⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hv
        · exact h4 x hx
      · refine .inr ⟨h1, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hv
        · exact h2 x hx

/-- 7.5, 10.2: `and` and `or` over places. -/
theorem joined_means {β : Bool} {ps : List Place} {ss : List Meaning.Site}
    (hl : ps.length = ss.length)
    (h : ∀ (i : Nat) q s d, ps[i]? = some q → ss[i]? = some s →
      (q, d) ∈ junctionReads α β ps → ∃ b, IsRead p request frames P σ α q s b)
    (hb : ∀ q d, q ∈ ps → (q, d) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) :
    ∃ a rs, Meaning.Joined β ss a rs ∧
      WrittenAnalysis p request frames (Specification.junctionOf α β ps) a ∧
      List.Forall₂ (ReadIs p request frames P σ α) (junctionReads α β ps) rs := by
  obtain ⟨rs, h1, h2, h3⟩ := walk_places (stops := Reading.Decides β) (ends := Reading.Absorbs β)
    (stops' := Meaning.Analysis.Decides β) (ends' := Meaning.Analysis.Absorbs β)
    (fun _ _ => decides_iff) (fun _ _ => absorbs_iff) hl h
  have hbool : ∀ b ∈ Meaning.analyses rs, b.Boolean := by
    intro b hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨r, hr, hread, -⟩ := forall_mem h3 x hx
    exact boolean_means hread.analysis (hb r.1 r.2 (List.of_mem_zip hr).1 hr)
  have hmade : ∀ {o}, Meaning.JunctionOut β (Meaning.analyses rs) o → WrittenOut p request frames
      (junctionOut β (readUntil (Reading.Decides β) (ps.map α))) o →
      ∃ a rs, Meaning.Joined β ss a rs ∧
      WrittenAnalysis p request frames (Specification.junctionOf α β ps) a ∧
      List.Forall₂ (ReadIs p request frames P σ α) (junctionReads α β ps) rs := by
    intro o ho hw
    refine ⟨_, rs, .mk h1 ho, ?_, h3⟩
    unfold Specification.junctionOf Specification.junction Meaning.junctionOf
    have hiff := forall_exists (R := WrittenAnalysis p request frames)
      (fun _ _ => decides_iff (β := β)) h2
    simp only
    by_cases hd : ∃ a ∈ readUntil (Reading.Decides β) (ps.map α), a.Decides β
    · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd)]
      exact settled_means .boolean
    · rw [ite_eq_right hd, ite_eq_right fun hn => hd (hiff.mpr hn)]
      exact analysis_means hw (keys_all (fun _ _ h => h.opened) h2)
        (keys_all (fun _ _ h => h.opened) h2)
  by_cases ha : ∃ a ∈ readUntil (Reading.Decides β) (ps.map α), a.Absorbs β
  · obtain ⟨b, hbm, hab⟩ := (forall_exists (R := WrittenAnalysis p request frames)
      (fun _ _ => absorbs_iff (β := β)) h2).mp ha
    obtain ⟨before, after, hsplit⟩ := List.append_of_mem hbm
    refine hmade (o := .value (.boolean β)) ?_ ?_
    · rw [hsplit]
      exact .absorbed (fun x hx => hbool x (by rw [hsplit]; simp [hx])) hab
    · rw [junctionOut, ite_eq_left ha]
      exact .value .boolean
  · have hna : ∀ b ∈ Meaning.analyses rs, ¬ b.Absorbs β := fun b hbm hab =>
      ha ((forall_exists (R := WrittenAnalysis p request frames)
        (fun _ _ => absorbs_iff (β := β)) h2).mpr ⟨b, hbm, hab⟩)
    rcases first_veto h2 with ⟨r, r', hr, hw, before, b, after, hsplit, hbe, hbo⟩ | ⟨hn, hall⟩
    · refine hmade (o := .veto r') ?_ (by rw [junctionOut, ite_eq_right ha, hr]; exact hw)
      rw [hsplit] at hbool hna ⊢
      exact .veto (fun x hx => ⟨hbool x hx, hna x hx⟩) hbe hbo
    · refine hmade (o := .value (.boolean !β)) (.all ?_)
        (by rw [junctionOut, ite_eq_right ha, hn]; exact .value .boolean)
      intro b hbm
      obtain ⟨v, hv⟩ := hall b hbm
      obtain ⟨x, rfl⟩ := hbool b hbm v hv
      have hne : x ≠ β := fun hx => hna b hbm (by unfold Meaning.Analysis.Absorbs; rw [hv, hx])
      rw [hv]
      cases x <;> cases β <;> simp_all

/-! ## Choices -/

open Classical in
/-- 7.6, 10.2: a choice, its branches from last to first. -/
theorem chosen_means {reads : List (Place × Bool)} {d : Option Place}
    {last : Prop → Meaning.Analysis → List Meaning.Read → Prop}
    (hlast : ∀ w W, (w = true ↔ W) → endingReads d w ⊆ reads → ∃ a rs, last W a rs ∧
      WrittenAnalysis p request frames (ending α d) a ∧
      List.Forall₂ (ReadIs p request frames P σ α) (endingReads d w) rs) :
    ∀ {cs : List (Place × Place)} {ss : List (Meaning.Site × Meaning.Site)} {w : Bool} {W : Prop},
    cs.length = ss.length → (w = true ↔ W) → chooseReads α cs d w ⊆ reads →
    (∀ (i : Nat) c s, cs[i]? = some c → ss[i]? = some s →
      (∀ x, (c.1, x) ∈ reads → (∃ b, IsRead p request frames P σ α c.1 s.1 b) ∧
        ∀ v, (α c.1).outcome = .value v → ∃ b, v = .boolean b) ∧
      (∀ x, (c.2, x) ∈ reads → ∃ b, IsRead p request frames P σ α c.2 s.2 b)) →
    ∃ a rs, Meaning.Chosen last W ss a rs ∧
      WrittenAnalysis p request frames (Specification.choose α cs d) a ∧
      List.Forall₂ (ReadIs p request frames P σ α) (chooseReads α cs d w) rs
  | [], [], w, W, _, hw, hsub, _ => by
    obtain ⟨a, rs, h1, h2, h3⟩ := hlast w W hw hsub
    exact ⟨a, rs, .last h1, h2, h3⟩
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | (c, b) :: cs, (sc, sb) :: ss, w, W, hl, hw, hsub, h => by
    obtain ⟨hc, hbr⟩ := h 0 (c, b) (sc, sb) rfl rfl
    have hrest : ∀ (i : Nat) c s, cs[i]? = some c → ss[i]? = some s → _ := fun i c s hc hs =>
      h (i + 1) c s (by simpa using hc) (by simpa using hs)
    obtain ⟨⟨x, hx⟩, hbool⟩ := hc w (hsub (by simp [chooseReads]))
    have hxb := boolean_means hx.analysis hbool
    by_cases hs : (α c).Settled
    · have hs' := (settled_iff hx.analysis).mp hs
      cases hco : (α c).outcome with
      | veto r =>
        have hreads : chooseReads α ((c, b) :: cs) d w = [(c, w)] := by
          simp [chooseReads, hs, hco]
        have ho := hx.analysis.outcome
        rw [hco] at ho
        have : ∃ r', x.outcome = .veto r' := by
          generalize x.outcome = y at ho
          cases ho <;> exact ⟨_, rfl⟩
        obtain ⟨r', hr'⟩ := this
        rw [hr'] at ho
        refine ⟨_, _, .fixed hs' hr', ?_, by rw [hreads]; exact .cons (hx.with hw) .nil⟩
        simp only [Specification.choose, branch]
        rw [ite_eq_left hs, hco]
        exact fixed_means ho
      | value v =>
        obtain ⟨y, rfl⟩ := hbool v hco
        have hxo : x.outcome = .value (.boolean y) := (absorbs_iff hx.analysis).mp hco
        cases y with
        | true =>
          have hreads : chooseReads α ((c, b) :: cs) d w = [(c, w), (b, w)] := by
            simp [chooseReads, hs, hco]
          obtain ⟨e, he⟩ := hbr w (hsub (by rw [hreads]; simp))
          refine ⟨_, _, .yes hs' hxo, ?_,
            by rw [hreads]; exact .cons (hx.with hw) (.cons (he.with hw) .nil)⟩
          simp only [Specification.choose, branch]
          rw [ite_eq_left hs, hco]
          exact he.analysis
        | false =>
          have hreads : chooseReads α ((c, b) :: cs) d w = (c, w) :: chooseReads α cs d w := by
            simp [chooseReads, hs, hco]
          obtain ⟨e, rs, h1, h2, h3⟩ := chosen_means hlast (cs := cs) (ss := ss)
            (by simpa using hl) hw
            (fun r hr => hsub (by rw [hreads]; exact List.mem_cons_of_mem _ hr)) hrest
          refine ⟨_, _, .no hs' hxo h1, ?_, by rw [hreads]; exact .cons (hx.with hw) h3⟩
          simp only [Specification.choose, branch]
          rw [ite_eq_left hs, hco]
          exact h2
    · have hs' : ¬ x.Settled := fun hn => hs ((settled_iff hx.analysis).mpr hn)
      have hyes : (α c).outcome = .value (.boolean true) ↔ x.outcome = .value (.boolean true) :=
        absorbs_iff (β := true) hx.analysis
      have hno : (∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true) ↔
          x.outcome = .value (.boolean false) := by
        rw [← show (α c).outcome = .value (.boolean false) ↔ x.outcome = .value (.boolean false)
          from absorbs_iff (β := false) hx.analysis]
        constructor
        · rintro ⟨v, hv, hne⟩
          obtain ⟨y, rfl⟩ := hbool v hv
          cases y with
          | false => exact hv
          | true => exact absurd rfl hne
        · exact fun hv => ⟨_, hv, by simp⟩
      have hreads : chooseReads α ((c, b) :: cs) d w = (c, w) ::
          (b, w && decide ((α c).outcome = .value (.boolean true))) :: chooseReads α cs d
            (w && decide (∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true)) := by
        simp only [chooseReads]
        rw [ite_eq_right hs]
      rw [hreads] at hsub ⊢
      obtain ⟨e, he⟩ := hbr _ (hsub (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨f, rs, h1, h2, h3⟩ := chosen_means hlast (cs := cs) (ss := ss)
        (w := w && decide (∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true))
        (W := W ∧ x.outcome = .value (.boolean false)) (by simpa using hl)
        (by rw [Bool.and_eq_true, decide_eq_true_iff, hw, hno])
        (fun r hr => hsub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) hrest
      refine ⟨_, _, .unsettled (b := sb) (e := e) hs' hxb h1, ?_, .cons (hx.with hw)
        (.cons (he.with (by rw [Bool.and_eq_true, decide_eq_true_iff, hw, hyes])) h3)⟩
      simp only [Specification.choose]
      exact branch_means hx.analysis he.analysis h2 hs hbool

/-- A site that is read first, and what depends on its value. -/
theorem headed_means {q : Place} {s : Meaning.Site} {b : Meaning.Analysis} {v : Meaning.Value}
    (h : IsRead p request frames P σ α q s b) (hv : b.outcome = .value v)
    {rest : Meaning.Value → Meaning.Analysis → List Meaning.Read → Prop}
    {r : Reading × List (Place × Bool)} (hr : ∃ c rs, rest v c rs ∧
      WrittenAnalysis p request frames r.1 c ∧
      List.Forall₂ (ReadIs p request frames P σ α) r.2 rs) :
    ∃ c rs, Meaning.Headed s rest c rs ∧
      WrittenAnalysis p request frames (Specification.dependent (α q) r.1) c ∧
      List.Forall₂ (ReadIs p request frames P σ α) ((q, true) :: r.2) rs := by
  obtain ⟨c, rs, h1, h2, h3⟩ := hr
  exact ⟨_, _, .value hv h1, dependent_means h.analysis h2, .cons h.demanded h3⟩

theorem headed_veto {q : Place} {s : Meaning.Site} {b : Meaning.Analysis} {r : Meaning.Reason}
    (h : IsRead p request frames P σ α q s b) (hv : b.outcome = .veto r)
    {rest : Meaning.Value → Meaning.Analysis → List Meaning.Read → Prop} :
    ∃ c rs, Meaning.Headed s rest c rs ∧ WrittenAnalysis p request frames (α q) c ∧
      List.Forall₂ (ReadIs p request frames P σ α) [(q, true)] rs :=
  ⟨_, _, .veto hv, h.analysis, .cons h.demanded .nil⟩

end Combinators

/-! ## Entries -/

section Entries

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}
  {P : Meaning.Program} {σ : Meaning.Request}

/-- A frame of a definition as it is written, with its instance and the definition. -/
theorem frame_is (h : AnswerOf p limits request answer) (hP : WrittenProgram p P) {φ : Usize}
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val φ Φ) {frame : Frame}
    (hframe : answer.frames.val[φ.val]? = some frame) {scope : Scope} {dn : Usize}
    (hs : scopeAt p frame = some scope) (hd : definitionOf scope = some dn) :
    ∃ i inst d D, Φ.inst = some i ∧
      WrittenInstance p request answer.frames.val frame.instance i ∧
      InstanceIs p request answer.frames.val frame.instance i inst dn d ∧
      countAt p answer.frames.val φ = d.parameters.val.length ∧
      countAt p answer.frames.val frame.instance = d.parameters.val.length ∧
      definitionAt p answer.frames.val φ = some d ∧
      P.definitionOf i = some D ∧ WrittenDefinition p d D ∧
      WrittenFrame p request answer.frames.val frame.instance i.frame := by
  rcases frame_of h hΦ with ⟨h0, rfl⟩ | ⟨frame', scope', dn', i, inst, d, hf, hs', hd', hwi, hΦi,
    -, hfi, -, hsi, hdd, hda⟩
  · obtain ⟨root, hr, hrs, -⟩ := root_at h
    rw [h0, hr] at hframe
    obtain rfl := Option.some.inj hframe
    rw [hrs] at hs
    obtain rfl := Option.some.inj hs
    simp [definitionOf] at hd
  · rw [hframe] at hf
    obtain rfl := Option.some.inj hf
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    obtain ⟨inst', dn', d', hii⟩ := instance_is h hwi
    have hsame := hii.at'
    rw [hfi] at hsame
    obtain rfl := Option.some.inj hsame
    have hsame := hii.scope
    rw [hsi] at hsame
    obtain rfl : dn = dn' := by simpa using hsame
    have hsame := hii.isOf
    rw [hdd] at hsame
    obtain rfl := Option.some.inj hsame
    obtain ⟨D, hDn, hD⟩ := written_definition hP hdd
    refine ⟨i, inst, d, D, hΦi, hwi, hii, countAt_of hda, countAt_of hii.atFrame, hda, ?_, hD,
      instance_frame hwi hii⟩
    unfold Meaning.Program.definitionOf
    rw [hii.index]
    exact hDn

/-- The own term of a parameter: the frame is the instance frame, and the parameter is that of the
definition. -/
theorem own_is (h : AnswerOf p limits request answer) {φ : Usize} {frame : Frame} {e : Usize}
    {node : Node} (hframe : answer.frames.val[φ.val]? = some frame)
    (hn : p.terms.val[e.val]? = some node) (hscope : frame.scope = node.scope) {x : Usize}
    (hterm : node.term = .Parameter x) : frame.instance = φ ∧ ∃ d definition parameter,
      scopeAt p frame = some (.Definition d) ∧ p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ parameter.term = e := by
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
  rw [hterm] at hsp
  obtain ⟨parameter, hsp, hpt⟩ := hsp
  rw [← hscope] at hsc
  have hsf : scopeAt p frame = some scope := hsc
  obtain ⟨d, rfl⟩ : ∃ d, scope = .Definition d := by
    cases scope with
    | Definition d' => exact ⟨d', rfl⟩
    | _ => simp [scopeParameter] at hsp
  obtain ⟨hown, -, definition, hd, -⟩ := own_frame h hframe hsf
  refine ⟨hown, d, definition, parameter, hsf, hd, ?_, hpt⟩
  simpa only [scopeParameter, hd, Option.bind_eq_bind, Option.bind_some] using hsp

/-- An entry with what it reads, all of which is as it is written. -/
structure Here (p : Program) (limits : Limits) (request : Request) (answer : Answer)
    (P : Meaning.Program) (σ : Meaning.Request) (e : Entry) (reads : List (Place × Bool))
    (node : Node) (frame : Frame) : Prop where
  isAnswer : AnswerOf p limits request answer
  program : WrittenProgram p P
  data : WrittenRequest p request σ
  mem : e ∈ answer.entries.val
  atTerm : p.terms.val[e.place.term.val]? = some node
  atFrame : answer.frames.val[e.place.frame.val]? = some frame
  scope : frame.scope = node.scope
  rule : Specification.Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
    (analysisAt answer.entries.val e.place) reads node.term
  entry : ∀ q d, (q, d) ∈ reads → ∃ e' ∈ answer.entries.val, e'.place = q
  good : ∀ q d s, (q, d) ∈ reads → WrittenSite p request answer.frames.val q s →
    ∃ b, WrittenAnalysis p request answer.frames.val (analysisAt answer.entries.val q) b ∧
      Meaning.Derives P σ s b

/-- A site has a rule, with what is written. -/
def Found (p : Program) (request : Request) (answer : Answer) (P : Meaning.Program)
    (σ : Meaning.Request) (e : Entry) (reads : List (Place × Bool)) (s : Meaning.Site) : Prop :=
  ∃ a rs, Meaning.Rule P σ s a rs ∧ WrittenAnalysis p request answer.frames.val
      (analysisAt answer.entries.val e.place) a ∧
    List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val)) reads rs

variable {e : Entry} {reads : List (Place × Bool)} {node : Node} {frame : Frame}

/-- A term that is read in a frame, at a place that has an entry. -/
theorem read_term (h : AnswerOf p limits request answer) (hP : WrittenProgram p P) {f a : Usize}
    {Φ : Meaning.Frame} {t : Meaning.Term}
    (hentry : ∃ e' ∈ answer.entries.val, e'.place = ⟨f, a⟩)
    (hgood : ∀ s, WrittenSite p request answer.frames.val ⟨f, a⟩ s →
      ∃ b, WrittenAnalysis p request answer.frames.val (analysisAt answer.entries.val ⟨f, a⟩) b ∧
        Meaning.Derives P σ s b)
    (hΦ : WrittenFrame p request answer.frames.val f Φ)
    (ht : WrittenTerm p (countAt p answer.frames.val f) a t) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨f, a⟩
      (.term Φ t) b := by
  obtain ⟨e', he', hp⟩ := hentry
  obtain ⟨n, g, hn, hg, hs, -⟩ := h.isAnswer.ruled e' he'
  rw [hp] at hn hg
  by_cases hown : ∃ x, n.term = .Parameter x
  · obtain ⟨x, hx⟩ := hown
    obtain ⟨hgi, dn, definition, parameter, hsg, hd, hxp, hpt⟩ := own_is h hg hn hs hx
    obtain ⟨i, inst, d', D, hΦi, hwi, hii, -, -, hda, -⟩ := frame_is h hP hΦ hg hsg rfl
    have hsame := hii.isOf
    rw [hd] at hsame
    obtain rfl := Option.some.inj hsame
    rw [hgi] at hwi
    have hsite : WrittenSite p request answer.frames.val ⟨f, a⟩ (.parameter i x.val) :=
      .parameter hwi hda hxp hpt.symm
    obtain ⟨b, hb, hder⟩ := hgood _ hsite
    have htx : t = .parameter x.val := by
      cases ht <;> simp_all
    subst htx
    refine ⟨b, .inr ⟨Φ, i, x.val, rfl, hΦi, hsite⟩, hb, .mk (.read hΦi) ?_⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact hder
  · have hsite : WrittenSite p request answer.frames.val ⟨f, a⟩ (.term Φ t) :=
      .term hn (fun x hx => hown ⟨x, hx⟩) hΦ ht
    obtain ⟨b, hb, hder⟩ := hgood _ hsite
    exact ⟨b, .inl hsite, hb, hder⟩

theorem Here.term (H : Here p limits request answer P σ e reads node frame) {f a : Usize} {d : Bool}
    {Φ : Meaning.Frame} {t : Meaning.Term} (hq : ((⟨f, a⟩ : Place), d) ∈ reads)
    (hΦ : WrittenFrame p request answer.frames.val f Φ)
    (ht : WrittenTerm p (countAt p answer.frames.val f) a t) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨f, a⟩
      (.term Φ t) b :=
  read_term H.isAnswer H.program (H.entry _ _ hq) (fun s hs => H.good _ _ s hq hs) hΦ ht

theorem Here.site (H : Here p limits request answer P σ e reads node frame) {q : Place} {d : Bool}
    {s : Meaning.Site} (hq : (q, d) ∈ reads) (hs : WrittenSite p request answer.frames.val q s) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b := by
  obtain ⟨b, hb, hder⟩ := H.good _ _ _ hq hs
  exact ⟨b, .inl hs, hb, hder⟩

/-- A veto, or a value of the kind that a place has. -/
theorem outcome_cases {q : Place} {s : Meaning.Site} {b : Meaning.Analysis}
    (hb : IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b) :
    (∃ r r', (analysisAt answer.entries.val q).outcome = .veto r ∧ b.outcome = .veto r') ∨
    ∃ v w, (analysisAt answer.entries.val q).outcome = .value v ∧ b.outcome = .value w ∧
      WrittenValue p request answer.frames.val v w := by
  have ho := hb.analysis.outcome
  generalize (analysisAt answer.entries.val q).outcome = x at ho
  generalize b.outcome = y at ho
  cases ho with
  | value hv => exact .inr ⟨_, _, rfl, rfl, hv⟩
  | _ => exact .inl ⟨_, _, rfl, rfl⟩

/-- What a place of a term of instances is. -/
theorem Here.instance (H : Here p limits request answer P σ e reads node frame) {q : Place}
    {d : Bool} (hq : (q, d) ∈ reads) {n : Node} (hn : p.terms.val[q.term.val]? = some n)
    {ds : alloc.vec.Vec Usize} (hl : n.ty.list = none) (hf : BaseFits n.ty.base (.Instance ds))
    {s : Meaning.Site} {b : Meaning.Analysis}
    (hb : IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b) :
    (∃ w i, instanceOf (analysisAt answer.entries.val q) = some w ∧
      WrittenInstance p request answer.frames.val w i ∧ b.outcome = .value (.instance i)) ∨
    (instanceOf (analysisAt answer.entries.val q) = none ∧ ∃ r, b.outcome = .veto r) := by
  obtain ⟨e', he', rfl⟩ := H.entry _ _ hq
  rcases outcome_cases hb with ⟨r, r', h1, h2⟩ | ⟨v, w, h1, h2, h3⟩
  · exact .inr ⟨by unfold instanceOf; rw [h1], r', h2⟩
  · obtain ⟨i, rfl⟩ := place_instance H.isAnswer he' hn hl hf h1
    cases h3 with
    | instance' hwi => exact .inl ⟨i, _, by unfold instanceOf; rw [h1], hwi, h2⟩

/-- A strict operator over places that are read. -/
theorem Here.strictly (H : Here p limits request answer P σ e reads node frame) {ps : List Place}
    {ss : List Meaning.Site} (hl : ps.length = ss.length)
    (hgood : ∀ (i : Nat) q s d, ps[i]? = some q → ss[i]? = some s → (q, d) ∈ reads →
      ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b)
    (hsub : primitiveReads (analysisAt answer.entries.val) ps ⊆ reads)
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
      (∀ v ∈ vs, AmountFits v) →
      (strict (ps.map (analysisAt answer.entries.val)) f).outcome = f vs →
      ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) :
    ∃ a rs, Meaning.Strictly ss g a rs ∧ WrittenAnalysis p request answer.frames.val
        (strict (ps.map (analysisAt answer.entries.val)) f) a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (primitiveReads (analysisAt answer.entries.val) ps) rs := by
  refine strictly_means hl (fun i q s d hq hs hm => hgood i q s d hq hs (hsub hm))
    fun vs ws hvw hfrom => hf vs ws hvw fun v hv => ?_
  obtain ⟨a, ha, hav⟩ := hfrom v hv
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
  exact amount_fits H.isAnswer hav

/-- Operands that are read in the frame. -/
theorem Here.operand (H : Here p limits request answer P σ e reads node frame) {Φ : Meaning.Frame}
    (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {es : List Usize}
    {ts : List Meaning.Term}
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) (i : Nat) (q : Place)
    (s : Meaning.Site) (d : Bool)
    (hq : (es.map fun a => (⟨e.place.frame, a⟩ : Place))[i]? = some q)
    (hs : (ts.map fun t => Meaning.Site.term Φ t)[i]? = some s) (hm : (q, d) ∈ reads) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b := by
  rw [List.getElem?_map] at hq hs
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact H.term hm hΦ (hw i a t ha ht)

/-- What depends on the scales of units for an owner. -/
theorem Here.scaled (H : Here p limits request answer P σ e reads node frame) {F : Usize}
    {us : List Usize} {w d : Usize} {i : Meaning.Instance}
    (hwi : WrittenInstance p request answer.frames.val w i) (hod : OwnedBy p answer.frames.val w d)
    {f : (Usize → ℚ) → Out} {g : (Nat → ℚ) → Option Meaning.Outcome}
    (hsub : (Specification.scaled p (analysisAt answer.entries.val) d F us w f).2 ⊆ reads)
    (hfg : ∀ s s', (∀ u : Usize, s u = s' u.val) → ∃ o, g s' = some o ∧
      WrittenOut p request answer.frames.val (f s) o) :
    ∃ a rs, Meaning.Sized P F.val (us.map (·.val)) g (some i) a rs ∧
      WrittenAnalysis p request answer.frames.val
        (Specification.scaled p (analysisAt answer.entries.val) d F us w f).1 a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (Specification.scaled p (analysisAt answer.entries.val) d F us w f).2 rs := by
  have hP := H.program
  obtain ⟨wf, dn', definition', hii⟩ := instance_is H.isAnswer hwi
  obtain ⟨wf', wscope, hwf', hws, hwd⟩ := hod
  rw [hii.at'] at hwf'
  obtain rfl := Option.some.inj hwf'
  have hwscope : scopeAt p wf = some wscope := hws
  rw [hii.scope] at hwscope
  obtain rfl := Option.some.inj hwscope
  obtain rfl : dn' = d := by simpa [definitionOf] using hwd
  have hterms := scale_terms hP hwi hii F (dynamicUnits p F us)
  rw [dynamics_means hP] at hterms
  unfold Specification.scaled at hsub ⊢
  simp only at hsub ⊢
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ss := (P.scaleTerms F.val (P.dynamics F.val (us.map (·.val))) i).map fun x =>
      Meaning.Site.term x.1 x.2)
    (by rw [List.length_map]; exact hterms.length_eq)
    (fun n q s d' hq hs hm => by
      rw [List.getElem?_map] at hs
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hwfr, hwt⟩ := get_of_forall hterms hq hx
      exact H.term hm hwfr hwt)
    hsub
    (f := fun vs => f (scaleOf p F (dynamicUnits p F us) vs))
    (g := fun ws => g (P.scale F.val (P.dynamics F.val (us.map (·.val))) ws))
    (fun vs ws hvw _ _ => hfg _ _ fun u => by
      rw [scale_means hP F (dynamicUnits p F us) hvw u, dynamics_means hP])
  exact ⟨a, rs, .scales h1, h2, h3⟩

/-- A thunk that is forced. -/
theorem Here.forced (H : Here p limits request answer P σ e reads node frame) {x : Thunk}
    {ℓ : Meaning.Thunk} (hx : WrittenThunk p request answer.frames.val x ℓ)
    (hsub : (force (analysisAt answer.entries.val) x).2 ⊆ reads) :
    ∃ a rs, Meaning.Forced ℓ a rs ∧ WrittenAnalysis p request answer.frames.val
        (force (analysisAt answer.entries.val) x).1 a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (force (analysisAt answer.entries.val) x).2 rs := by
  cases hx with
  | ready hv => exact ⟨_, _, .ready, settled_means hv, .nil⟩
  | @place pl Φ t hwf hwt =>
    obtain ⟨b, hb⟩ := H.term (f := pl.frame) (a := pl.term) (d := true) (hsub (by simp [force])) hwf
      hwt
    exact ⟨_, _, .term, hb.analysis, .cons hb.demanded .nil⟩

/-- A place of a term of booleans that is read has booleans as its values. -/
theorem Here.boolean (H : Here p limits request answer P σ e reads node frame) {f a : Usize}
    {d : Bool} (hq : ((⟨f, a⟩ : Place), d) ∈ reads) (hk : HasKind p a .Boolean) (v : Val)
    (hv : (analysisAt answer.entries.val ⟨f, a⟩).outcome = .value v) : ∃ b, v = .boolean b := by
  obtain ⟨e', he', hp⟩ := H.entry _ _ hq
  refine boolean_value H.isAnswer he' (by rw [hp]; exact hk) ?_
  rw [hp]; exact hv

/-- What the variables of the frame are bound to. -/
theorem Here.variables (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) :
    frame.variables.val.length = Φ.bound.length ∧
      ∀ (k : Nat) b ℓ, frame.variables.val[k]? = some b → Φ.bound[k]? = some ℓ →
        WrittenThunk p request answer.frames.val (bound b) ℓ := by
  have hframe := H.atFrame
  generalize hφ : e.place.frame = φ at hΦ
  cases hΦ with
  | top =>
    obtain ⟨root, hr, -, -, -, hv⟩ := H.isAnswer.isAnswer.root.root
    rw [hφ] at hframe
    have hframe' : answer.frames.val[0]? = some frame := hframe
    rw [hr] at hframe'
    obtain rfl := Option.some.inj hframe'
    rw [hv]
    exact ⟨rfl, fun k b ℓ hb => by simp at hb⟩
  | mk hf _ _ _ _ _ hlen hvars =>
    rw [hφ, hf] at hframe
    obtain rfl := Option.some.inj hframe
    exact ⟨hlen, hvars⟩
  | provider hf _ _ _ _ _ _ _ hlen hvars =>
    rw [hφ, hf] at hframe
    obtain rfl := Option.some.inj hframe
    exact ⟨hlen, hvars⟩

theorem Here.named (H : Here p limits request answer P σ e reads node frame) :
    (analysisAt answer.entries.val e.place).outcome ≠ .veto (.missing ∅) := by
  rw [Provenance.analysisAt_entry H.isAnswer.isAnswer.once H.mem]
  exact H.isAnswer.named H.mem

theorem Here.typed (H : Here p limits request answer P σ e reads node frame) : Typed p node :=
  (premises_term H.isAnswer.premises H.atTerm).2.2.2

/-- A site without reads. -/
theorem found_nothing {s : Meaning.Site} {a : Meaning.Analysis} (hr : reads = [])
    (hrule : Meaning.Rule P σ s a [])
    (ha : WrittenAnalysis p request answer.frames.val (analysisAt answer.entries.val e.place) a) :
    Found p request answer P σ e reads s := by
  subst hr
  exact ⟨a, [], hrule, ha, .nil⟩

/-! ## Reads of other places -/

theorem Here.foundRead (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {l : Usize}
    (hterm : node.term = .Read l) (hl : l.val < countAt p answer.frames.val e.place.frame) :
    Found p request answer P σ e reads (.term Φ (.parameter l.val)) := by
  have hrule := H.rule
  have hframe := H.atFrame
  rw [hterm] at hrule
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp
  obtain ⟨definition, hsd, -⟩ := hsp
  rw [← H.scope] at hsc hsd
  obtain ⟨dn, hdn⟩ : ∃ dn, definitionOf scope = some dn := by
    unfold scopeDefinition at hsd
    simp only [hsc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsd
    obtain ⟨dn, hdn, -⟩ := hsd
    exact ⟨dn, hdn⟩
  obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, -, hPD, hD, hfi⟩ :=
    frame_is H.isAnswer H.program hΦ hframe hsc hdn
  rw [hcount] at hl
  obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hii.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  have hx := List.getElem?_eq_getElem hl
  have hf : f = ((d.parameters.val[l.val]).label, (d.parameters.val[l.val]).declared,
      (d.parameters.val[l.val]).term) := by
    unfold fields at hfield
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hx] at hfield
    exact (Option.some.inj hfield).symm
  subst hf
  obtain ⟨b, hb⟩ := H.site (q := ⟨frame.instance, (d.parameters.val[l.val]).term⟩) (d := true)
    (by rw [hr]; simp) (.parameter hwi hii.atFrame hx rfl)
  exact ⟨b, _, .read hΦi, by rw [ha]; exact hb.analysis,
    by rw [hr]; exact .cons hb.demanded .nil⟩

theorem Here.foundResult (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {l : Usize}
    {r : Nat} (hterm : node.term = .Read l)
    (hl : l.val = countAt p answer.frames.val e.place.frame + r) :
    Found p request answer P σ e reads (.term Φ (.result r)) := by
  have hrule := H.rule
  have hframe := H.atFrame
  rw [hterm] at hrule
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp
  obtain ⟨definition, hsd, -⟩ := hsp
  rw [← H.scope] at hsc hsd
  obtain ⟨dn, hdn⟩ : ∃ dn, definitionOf scope = some dn := by
    unfold scopeDefinition at hsd
    simp only [hsc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsd
    obtain ⟨dn, hdn, -⟩ := hsd
    exact ⟨dn, hdn⟩
  obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, -, hPD, hD, hfi⟩ :=
    frame_is H.isAnswer H.program hΦ hframe hsc hdn
  rw [hcount] at hl
  obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hii.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  unfold fields at hfield
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_map] at hfield
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hfield
  rw [List.length_map, hl, Nat.add_sub_cancel_left] at ho
  obtain ⟨q, hq, -, hw⟩ := written_result hD ho
  obtain ⟨b, hb⟩ := H.term (f := frame.instance) (a := o.body) (d := true) (by rw [hr]; simp) hfi
    (by rw [hcounti]; exact hw)
  exact ⟨b, _, .result hΦi hPD hq, by rw [ha]; exact hb.analysis,
    by rw [hr]; exact .cons hb.demanded .nil⟩

theorem Here.foundImplicit (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {g : Usize}
    (hterm : node.term = .Implicit g) :
    Found p request answer P σ e reads (.term Φ (.implicit g.val)) := by
  have hrule := H.rule
  have hframe := H.atFrame
  rw [hterm] at hrule
  obtain ⟨frame', b, hf', hb, hfollow⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  have hbi := binding_is H.isAnswer H.program hΦ hframe hb
  cases b with
  | Place pl =>
    obtain ⟨ha, hr⟩ := hfollow
    cases hbind : Φ.binding P g.val with
    | none => rw [hbind] at hbi; exact absurd hbi id
    | some x =>
      obtain ⟨Φ', t⟩ := x
      rw [hbind] at hbi
      obtain ⟨b, hb⟩ := H.term (f := pl.frame) (a := pl.term) (d := true) (by rw [hr]; simp)
        hbi.1 hbi.2
      exact ⟨b, _, .implicit hbind, by rw [ha]; exact hb.analysis,
        by rw [hr]; exact .cons hb.demanded .nil⟩
  | Root =>
    obtain ⟨imp, hg, ha, hr⟩ := hfollow
    cases hbind : Φ.binding P g.val with
    | some x => rw [hbind] at hbi; exact absurd hbi id
    | none =>
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp H.program.implicits
      obtain ⟨hgl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have hgt := List.getElem?_eq_getElem (l := P.implicits) (i := g.val) (by omega)
      have hwt := hget g.val hgl (by omega)
      have hcount : countAt p answer.frames.val 0#usize = 0 := by
        obtain ⟨root, hr', hrs, -⟩ := root_at H.isAnswer
        unfold scopeAt at hrs
        simp only [countAt, definitionAt, hr', hrs, definitionOf, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none]
      obtain ⟨b, hb⟩ := H.term (f := 0#usize) (a := (p.implicits.val[g.val]).root) (d := true)
        (by rw [hr]; simp) .top (by rw [hcount]; exact hwt)
      exact ⟨b, _, .rootBinding hbind hgt, by rw [ha]; exact hb.analysis,
        by rw [hr]; exact .cons hb.demanded .nil⟩

theorem Here.foundBinder (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {k : Usize}
    (hterm : node.term = .Binder k) :
    Found p request answer P σ e reads (.term Φ (.binder k.val)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame', b, hf', hb, hforce⟩ := hrule
  rw [H.atFrame] at hf'
  obtain rfl := Option.some.inj hf'
  obtain ⟨hlen, hvars⟩ := H.variables hΦ
  have hk := (List.getElem?_eq_some_iff.mp hb).1
  have hv := List.getElem?_eq_getElem (l := Φ.bound) (i := k.val) (by omega)
  have ha := congrArg Prod.fst hforce
  have hr := congrArg Prod.snd hforce
  simp only at ha hr
  obtain ⟨a, rs, h1, h2, h3⟩ := H.forced (hvars k.val b _ hb hv) (by rw [hr])
  exact ⟨a, rs, .binder hv h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem field_parameter {i : Meaning.Instance} {D : Meaning.Definition} {label x : Nat}
    (hD : P.definitionOf i = some D) (h : D.field label = some (.parameter x)) :
    P.fieldSite i label = some (.parameter i x) := by
  unfold Meaning.Definition.field at h
  unfold Meaning.Program.fieldSite
  simp only [hD, Option.bind_eq_bind, Option.bind_some]
  split at h
  · next y hy =>
    rw [hy]
    obtain rfl : y = x := by simpa using h
    rfl
  · obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.mp h
    cases hr

theorem field_result {i : Meaning.Instance} {D : Meaning.Definition} {label r : Nat}
    {q : Meaning.Result} (hD : P.definitionOf i = some D)
    (h : D.field label = some (.result r)) (hq : D.results[r]? = some q) :
    P.fieldSite i label = some (.term i.frame q.body) := by
  unfold Meaning.Definition.field at h
  unfold Meaning.Program.fieldSite
  simp only [hD, Option.bind_eq_bind, Option.bind_some]
  split at h
  · simp at h
  · next hn =>
    rw [hn]
    obtain ⟨r', hr', hrr⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : r' = r := by simpa using hrr
    obtain ⟨hlt, hlab, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hr'
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    have : D.results.find? (fun x => decide (x.label = label)) = some D.results[r'] :=
      List.find?_eq_some_iff_getElem.mpr ⟨hlab, r', hlt, rfl, fun j hj => by
        simpa using hbefore j hj⟩
    simp only [this, Option.map_some]

theorem Here.foundProject (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {a label : Usize} {ds : alloc.vec.Vec Usize} {t : Meaning.Term}
    (hterm : node.term = .Project a label ds)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.project t label.val)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨⟨operand, hop, hol, hof⟩, -⟩ := hty
  unfold Specification.Rule ProjectRule at hrule
  simp only at hrule
  have hq : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · obtain ⟨_, _, _, _, _, hr⟩ := hrule
      rw [hr]; simp
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  rcases H.instance hq hop hol hof hb with ⟨w, i, hsome, hwi, hbo⟩ | ⟨hnone, r, hbo⟩
  · rw [hsome] at hrule
    simp only at hrule
    obtain ⟨definition, f, hda, hfo, ha, hr⟩ := hrule
    obtain ⟨fj, dj, defj, hij⟩ := instance_is H.isAnswer hwi
    have hsame := hij.atFrame
    rw [hda] at hsame
    obtain rfl := Option.some.inj hsame
    obtain ⟨Dj, hDj, hDw⟩ := written_definition H.program hij.isOf
    have hPj : P.definitionOf i = some Dj := by
      unfold Meaning.Program.definitionOf
      rw [hij.index]
      exact hDj
    have hmade : ∀ {s c}, P.fieldSite i label.val = some s →
        IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨w, f.2.2⟩ s c →
        Found p request answer P σ e reads (.term Φ (.project t label.val)) := by
      intro s c hs hc
      exact ⟨_, _, .project (.value hbo ⟨i, s, rfl, hs, rfl⟩),
        by rw [ha]; exact dependent_means hb.analysis hc.analysis,
        by rw [hr]; exact .cons hb.demanded (.cons hc.demanded .nil)⟩
    rcases written_field hDw hfo with ⟨x, parameter, hx, hfx, hfield⟩ | ⟨r, o, hr', hfx, hfield⟩
    · obtain ⟨c, hc⟩ := H.site (q := ⟨w, f.2.2⟩) (d := true) (by rw [hr]; simp)
        (.parameter hwi hda hx hfx)
      exact hmade (field_parameter hPj hfield) hc
    · obtain ⟨q, hq', -, hwb⟩ := written_result hDw hr'
      obtain ⟨c, hc⟩ := H.term (f := w) (a := f.2.2) (d := true) (by rw [hr]; simp)
        (instance_frame hwi hij) (by rw [countAt_of hda, hfx]; exact hwb)
      exact hmade (field_result hPj hfield hq') hc
  · rw [hnone] at hrule
    simp only at hrule
    exact ⟨_, _, .project (.veto hbo), by rw [hrule.1]; exact hb.analysis,
      by rw [hrule.2]; exact .cons hb.demanded .nil⟩

/-! ## Operators -/

theorem Here.foundPrimitive (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {ts : List Meaning.Term}
    (hterm : node.term = .Primitive (writtenOperator op) es) (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.primitive op ts)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  have hne := H.named
  rw [ha] at hne
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen) (H.operand hΦ hw) (by rw [hr])
    (f := applyBases (writtenOperator op)) (g := Meaning.applied P.precision op)
    (fun vs ws hv hfits hout => by
      rw [H.program.precision]
      exact apply_means hv hfits fun hmiss => hne (by
        unfold Specification.primitive
        rw [hout, hmiss]))
  exact ⟨a, rs, .primitive h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundJunction (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {β : Bool} {ts : List Meaning.Term}
    (hterm : node.term = .Junction β es) (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.junction β ts)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  simp only [Typed, hterm] at hty
  obtain ⟨a, rs, h1, h2, h3⟩ := joined_means (β := β) (α := analysisAt answer.entries.val)
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen)
    (fun i q s d hq hs hm => H.operand hΦ hw i q s d hq hs (by rw [hr]; exact hm))
    (fun q d hq hm => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact H.boolean (by rw [hr]; exact hm) (hty.2 x hx))
  exact ⟨a, rs, .junction h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundChoose (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {df : Usize} {bs : alloc.vec.Vec Branch} {td : Meaning.Term}
    {ts : List (Meaning.Term × Meaning.Term)} (hterm : node.term = .Choose df bs)
    (hdw : WrittenTerm p (countAt p answer.frames.val e.place.frame) df td)
    (hlen : bs.val.length = ts.length)
    (hc : ∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
      ts[i]? = some x → WrittenTerm p (countAt p answer.frames.val e.place.frame) b.condition x.1)
    (hb : ∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
      ts[i]? = some x → WrittenTerm p (countAt p answer.frames.val e.place.frame) b.body x.2) :
    Found p request answer P σ e reads (.term Φ (.choose td ts)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  simp only [Typed, hterm] at hty
  obtain ⟨a, rs, h1, h2, h3⟩ := chosen_means (α := analysisAt answer.entries.val) (P := P) (σ := σ)
    (p := p) (request := request) (frames := answer.frames.val)
    (reads := reads) (d := some ⟨e.place.frame, df⟩) (last := Meaning.Follows (.term Φ td))
    (fun w W hw hsub => by
      obtain ⟨b, hb⟩ := H.term (f := e.place.frame) (a := df) (d := w)
        (hsub (by simp [endingReads])) hΦ hdw
      exact ⟨b, _, .mk, hb.analysis, .cons (hb.with hw) .nil⟩)
    (cs := (bs.val.map fun b =>
      ((⟨e.place.frame, b.condition⟩, ⟨e.place.frame, b.body⟩) : Place × Place)).reverse)
    (ss := (ts.map fun b => (Meaning.Site.term Φ b.1, Meaning.Site.term Φ b.2)).reverse)
    (w := true) (W := True) (by simpa using hlen) (by simp) (by rw [hr])
    (fun i c t hci hti => by
      have hil := (List.getElem?_eq_some_iff.mp hci).1
      simp only [List.length_reverse, List.length_map] at hil
      rw [List.getElem?_reverse (by simpa using hil)] at hci
      rw [List.getElem?_reverse (by rw [List.length_map]; omega)] at hti
      rw [List.getElem?_map] at hci hti
      simp only [List.length_map] at hci hti
      obtain ⟨b, hbi, rfl⟩ := Option.map_eq_some_iff.mp hci
      rw [← hlen] at hti
      obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hti
      exact ⟨fun x hm => ⟨H.term hm hΦ (hc _ b t hbi htt),
        H.boolean hm (hty.2 b (List.mem_of_getElem? hbi)).1⟩,
        fun x hm => H.term hm hΦ (hb _ b t hbi htt)⟩)
  exact ⟨a, rs, .choose h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundProbe (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {a : Usize} {t : Meaning.Term} (hterm : node.term = .Probe a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.isVeto t)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  obtain ⟨b, hb⟩ := H.term (f := e.place.frame) (a := a) (d := true) (by rw [hr]; simp) hΦ hw
  exact ⟨_, _, .probe, by rw [ha]; exact probe_means hb.analysis,
    by rw [hr]; exact .cons hb.demanded .nil⟩

/-! ## Measures -/

/-- The owner that a term is, and what depends on it, at level 3. -/
theorem Here.owned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {o : Usize} {t : Meaning.Term} (hq : ((⟨e.place.frame, o⟩ : Place), true) ∈ reads)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) o t) {path : Path}
    (hspells : OwnerSpells p o path)
    {rest : Option Meaning.Instance → Meaning.Analysis → List Meaning.Read → Prop}
    {a : Reading} {rs : List (Place × Bool)}
    (hnone : instanceOf (analysisAt answer.entries.val ⟨e.place.frame, o⟩) = none →
      a = analysisAt answer.entries.val ⟨e.place.frame, o⟩ ∧ rs = [(⟨e.place.frame, o⟩, true)])
    (hsome : ∀ w i, instanceOf (analysisAt answer.entries.val ⟨e.place.frame, o⟩) = some w →
      WrittenInstance p request answer.frames.val w i →
      ∃ r : Reading × List (Place × Bool),
        (a, rs) = headed (analysisAt answer.entries.val) ⟨e.place.frame, o⟩ r ∧
        ∃ c qs, rest (some i) c qs ∧ WrittenAnalysis p request answer.frames.val r.1 c ∧
          List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
            r.2 qs) :
    ∃ c qs, Meaning.Owned Φ (some t) rest c qs ∧ WrittenAnalysis p request answer.frames.val a c ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val)) rs
        qs := by
  obtain ⟨⟨on, hon, hol, hof⟩, -⟩ := hspells
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  rcases H.instance hq hon hol hof hb with ⟨w, i, hs, hwi, hbo⟩ | ⟨hn, r, hbo⟩
  · obtain ⟨r, hh, c, qs, h1, h2, h3⟩ := hsome w i hs hwi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    exact ⟨_, _, .somebody rfl (.value hbo ⟨i, rfl, h1⟩), dependent_means hb.analysis h2,
      .cons hb.demanded h3⟩
  · obtain ⟨rfl, rfl⟩ := hnone hn
    exact ⟨_, _, .somebody rfl (.veto hbo), hb.analysis, .cons hb.demanded .nil⟩

theorem Here.foundQuantity (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} {q : Quantity} (hterm : node.term = .Quantity q) (hown : q.owner = none) :
    Found p request answer P σ e reads
      (.term Φ (.quantity (rational q.number) q.family.val q.unit.val none)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  unfold Specification.Rule QuantityRule at hrule
  simp only [hown] at hrule
  refine ⟨_, [], .quantity (.nobody rfl (.literals rfl)), ?_, by rw [hrule.2]; exact .nil⟩
  have hs := scale_means (p := p) (request := request) H.program (frames := answer.frames.val)
    q.family [] .nil q.unit
  rw [hrule.1, hs]
  exact constant_means (inUnit_means fun _ => .measure)

theorem Here.foundOwned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {q : Quantity} {a : Usize} {t : Meaning.Term} (hterm : node.term = .Quantity q)
    (hown : q.owner = some a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads
      (.term Φ (.quantity (rational q.number) q.family.val q.unit.val (some t))) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨m, -, -, -, -, horig⟩ := hty
  rw [hown] at horig
  obtain ⟨path, -, hspells⟩ := horig
  unfold Specification.Rule QuantityRule at hrule
  simp only [hown] at hrule
  have hq : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · obtain ⟨_, -, hh⟩ := hrule
      have := congrArg Prod.snd hh
      simp only [headed] at this
      rw [this]; simp
  obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hΦ hq hw hspells (rs := reads)
    (a := analysisAt answer.entries.val e.place)
    (rest := fun w => Meaning.Sized P q.family.val [q.unit.val] (fun scale => some
      (Meaning.inUnit q.family.val w (rational q.number) (scale q.unit.val))) w)
    (fun hn => by rw [hn] at hrule; exact hrule)
    (fun w i hs hwi => by
      rw [hs] at hrule
      simp only at hrule
      obtain ⟨d, hod, hh⟩ := hrule
      refine ⟨_, hh, ?_⟩
      have hr := congrArg Prod.snd hh
      simp only [headed] at hr
      exact H.scaled hwi hod (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
        (fun s s' hss => ⟨_, rfl, by rw [hss]; exact inUnit_means fun _ => .owned hwi⟩))
  exact ⟨c, qs, .quantity h1, h2, h3⟩

theorem Here.foundMagnitude (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {m : Magnitude} {t : Meaning.Term} (hterm : node.term = .Magnitude m)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) m.measure t) :
    Found p request answer P σ e reads (.term Φ (.magnitude t m.family.val m.unit.val)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨-, mn, mt, hmn, hmt, -⟩ := hty
  unfold Specification.Rule MagnitudeRule at hrule
  simp only at hrule
  have hq : ((⟨e.place.frame, m.measure⟩ : Place), true) ∈ reads := by
    split at hrule
    · obtain ⟨_, -, hh⟩ := hrule
      have := congrArg Prod.snd hh
      simp only [headed] at this
      rw [this]; simp
    · have := congrArg Prod.snd hrule
      simp only [headed] at this
      rw [this]; simp
    · rw [hrule.2]; simp
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  obtain ⟨e', he', hp⟩ := H.entry _ _ hq
  have hmeas := fun v => place_measure H.isAnswer he' (by rw [hp]; exact hmn) hmt (v := v)
  rw [hp] at hmeas
  rcases outcome_cases hb with ⟨r, r', hout, hbo⟩ | ⟨v, w, hout, hbo, hv⟩
  · rw [hout] at hrule
    simp only at hrule
    exact ⟨_, _, .magnitude (.veto hbo), by rw [hrule.1]; exact hb.analysis,
      by rw [hrule.2]; exact .cons hb.demanded .nil⟩
  · obtain ⟨q, F, ow, rfl⟩ := hmeas v hout
    rw [hout] at hrule
    cases hv with
    | measure =>
      simp only at hrule
      have ha := congrArg Prod.fst hrule
      have hr := congrArg Prod.snd hrule
      simp only [headed] at ha hr
      have hs := scale_means (p := p) (request := request) H.program (frames := answer.frames.val)
        m.family [] .nil m.unit
      refine ⟨_, _, .magnitude (.value hbo ⟨_, _, _, rfl, .literals rfl⟩), ?_,
        by rw [hr]; exact .cons hb.demanded .nil⟩
      rw [ha, hs]
      exact dependent_means hb.analysis (constant_means magnitudeIn_means)
    | owned hwi =>
      simp only at hrule
      obtain ⟨d, hod, hh⟩ := hrule
      have ha := congrArg Prod.fst hh
      have hr := congrArg Prod.snd hh
      simp only [headed] at ha hr
      obtain ⟨c, qs, h1, h2, h3⟩ := H.scaled hwi hod
        (g := fun scale => some (Meaning.magnitudeIn q (scale m.unit.val)))
        (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
        (fun s s' hss => ⟨_, rfl, by rw [hss]; exact magnitudeIn_means⟩)
      exact ⟨_, _, .magnitude (.value hbo ⟨_, _, _, rfl, h1⟩),
        by rw [ha]; exact dependent_means hb.analysis h2,
        by rw [hr]; exact .cons hb.demanded h3⟩

theorem Here.foundKeep (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {j : Usize} {ts : List Meaning.Term}
    (hterm : node.term = .Sized (writtenOperator op) es (.Keep j))
    (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.keep op ts j.val)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  unfold Specification.Rule SizedRule at hrule
  simp only at hrule
  have ha := congrArg Prod.fst hrule
  have hr := congrArg Prod.snd hrule
  simp only at ha hr
  have hne := H.named
  rw [ha] at hne
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen) (H.operand hΦ hw) (by rw [hr])
    (f := applySized (writtenOperator op) (.Keep j) none)
    (g := Meaning.kept' P.precision op j.val)
    (fun vs ws hvw hfits hout => by
      rw [H.program.precision]
      rw [hout] at hne
      unfold applySized at hne ⊢
      unfold Meaning.kept'
      simp only at hne ⊢
      obtain ⟨hvl, hvg⟩ := List.forall₂_iff_get.mp hvw
      cases hj : vs[j.val]? with
      | none => rw [hj] at hne; exact absurd rfl hne
      | some v =>
        obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
        have hj' := List.getElem?_eq_getElem (l := ws) (i := j.val) (by omega)
        have hvj := hvg j.val hjl (by omega)
        simp only [List.get_eq_getElem] at hvj
        rw [hj] at hne
        rw [hj']
        generalize vs[j.val] = v at hvj hne ⊢
        generalize ws[j.val] = w at hvj ⊢
        have hkeep : ∀ {F owner w'}, (∀ q, WrittenValue p request answer.frames.val
            (.measure q F owner) (.measure q F.val w')) →
            Specification.measured F owner (applyBases (writtenOperator op) vs) ≠
              .veto (.missing ∅) →
            ∃ o, Meaning.measured F.val w' (Meaning.applied precision op ws) = some o ∧
              WrittenOut p request answer.frames.val
                (Specification.measured F owner (applyBases (writtenOperator op) vs)) o := by
          intro F owner w' hw' hne'
          obtain ⟨o, ho, hwo⟩ := apply_means (op := op) hvw hfits (by
            intro hm
            rw [hm] at hne'
            exact hne' rfl)
          rw [ho]
          exact measured_means hw' hwo hne'
        cases hvj with
        | measure => exact hkeep (fun _ => .measure) hne
        | owned hwi => exact hkeep (fun _ => .owned hwi) hne
        | _ => exact absurd rfl hne)
  exact ⟨a, rs, .keep h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem fresh_out {F : Usize} {owner : Option Usize} {w : Option Meaning.Instance}
    (hw : ∀ q, WrittenValue p request answer.frames.val (.measure q F owner) (.measure q F.val w))
    {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (hvw : List.Forall₂ (WrittenValue p request answer.frames.val) vs ws)
    (hfits : ∀ v ∈ vs, AmountFits v)
    (hne : Specification.measured F owner (applyBases (writtenOperator op) vs) ≠
      .veto (.missing ∅)) :
    ∃ o, Meaning.measured F.val w (Meaning.applied precision op ws) = some o ∧
      WrittenOut p request answer.frames.val
        (Specification.measured F owner (applyBases (writtenOperator op) vs)) o := by
  obtain ⟨o, ho, hwo⟩ := apply_means (op := op) hvw hfits (by
    intro hm
    rw [hm] at hne
    exact hne rfl)
  rw [ho]
  exact measured_means hw hwo hne

theorem total_out {F : Usize} {owner : Option Usize} {w : Option Meaning.Instance}
    (hw : ∀ q, WrittenValue p request answer.frames.val (.measure q F owner) (.measure q F.val w))
    {vs : List Val} {ws : List Meaning.Value}
    (hvw : List.Forall₂ (WrittenValue p request answer.frames.val) vs ws)
    (hne : Specification.measured F owner (foldOut .Add (.number 0) (vs.map Specification.base)) ≠
      .veto (.missing ∅)) :
    ∃ o, Meaning.measured F.val w
        (Meaning.fold precision .add (.number 0) (ws.map Meaning.base)) = some o ∧
      WrittenOut p request answer.frames.val (Specification.measured F owner
        (foldOut .Add (.number 0) (vs.map Specification.base))) o := by
  obtain ⟨o, ho, hwo⟩ := fold_means (op := .add) (.inl rfl) (bases_means hvw) .number (by
    intro hm
    rw [show foldOut .Add _ _ = _ from hm] at hne
    exact hne rfl)
  rw [ho]
  exact measured_means hw hwo hne

theorem fresh_owner {op : Operator} {es : List Usize} {a : Usize} {m : MeasureType}
    (hm : MadeTyped p op es (some a) m) : ∃ path, OwnerSpells p a path := by
  have horig : OriginOf p (some a) m.owned := by
    unfold MadeTyped at hm
    split at hm
    · exact hm.2.2
    · exact hm.2.2
    · rcases hm with ⟨-, hno, -⟩ | ⟨-, -, ho⟩
      · cases hno
      · exact ho
  obtain ⟨path, -, hs⟩ := horig
  exact ⟨path, hs⟩

theorem Here.foundFresh (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {F : Usize} {ts : List Meaning.Term}
    (hterm : node.term = .Sized (writtenOperator op) es (.Fresh F none))
    (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.fresh op ts F.val none)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  unfold Specification.Rule SizedRule at hrule
  simp only at hrule
  have ha := congrArg Prod.fst hrule
  have hr := congrArg Prod.snd hrule
  simp only at ha hr
  have hne := H.named
  rw [ha] at hne
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen) (H.operand hΦ hw) (by rw [hr])
    (f := applySized (writtenOperator op) (.Fresh F none) none)
    (g := fun ws => Meaning.measured F.val none (Meaning.applied P.precision op ws))
    (fun vs ws hvw hfits hout => by
      rw [H.program.precision]
      exact fresh_out (fun _ => .measure) hvw hfits (by rw [hout] at hne; exact hne))
  exact ⟨a, rs, .fresh (.nobody rfl h1), by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundFreshOwned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {F a' : Usize} {t' : Meaning.Term}
    {ts : List Meaning.Term}
    (hterm : node.term = .Sized (writtenOperator op) es (.Fresh F (some a')))
    (hlen : es.val.length = ts.length)
    (hwa : WrittenTerm p (countAt p answer.frames.val e.place.frame) a' t')
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.fresh op ts F.val (some t'))) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨m, -, -, hmade⟩ := hty
  obtain ⟨path, hspells⟩ := fresh_owner hmade
  unfold Specification.Rule SizedRule at hrule
  simp only at hrule
  have hq : ((⟨e.place.frame, a'⟩ : Place), true) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · have := congrArg Prod.snd hrule
      simp only [headed] at this
      rw [this]; simp
  have hne := H.named
  obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hΦ hq hwa hspells (rs := reads)
    (a := analysisAt answer.entries.val e.place)
    (rest := fun w => Meaning.Strictly (ts.map fun t => .term Φ t)
      (fun vs => Meaning.measured F.val w (Meaning.applied P.precision op vs)))
    (fun hn => by rw [hn] at hrule; exact hrule)
    (fun w i hs hwi => by
      rw [hs] at hrule
      simp only at hrule
      refine ⟨_, hrule, ?_⟩
      have ha := congrArg Prod.fst hrule
      have hr := congrArg Prod.snd hrule
      simp only [headed] at ha hr
      rw [ha, Provenance.dependent_outcome] at hne
      exact H.strictly
        (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
        (by simpa using hlen) (H.operand hΦ hw)
        (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
        (f := applySized (writtenOperator op) (.Fresh F (some a')) (some w))
        (fun vs ws hvw hfits hout => by
          rw [H.program.precision]
          exact fresh_out (owner := some w) (fun _ => .owned hwi) hvw hfits
            (by rw [hout] at hne; exact hne)))
  exact ⟨c, qs, .fresh h1, h2, h3⟩

/-! ## Values -/

theorem Here.foundList (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {ts : List Meaning.Term} (hterm : node.term = .List es)
    (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.list ts)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  refine found_nothing hrule.2 .list ?_
  rw [hrule.1]
  refine settled_means (.list (by simp [hlen]) fun k e' ℓ hk hℓ => ?_)
  rw [List.getElem?_map] at hk hℓ
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  exact .place hΦ (hw k a b ha hb)

theorem Here.foundSelf (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    (hterm : node.term = .Own) : Found p request answer P σ e reads (.term Φ .self) := by
  have hrule := H.rule
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp
  rw [← H.scope] at hsc
  obtain ⟨dn, hdn⟩ := Option.ne_none_iff_exists'.mp hsp
  obtain ⟨i, inst, d, D, hΦi, hwi, -⟩ := frame_is H.isAnswer H.program hΦ H.atFrame hsc hdn
  rw [hterm] at hrule
  obtain ⟨frame', hf', ha, hr⟩ := hrule
  rw [H.atFrame] at hf'
  obtain rfl := Option.some.inj hf'
  exact found_nothing hr (.self hΦi) (by rw [ha]; exact settled_means (.instance' hwi))

theorem Here.foundApply (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {a : Application} {args : List (Nat × Bool × Meaning.Term)}
    {providers : List (Nat × Meaning.Term)} (hterm : node.term = .Apply a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) e.place.term
      (.apply a.definition.val a.name.val args providers)) :
    Found p request answer P σ e reads
      (.term Φ (.apply a.definition.val a.name.val args providers)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame', w, hf', ha, hr, hmade⟩ := hrule
  rw [H.atFrame] at hf'
  obtain rfl := Option.some.inj hf'
  have hpart : (do
      let n ← frame.part
      let part ← request.parts.val[n.val]?
      let child ← part.children.val[a.name.val]?
      child) = frame.part.bind fun m => childOf request m.val a.name.val := by
    cases frame.part <;> rfl
  rw [hpart] at hmade
  exact found_nothing hr .apply (by
    rw [ha]
    exact settled_means (.instance' (.applied H.atTerm hterm H.atFrame hmade hΦ hw)))

theorem Here.foundEnd (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {last : Bool} {a : Usize} {t : Meaning.Term} (hterm : node.term = .End last a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.end last t)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨ln, hln, hfits⟩ := hty
  unfold Specification.Rule EndRule at hrule
  simp only at hrule
  have hq : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · rw [hrule.2]; simp
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  obtain ⟨e', he', hp⟩ := H.entry _ _ hq
  have hislist := fun v => place_list H.isAnswer he' (by rw [hp]; exact hln) hfits.1 (v := v)
  rw [hp] at hislist
  rcases outcome_cases hb with ⟨r, r', hout, hbo⟩ | ⟨v, w, hout, hbo, hv⟩
  · rw [hout] at hrule
    simp only at hrule
    exact ⟨_, _, .end (.veto hbo), by rw [hrule.1]; exact hb.analysis,
      by rw [hrule.2]; exact .cons hb.demanded .nil⟩
  · obtain ⟨es, rfl, hesl⟩ := hislist v hout
    rw [hout] at hrule
    simp only at hrule
    obtain ⟨ha, hr⟩ := hrule
    cases hv with
    | @list _ ls hl hel =>
      cases hpick : (if last then es.getLast? else es.head?) with
      | none =>
        rw [hpick] at ha hr
        simp only at ha hr
        have hnil : es = [] := by cases last <;> simpa using hpick
        subst hnil
        have : ls = [] := List.length_eq_zero_iff.mp hl.symm
        subst this
        refine ⟨_, _, .end (.value hbo ⟨[], rfl, ?_⟩), by
          rw [ha]; exact dependent_means hb.analysis (fixed_means (.computation .listEmpty)),
          by rw [hr]; exact .cons hb.demanded .nil⟩
        cases last <;> exact ⟨rfl, rfl⟩
      | some x =>
        rw [hpick] at ha hr
        simp only at ha hr
        have hne : es ≠ [] := by rintro rfl; cases last <;> simp at hpick
        have hpos : 0 < es.length := List.length_pos_iff.mpr hne
        obtain ⟨n, hn1, hn2⟩ : ∃ n, es[n]? = some x ∧
            (if last then ls.getLast? else ls.head?) = ls[n]? := by
          cases last with
          | true =>
            refine ⟨es.length - 1, ?_, ?_⟩
            · rw [← List.getLast?_eq_getElem?]; simpa using hpick
            · rw [hl, ← List.getLast?_eq_getElem?]; rfl
          | false =>
            refine ⟨0, ?_, ?_⟩
            · rw [← List.head?_eq_getElem?]; simpa using hpick
            · rw [← List.head?_eq_getElem?]; rfl
        have hnl := (List.getElem?_eq_some_iff.mp hn1).1
        have hℓ := List.getElem?_eq_getElem (l := ls) (i := n) (by omega)
        obtain ⟨c, qs, h1, h2, h3⟩ := H.forced (hel n x _ hn1 hℓ)
          (by rw [hr]; exact fun _ h => List.mem_cons_of_mem _ h)
        refine ⟨_, _, .end (.value (b := c) (rs := qs) hbo ⟨ls, rfl, ?_⟩),
          by rw [ha]; exact dependent_means hb.analysis h2,
          by rw [hr]; exact .cons hb.demanded h3⟩
        rw [hn2, hℓ]
        exact h1

/-! ## Operators on lists -/

/-- A list operator with a body: a veto of its list, or what there is of its elements. -/
theorem Here.each (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {operator : ListOperator} {elist ebody escope : Usize} {t b : Meaning.Term}
    (hterm : node.term = .Each ⟨operator, elist, ebody, escope⟩)
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    ∃ x, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val)
        ⟨e.place.frame, elist⟩ (.term Φ t) x ∧
      ((∃ r, x.outcome = .veto r ∧ analysisAt answer.entries.val e.place =
          analysisAt answer.entries.val ⟨e.place.frame, elist⟩ ∧
        reads = [(⟨e.place.frame, elist⟩, true)]) ∨
      ∃ es ls ks, x.outcome = .value (.list ls) ∧
        WrittenValue p request answer.frames.val (.list es) (.list ls) ∧ ks.length = ls.length ∧
        (∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
          WrittenFrame p request answer.frames.val k (Φ.extend ℓ) ∧
          countAt p answer.frames.val k = countAt p answer.frames.val e.place.frame) ∧
        (∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ → ∀ d,
          ((⟨k, ebody⟩ : Place), d) ∈ reads →
          ∃ y, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨k, ebody⟩
            (.term (Φ.extend ℓ) b) y) ∧
        (∀ {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome},
          primitiveReads (analysisAt answer.entries.val) (ks.map (⟨·, ebody⟩)) ⊆ reads →
          (∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
            (∀ v ∈ vs, AmountFits v) →
            (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val)) f).outcome
              = f vs → ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) →
          ∃ a rs, Meaning.Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) g a rs ∧
            WrittenAnalysis p request answer.frames.val
              (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val)) f) a ∧
            List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
              (primitiveReads (analysisAt answer.entries.val) (ks.map (⟨·, ebody⟩))) rs) ∧
        analysisAt answer.entries.val e.place =
          dependent (analysisAt answer.entries.val ⟨e.place.frame, elist⟩)
            (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).1 ∧
        reads = (⟨e.place.frame, elist⟩, true) ::
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2 ∧
        (∃ ln : Node, OperatorTyped p operator ln.ty ebody node.ty) ∧
        Φ.bound.length = (variablesOf p node.scope).length ∧ Φ ≠ .root ∧
        ∀ y, operator = .Find y → ∃ node' k, p.terms.val[y.val]? = some node' ∧
          node'.term = .Binder k ∧ k.val = (variablesOf p node.scope).length) := by
  have hrule := H.rule
  have hframe := H.atFrame
  have hty := H.typed
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp hrule
  simp only [Typed, hterm] at hty
  obtain ⟨ln, hln, hll, -, -, hot⟩ := hty
  obtain ⟨⟨dn, hdn, hbs⟩, -, -, hvl, hfind⟩ := hsp
  unfold Specification.Rule EachRule at hrule
  simp only at hrule
  have hq : ((⟨e.place.frame, elist⟩ : Place), true) ∈ reads := by
    split at hrule
    · obtain ⟨ks, -, -, hr⟩ := hrule; rw [hr]; simp
    · rw [hrule.2]; simp
  obtain ⟨x, hx⟩ := H.term hq hΦ hwl
  refine ⟨x, hx, ?_⟩
  obtain ⟨e', he', hp⟩ := H.entry _ _ hq
  have hislist := fun v => place_list H.isAnswer he' (by rw [hp]; exact hln) hll (v := v)
  rw [hp] at hislist
  rcases outcome_cases hx with ⟨r, r', hout, hxo⟩ | ⟨v, w, hout, hxo, hv⟩
  · rw [hout] at hrule
    simp only at hrule
    exact .inl ⟨r', hxo, hrule⟩
  · obtain ⟨es, rfl, hesl⟩ := hislist v hout
    rw [hout] at hrule
    simp only at hrule
    obtain ⟨ks, ⟨hkl, hkf⟩, ha, hr⟩ := hrule
    cases hv with
    | @list _ ls hl hel =>
      have hsc' : scopeAt p frame = some scope := by
        unfold scopeAt
        rw [H.scope]
        exact hsc
      obtain ⟨_, _, d, D, hΦi, _, hii, hcount, -, hda, -⟩ :=
        frame_is H.isAnswer H.program hΦ hframe hsc' hdn
      have hframes : ∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
          WrittenFrame p request answer.frames.val k (Φ.extend ℓ) ∧
          countAt p answer.frames.val k = countAt p answer.frames.val e.place.frame := by
        intro j k ℓ hk hℓ
        have hje : j < es.length := by
          have := (List.getElem?_eq_some_iff.mp hk).1; omega
        have hex := List.getElem?_eq_getElem hje
        obtain ⟨u, hu⟩ : ∃ u : Usize, u.val = j :=
          ⟨Usize.ofNatCore j (by scalar_tac), by simp⟩
        subst hu
        obtain ⟨f, caller, hf, hcaller, hfs, hfi, -, hfimp, -, y, hfv, hfx⟩ :=
          hkf u k _ hk hex
        rw [hframe] at hcaller
        obtain rfl := Option.some.inj hcaller
        have hbsc : scopeAt p f = some (.Body e.place.term dn) := by
          unfold scopeAt
          rw [hfs]
          exact hbs
        refine ⟨written_extend hΦ hframe hsc' hdn (fun root hr' => ?_) hf hbsc hfi hfimp hfv
          (by rw [hfx]; exact hel _ _ _ hex hℓ), ?_⟩
        · obtain ⟨root', hr'', hrs, -⟩ := root_at H.isAnswer
          rw [hr''] at hr'
          obtain rfl := Option.some.inj hr'
          exact hrs
        · rw [hcount]
          exact countAt_of (definitionAt_scope hf hbsc rfl hii.isOf)
      have hkll : ks.length = ls.length := hkl.trans hl
      have hbody : ∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ → ∀ d,
          ((⟨k, ebody⟩ : Place), d) ∈ reads →
          ∃ y, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨k, ebody⟩
            (.term (Φ.extend ℓ) b) y := by
        intro j k ℓ hk hℓ d hm
        obtain ⟨hwf, hc⟩ := hframes j k ℓ hk hℓ
        exact H.term hm hwf (by rw [hc]; exact hwb)
      have hcountv : Φ.bound.length = (variablesOf p node.scope).length := by
        obtain ⟨scope', hok⟩ := H.isAnswer.framesOk.each _ frame hframe
        rw [← H.scope, ← (H.variables hΦ).1]
        exact hok.bounds.count
      refine .inr ⟨es, ls, ks, hxo, .list hl hel, hkll, hframes, hbody, ?_, ha, hr, ⟨ln, hot⟩,
        hcountv, by rintro rfl; simp [Meaning.Frame.inst] at hΦi, fun y hy => by
          subst hy; exact hfind.2⟩
      intro f g hsub hfg
      refine H.strictly (by simp [hkll]) (fun n q s d hqq hs hm => ?_) hsub hfg
      rw [List.getElem?_map] at hqq hs
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
      obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact hbody n k ℓ hk hℓ d hm

theorem Here.foundEach (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {operator : ListOperator} {elist ebody escope : Usize} {op : Meaning.ListOperator}
    {t b : Meaning.Term} (hterm : node.term = .Each ⟨operator, elist, ebody, escope⟩)
    (hop : WrittenList operator op)
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    Found p request answer P σ e reads (.term Φ (.each op t b)) := by
  obtain ⟨x, hx, ⟨r, hxo, ha, hr⟩ | ⟨es, ls, ks, hxo, hlistv, hkll, hframes, hbody, hwalk, ha, hr,
    ⟨ln, hot⟩, hcountv, hroot, hfind⟩⟩ := H.each hΦ hterm hwl hwb
  · exact ⟨_, _, .each (.veto hxo), by rw [ha]; exact hx.analysis,
      by rw [hr]; exact .cons hx.demanded .nil⟩
  · have hne := H.named
    rw [ha, Provenance.dependent_outcome] at hne
    have hsub : ∀ r ∈ (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2,
        r ∈ reads := by rw [hr]; exact fun r h => List.mem_cons_of_mem _ h
    have hmade : (∃ c qs, Meaning.Each' P Φ b ls op c qs ∧
        WrittenAnalysis p request answer.frames.val
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).1 c ∧
        List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2 qs) →
        Found p request answer P σ e reads (.term Φ (.each op t b)) := by
      rintro ⟨c, qs, h1, h2, h3⟩
      exact ⟨_, _, .each (.value hxo ⟨ls, rfl, h1⟩),
        by rw [ha]; exact dependent_means hx.analysis h2,
        by rw [hr]; exact .cons hx.demanded h3⟩
    clear ha hr
    refine hmade ?_
    cases hop with
    | map =>
      refine ⟨_, _, .map, settled_means (.list (by simp [hkll]) fun n x ℓ' hx hℓ' => ?_), .nil⟩
      rw [List.getElem?_map] at hx hℓ'
      obtain ⟨q, hqq, rfl⟩ := Option.map_eq_some_iff.mp hx
      rw [List.getElem?_map] at hqq
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
      obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hℓ'
      obtain ⟨hwf, hc⟩ := hframes n k ℓ hk hℓ
      exact .place hwf (by rw [hc]; exact hwb)
    | filter =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := fun vs => .value (.list (keepElements es vs)))
        (g := Meaning.collect P.precision .filter ls) hsub
        (fun vs ws hvw _ _ =>
          ⟨_, rfl, .value (forall_list (kept_means hvw (list_forall hlistv)))⟩)
      exact ⟨c, qs, .collect (.inl rfl) h1, h2, h3⟩
    | @sort descending =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := sortOut descending es)
        (g := Meaning.collect P.precision (.sort descending) ls) hsub
        (fun vs ws hvw _ _ => ⟨_, rfl, sort_means hlistv hvw⟩)
      exact ⟨c, qs, .collect (.inr (.inl ⟨_, rfl⟩)) h1, h2, h3⟩
    | @sum kind =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk
        (f := sumOut (.Amount (writtenAmount kind)) none)
        (g := Meaning.collect P.precision (.sum kind) ls) hsub
        (fun vs ws hvw _ hout => by
          rw [H.program.precision]
          refine fold_means (op := .add) (.inl rfl) hvw amount_means fun hmiss => hne ?_
          change (strict _ _).outcome = _
          rw [hout]
          exact hmiss)
      exact ⟨c, qs, .collect (.inr (.inr (.inl ⟨_, rfl⟩))) h1, h2, h3⟩
    | @product kind =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := fun vs =>
          if vs = [] then .veto (.computation .ListEmpty) else
            foldOut .Multiply (amount (writtenAmount kind) 1) vs)
        (g := Meaning.collect P.precision (.product kind) ls) hsub
        (fun vs ws hvw _ hout => by
          rw [H.program.precision]
          unfold Meaning.collect
          simp only
          cases hvw with
          | nil =>
            exact ⟨_, ite_eq_left rfl, by
              rw [ite_eq_left rfl]; exact .computation .listEmpty⟩
          | cons hx hxs =>
            simp only [reduceCtorEq, ite_false]
            refine fold_means (op := .multiply) (.inr rfl) (.cons hx hxs) amount_means
              fun hmiss => hne ?_
            change (strict _ _).outcome = _
            rw [hout]
            rw [ite_eq_right (by simp)]
            exact hmiss)
      exact ⟨c, qs, .collect (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))) h1, h2, h3⟩
    | unique =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := Specification.uniqueOut)
        (g := Meaning.collect P.precision .unique ls) hsub
        (fun vs ws hvw _ _ => ⟨_, rfl, unique_means hvw⟩)
      exact ⟨c, qs, .collect (.inr (.inr (.inr (.inr (.inl rfl))))) h1, h2, h3⟩
    | index =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := Specification.indexOut)
        (g := Meaning.collect P.precision .index ls) hsub
        (fun vs ws hvw _ _ => ⟨_, rfl, index_means hvw⟩)
      exact ⟨c, qs, .collect (.inr (.inr (.inr (.inr (.inr rfl))))) h1, h2, h3⟩
    | @junction β =>
      obtain ⟨c, qs, h1, h2, h3⟩ := joined_means (β := β)
        (ps := ks.map (⟨·, ebody⟩)) (ss := ls.map fun ℓ => Meaning.Site.term (Φ.extend ℓ) b)
        (α := analysisAt answer.entries.val) (P := P) (σ := σ) (p := p)
        (request := request) (frames := answer.frames.val) (by simp [hkll])
        (fun n q y d hqq hy hm => by
          rw [List.getElem?_map] at hqq hy
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
          obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
          exact hbody n k ℓ hk hℓ d (hsub _ hm))
        (fun q d hqq hm => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hqq
          exact H.boolean (hsub _ hm) hot.2)
      exact ⟨c, qs, .quantifier h1, h2, h3⟩
    | @find y =>
      obtain ⟨yn, yk, hyn, hyt, hyk⟩ := hfind y rfl
      obtain ⟨c, qs, h1, h2, h3⟩ := chosen_means (α := analysisAt answer.entries.val) (P := P)
        (σ := σ) (p := p) (request := request) (frames := answer.frames.val) (reads := reads)
        (d := none) (last := fun _ a rs => a = Meaning.fixed (.computation .noMatch) ∧ rs = [])
        (fun w W _ _ => ⟨_, _, ⟨rfl, rfl⟩, fixed_means (.computation .noMatch), .nil⟩)
        (cs := ks.map fun k => (⟨k, ebody⟩, ⟨k, y⟩))
        (ss := ls.map fun ℓ => (Meaning.Site.term (Φ.extend ℓ) b,
          Meaning.Site.term (Φ.extend ℓ) (.binder Φ.bound.length)))
        (w := true) (W := True) (by simp [hkll]) (by simp) hsub
        (fun n c y' hcc hy => by
          rw [List.getElem?_map] at hcc hy
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hcc
          obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
          refine ⟨fun d hm => ⟨hbody n k ℓ hk hℓ d hm, H.boolean hm hot.2⟩, fun d hm => ?_⟩
          obtain ⟨hwf, -⟩ := hframes n k ℓ hk hℓ
          exact H.term hm hwf (by rw [hcountv, ← hyk]; exact .binder hyn hyt))
      exact ⟨c, qs, .find h1, h2, h3⟩

theorem Here.foundTotal (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {F elist ebody escope : Usize} {t b : Meaning.Term}
    (hterm : node.term = .Each ⟨.Sum (.Loose F), elist, ebody, escope⟩)
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    Found p request answer P σ e reads (.term Φ (.total F.val none t b)) := by
  obtain ⟨x, hx, ⟨r, hxo, ha, hr⟩ | ⟨es, ls, ks, hxo, hlistv, hkll, hframes, hbody, hwalk, ha, hr,
    -⟩⟩ := H.each hΦ hterm hwl hwb
  · exact ⟨_, _, .total (.veto hxo), by rw [ha]; exact hx.analysis,
      by rw [hr]; exact .cons hx.demanded .nil⟩
  · have hne := H.named
    rw [ha, Provenance.dependent_outcome] at hne
    obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := sumOut (.Loose F) none)
      (g := fun ws => Meaning.measured F.val none
        (Meaning.fold P.precision .add (.number 0) (ws.map Meaning.base)))
      (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
      (fun vs ws hvw _ hout => by
        rw [H.program.precision]
        refine total_out (owner := none) (fun _ => .measure) hvw ?_
        change (strict _ _).outcome ≠ _ at hne
        rw [hout] at hne
        exact hne)
    exact ⟨_, _, .total (.value hxo ⟨ls, rfl, .nobody rfl h1⟩),
      by rw [ha]; exact dependent_means hx.analysis h2,
      by rw [hr]; exact .cons hx.demanded h3⟩

theorem Here.foundTotalOwned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {F a' elist ebody escope : Usize} {t' t b : Meaning.Term}
    (hterm : node.term = .Each ⟨.Sum (.Owned F a'), elist, ebody, escope⟩)
    (hwa : WrittenTerm p (countAt p answer.frames.val e.place.frame) a' t')
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    Found p request answer P σ e reads (.term Φ (.total F.val (some t') t b)) := by
  obtain ⟨x, hx, ⟨r, hxo, ha, hr⟩ | ⟨es, ls, ks, hxo, hlistv, hkll, hframes, hbody, hwalk, ha, hr,
    ⟨ln, hot⟩, -⟩⟩ := H.each hΦ hterm hwl hwb
  · exact ⟨_, _, .total (.veto hxo), by rw [ha]; exact hx.analysis,
      by rw [hr]; exact .cons hx.demanded .nil⟩
  · have hne := H.named
    rw [ha, Provenance.dependent_outcome] at hne
    obtain ⟨m, -, -, ⟨path, -, hspells⟩, -⟩ := hot
    have hq : ((⟨e.place.frame, a'⟩ : Place), true) ∈ reads := by
      rw [hr]
      simp only [eachOf, sumRule]
      split <;> simp [headed]
    obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hΦ hq hwa hspells
      (rest := fun w => Meaning.Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b)
        (fun vs => Meaning.measured F.val w
          (Meaning.fold P.precision .add (.number 0) (vs.map Meaning.base))))
      (a := (eachOf (analysisAt answer.entries.val) e.place.frame (.Sum (.Owned F a')) es ks
        ebody).1)
      (rs := (eachOf (analysisAt answer.entries.val) e.place.frame (.Sum (.Owned F a')) es ks
        ebody).2)
      (fun hn => by simp only [eachOf, sumRule, hn, and_self])
      (fun w i hs hwi => by
        simp only [eachOf, sumRule, hs, headed] at hne hr ⊢
        rw [Provenance.dependent_outcome] at hne
        refine ⟨(strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val))
          (sumOut (.Owned F a') (some w)), primitiveReads (analysisAt answer.entries.val)
            (ks.map (⟨·, ebody⟩))), rfl, hwalk (f := sumOut (.Owned F a') (some w)) (fun q hq => by
          rw [hr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) ?_⟩
        intro vs ws hvw _ hout
        rw [H.program.precision]
        refine total_out (owner := some w) (fun _ => .owned hwi) hvw ?_
        rw [hout] at hne
        exact hne)
    exact ⟨_, _, .total (.value hxo ⟨ls, rfl, h1⟩),
      by rw [ha]; exact dependent_means hx.analysis h2,
      by rw [hr]; exact .cons hx.demanded h3⟩

/-! ## Request values and parameters -/

/-- What the parameter of a written instance is. -/
structure Placed (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (φ : Usize) (i : Meaning.Instance) (frame : Frame)
    (definition : Definition) (x : Usize) (parameter : Parameter) (D : Meaning.Definition)
    (q : Meaning.Parameter) (d : Usize) : Prop where
  inst : WrittenInstance p request frames φ i
  isIn : InstanceIs p request frames φ i frame d definition
  at' : definition.parameters.val[x.val]? = some parameter
  ofP : P.definitionOf i = some D
  atP : D.parameters[x.val]? = some q
  written : WrittenParameter p definition.parameters.val.length parameter q
  key : ∀ key, Specification.KeyOf p request frames ⟨φ, parameter.term⟩ key ↔
    key = i.path ++ [.label q.label]
  given' : match givenIn request frame.part x, σ (i.path ++ [.label q.label]) with
    | none, none => True
    | some g, some v => WrittenGiven (measureOf parameter.declared ≠ none) g v
    | _, _ => False

theorem placed (h : AnswerOf p limits request answer) (hP : WrittenProgram p P)
    (hσ : WrittenRequest p request σ) {φ : Usize} {i : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i) {definition : Definition}
    (hd : definitionAt p answer.frames.val φ = some definition) {x : Nat} {parameter : Parameter}
    (hx : definition.parameters.val[x]? = some parameter) :
    ∃ (frame : Frame) (u : Usize) (D : Meaning.Definition) (q : Meaning.Parameter) (d : Usize),
      u.val = x ∧
        Placed p request answer.frames.val P σ φ i frame definition u parameter D q d := by
  obtain ⟨frame, d, definition', hii⟩ := instance_is h hi
  have hsame := hii.atFrame
  rw [hd] at hsame
  obtain rfl := Option.some.inj hsame
  obtain ⟨u, rfl⟩ := exists_index definition.parameters (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨D, hDn, hD⟩ := written_definition hP hii.isOf
  obtain ⟨q, hq, hw⟩ := written_parameter hD hx
  have hgiven := hσ.2 _ _ _ _ u parameter hii.part hii.isOf hx
  rw [hw.label] at hgiven
  refine ⟨frame, u, D, q, d, rfl, hi, hii, hx, ?_, hq, hw, fun key => ?_, hgiven⟩
  · unfold Meaning.Program.definitionOf
    rw [hii.index]
    exact hDn
  · rw [key_of h hi hii hx, hw.label]

theorem Here.foundGiven (H : Here p limits request answer P σ e reads node frame)
    {i : Meaning.Instance} {frame' : Frame} {definition : Definition} {x : Usize}
    {parameter : Parameter} {D : Meaning.Definition} {q : Meaning.Parameter} {dn : Usize}
    (hp : Placed p request answer.frames.val P σ e.place.frame i frame' definition x parameter D q
      dn) (hpl : e.place.term = parameter.given) :
    Found p request answer P σ e reads (.given i x.val) := by
  have hframe := hp.isIn.at'
  have hsame := hframe
  rw [H.atFrame] at hsame
  obtain rfl := Option.some.inj hsame
  obtain ⟨hscoped, -, htyped⟩ := premises_definition H.isAnswer.premises hp.isIn.isOf
  obtain ⟨-, -, -, -, -, hparams, -⟩ := hscoped
  obtain ⟨-, ⟨node', hn, -, hterm⟩, -⟩ := hparams x parameter hp.at'
  rw [← hpl, H.atTerm] at hn
  obtain rfl := Option.some.inj hn
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame'', definition', parameter', hf', hdef', hx', hrule⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hp.isIn.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  rw [hp.at'] at hx'
  obtain rfl := Option.some.inj hx'
  have hgivenPart : provided request frame x = givenIn request frame.part x := rfl
  rw [hgivenPart] at hrule
  have hgiven := hp.given'
  have hw := hp.written
  have hfi := instance_frame hp.inst hp.isIn
  have hcount := countAt_of hp.isIn.atFrame
  -- the offset of the request
  have hoffset : (offsetOf request.instant).val = σ.instant.offset := by
    rw [← H.data.1, offset_means]
  have hvalid := offset_valid H.isAnswer.instant_valid
  have hmade : ∀ {a rs}, Meaning.Provides P σ i q a rs →
      WrittenAnalysis p request answer.frames.val (analysisAt answer.entries.val e.place) a →
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val)) reads
        rs → Found p request answer P σ e reads (.given i x.val) := fun h1 h2 h3 =>
    ⟨_, _, .given hp.ofP hp.atP h1, h2, h3⟩
  cases hg : givenIn request frame.part x with
  | none =>
    rw [hg] at hgiven hrule
    have hs : σ (i.path ++ [.label q.label]) = none := by
      cases hs : σ (i.path ++ [.label q.label]) with
      | none => rfl
      | some v => rw [hs] at hgiven; exact absurd hgiven id
    simp only at hrule
    obtain ⟨rfl, hrule⟩ := hrule
    cases hlist : q.list with
    | true =>
      have hne : parameter.declared.list ≠ none := by
        have := hw.list
        rw [hlist] at this
        exact Option.isSome_iff_ne_none.mp this
      simp only [hne, ite_false] at hrule
      exact hmade (.noElements hs hlist)
        (by rw [hrule]; exact settled_means (.list rfl (by simp))) .nil
    | false =>
      have heq : parameter.declared.list = none := by
        have := hw.list
        rw [hlist] at this
        simpa using this
      simp only [heq, ite_true] at hrule
      refine hmade (.nothing hs hlist) ?_ .nil
      have hkeys : WrittenKeys p request answer.frames.val
          {(⟨e.place.frame, parameter.term⟩ : Place)} {i.path ++ [.label q.label]} := by
        refine ⟨fun r hr => ?_, ?_⟩
        · rw [Set.mem_singleton_iff] at hr
          exact ⟨_, hr ▸ (hp.key _).mpr rfl⟩
        · ext key
          simp [hp.key]
      rw [hrule]
      refine ⟨?_, hkeys, hkeys⟩
      simp only
      rw [hkeys.2]
      exact .missing hkeys.1
  | some g =>
    rw [hg] at hgiven hrule
    cases hs : σ (i.path ++ [.label q.label]) with
    | none => rw [hs] at hgiven; exact absurd hgiven id
    | some v =>
      rw [hs] at hgiven
      simp only at hgiven
      have hnotrows : (∀ ns, g ≠ .Rows ns) → (∀ n, v ≠ .rows n) →
          Found p request answer P σ e reads (.given i x.val) := by
        intro hnr hnr'
        have hrule' : match measureOf parameter.declared with
            | some m => GivenMeasure p answer.frames.val (analysisAt answer.entries.val)
                e.place (offsetOf request.instant) m.family parameter.owner g
                (analysisAt answer.entries.val e.place) reads
            | none => (analysisAt answer.entries.val e.place) =
                constant (givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g) ∧
                reads = [] := by
          cases g with
          | Rows ns => exact absurd rfl (hnr ns)
          | Item _ => exact hrule
          | List _ => exact hrule
        have hqm := hw.measure
        cases hmo : measureOf parameter.declared with
        | none =>
          rw [hmo] at hrule' hqm hgiven
          simp only at hrule'
          have hqn : q.measure = none := by
            cases hqn : q.measure with
            | none => rfl
            | some _ => rw [hqn] at hqm; exact absurd hqm id
          obtain ⟨o, ho, hwo⟩ := given_out_means (p := p) (request := request)
            (frames := answer.frames.val) (w := none) (scale := fun _ => 0)
            (reader := ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩)
            hoffset hvalid (fun _ => .measure) (fun _ => rfl) hgiven hnr
          exact hmade (.plain hs hqn (no_units (by simp) hgiven) ho)
            (by rw [hrule'.1]; exact constant_means hwo) (by rw [hrule'.2]; exact .nil)
        | some m =>
          rw [hmo] at hrule' hqm hgiven
          simp only at hrule'
          cases hqs : q.measure with
          | none => rw [hqs] at hqm; exact absurd hqm id
          | some Fω =>
            obtain ⟨F, ω⟩ := Fω
            rw [hqs] at hqm
            obtain ⟨rfl, howner'⟩ := hqm
            unfold GivenMeasure at hrule'
            cases hown : parameter.owner with
            | none =>
              rw [hown] at hrule' howner'
              cases ω with
              | some _ => exact absurd howner' id
              | none =>
                simp only at hrule'
                obtain ⟨o, ho, hwo⟩ := given_out_means (p := p) (request := request)
                  (frames := answer.frames.val) (w := none)
                  (scale := P.scale m.family.val [] [])
                  (reader := ⟨m.family, none, scaleOf p m.family [] [],
                    offsetOf request.instant⟩)
                  hoffset hvalid (fun _ => .measure)
                  (fun u => scale_means (request := request) H.program
                    (frames := answer.frames.val) m.family [] .nil u) hgiven hnr
                exact hmade (.measures hs hqs hnr' (.nobody rfl (.literals ho)))
                  (by rw [hrule'.1]; exact constant_means hwo) (by rw [hrule'.2]; exact .nil)
            | some a =>
              rw [hown] at hrule' howner'
              cases ω with
              | none => exact absurd howner' id
              | some t =>
                simp only at hrule' howner'
                obtain ⟨-, -, hmeas, -⟩ := htyped.1 parameter (List.mem_of_getElem? hp.at')
                obtain ⟨hby, hnby⟩ := hmeas m hmo
                have hspells : ∃ path, OwnerSpells p a path := by
                  by_cases hb : IsBy m.owned
                  · obtain ⟨path, hpath⟩ := hb
                    obtain ⟨e2, he2, -, hsp2⟩ := hby path hpath
                    rw [hown] at he2
                    obtain rfl := Option.some.inj he2
                    exact ⟨path, hsp2⟩
                  · have := hnby hb
                    rw [hown] at this
                    cases this
                obtain ⟨path, hspells⟩ := hspells
                have hq' : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by
                  split at hrule'
                  · rw [hrule'.2]; simp
                  · obtain ⟨_, -, hh⟩ := hrule'
                    have := congrArg Prod.snd hh
                    simp only [headed] at this
                    rw [this]
                    exact List.mem_cons_self
                obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hfi hq' (by rw [hcount]; exact howner')
                  hspells (rs := reads) (a := analysisAt answer.entries.val e.place)
                  (rest := fun w => Meaning.Sized P m.family.val v.units
                    (fun scale => Meaning.givenOut σ.instant.offset m.family.val w scale v) w)
                  (fun hn => by rw [hn] at hrule'; exact hrule')
                  (fun w i' hsome hwi' => by
                    rw [hsome] at hrule'
                    simp only at hrule'
                    obtain ⟨d', hod, hh⟩ := hrule'
                    refine ⟨_, hh, ?_⟩
                    have hr := congrArg Prod.snd hh
                    simp only [headed] at hr
                    rw [← units_means hgiven]
                    exact H.scaled hwi' hod
                      (by rw [hr]; exact fun y hy => List.mem_cons_of_mem _ hy)
                      (fun s s' hss => given_out_means (p := p) (request := request)
                        (frames := answer.frames.val)
                        (reader := ⟨m.family, some w, s, offsetOf request.instant⟩)
                        hoffset hvalid (fun _ => .owned hwi') hss hgiven hnr))
                exact hmade (.measures hs hqs hnr' h1) h2 h3
      cases hgiven with
      | item _ => exact hnotrows (fun ns => by simp) fun n => by simp
      | list _ => exact hnotrows (fun ns => by simp) fun n => by simp
      | @rows ns =>
        obtain ⟨rfl, d', is, hrd, ⟨hisl, hisi⟩, hval⟩ := hrule
        have hqr : q.rows = some d'.val := by
          rw [← hw.rows, hrd]
          rfl
        have hqn : q.measure = none := by
          have hmn : measureOf parameter.declared = none := by
            unfold rowDefinition at hrd
            unfold measureOf
            split at hrd
            · next hb => rw [hb]
            · next hb => rw [hb]
            · cases hrd
          have hqm := hw.measure
          rw [hmn] at hqm
          cases hqn : q.measure with
          | none => rfl
          | some _ => rw [hqn] at hqm; exact absurd hqm id
        refine hmade (.rows hs hqr hqn) ?_ .nil
        rw [hval]
        refine settled_means (.list (by simp [Meaning.Instance.rows, hisl])
          fun n x' ℓ hx' hℓ => ?_)
        rw [List.getElem?_map] at hx'
        obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hx'
        unfold Meaning.Instance.rows at hℓ
        rw [List.getElem?_map] at hℓ
        obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp hℓ
        obtain ⟨hnl, hnn⟩ := List.getElem?_eq_some_iff.mp hn'
        rw [List.getElem_range] at hnn
        subst hnn
        have hnl' : n < ns.val.length := by simpa using hnl
        obtain ⟨u, rfl⟩ := exists_index ns hnl'
        have hmade := hisi u w _ hw' (List.getElem?_eq_getElem hnl')
        rw [← hw.label]
        exact .ready (.instance' (.row (place := e.place) (x := x.val)
          hframe hp.isIn.atFrame hp.at' hpl hmade hfi))

/-- Reads from what is known of every one. -/
theorem reads_of {A B : Type} : ∀ {l : List A} {R : Nat → A → B → Prop},
    (∀ (n : Nat) a, l[n]? = some a → ∃ b, R n a b) →
    ∃ l' : List B, l.length = l'.length ∧
      ∀ (n : Nat) a b, l[n]? = some a → l'[n]? = some b → R n a b
  | [], _, _ => ⟨[], rfl, by simp⟩
  | a :: l, R, h => by
    obtain ⟨b, hb⟩ := h 0 a rfl
    obtain ⟨l', hl, hr⟩ := reads_of (l := l) (R := fun n => R (n + 1)) fun n a ha => h (n + 1) a ha
    refine ⟨b :: l', by simp [hl], fun n a' b' ha hb' => ?_⟩
    cases n with
    | zero =>
      obtain rfl : a = a' := by simpa using ha
      obtain rfl : b = b' := by simpa using hb'
      exact hb
    | succ n => exact hr n a' b' (by simpa using ha) (by simpa using hb')

theorem Here.foundParameter (H : Here p limits request answer P σ e reads node frame)
    {i : Meaning.Instance} {frame' : Frame} {definition : Definition} {x : Usize}
    {parameter : Parameter} {D : Meaning.Definition} {q : Meaning.Parameter} {dn : Usize}
    (hp : Placed p request answer.frames.val P σ e.place.frame i frame' definition x parameter D q
      dn) (hpl : e.place.term = parameter.term) :
    Found p request answer P σ e reads (.parameter i x.val) := by
  have hframe := hp.isIn.at'
  have hsame := hframe
  rw [H.atFrame] at hsame
  obtain rfl := Option.some.inj hsame
  obtain ⟨hscoped, -, -⟩ := premises_definition H.isAnswer.premises hp.isIn.isOf
  obtain ⟨-, -, -, -, -, hparams, -⟩ := hscoped
  obtain ⟨⟨node', hn, -, hterm⟩, -, -, hkind, -, -⟩ := hparams x parameter hp.at'
  rw [← hpl, H.atTerm] at hn
  obtain rfl := Option.some.inj hn
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame'', definition', parameter', hf', hdef', hx', hrest⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hp.isIn.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  rw [hp.at'] at hx'
  obtain rfl := Option.some.inj hx'
  have hplace : e.place = ⟨e.place.frame, parameter.term⟩ := by
    rw [← hpl]
  have hgivenPart : provided request frame x = givenIn request frame.part x := rfl
  have hgiven := hp.given'
  have hw := hp.written
  have hfi := instance_frame hp.inst hp.isIn
  have hcount := countAt_of hp.isIn.atFrame
  have hsub : (Specification.raw p request (analysisAt answer.entries.val) frame
      parameter e.place x).reads ⊆ reads := by
    rcases hrest with ⟨-, -, hr⟩ | ⟨v, k, -, -, -, -, hr⟩
    · rw [hr]
    · rw [hr]; exact fun _ h => List.mem_append_left _ h
  -- what the parameter is before its predicates
  have hraw : ∃ a rs f, Meaning.Gives' σ i x.val q f a rs ∧
      WrittenAnalysis p request answer.frames.val (Specification.raw p request
        (analysisAt answer.entries.val) frame parameter e.place x).reading a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (Specification.raw p request (analysisAt answer.entries.val) frame parameter e.place
          x).reads rs ∧
      ∀ m : Usize, WrittenOut p request answer.frames.val (.veto (refusal e.place
        (Specification.raw p request (analysisAt answer.entries.val) frame parameter e.place
          x).provided m)) (.veto (f m.val)) := by
    unfold Specification.raw at hsub ⊢
    rcases written_argument H.isAnswer hp.inst hframe x with ⟨harg, hnarg⟩ |
      ⟨place, Φa, ta, harg, hsarg, hΦa, hwa⟩
    · simp only [harg, hgivenPart] at hsub ⊢
      have hsite : WrittenSite p request answer.frames.val ⟨e.place.frame, parameter.given⟩
          (.given i x.val) := .given hp.inst hp.isIn.atFrame hp.at' rfl
      cases hg : givenIn request frame.part x with
      | some g =>
        rw [hg] at hgiven
        simp only [hg] at hsub ⊢
        cases hs : σ (i.path ++ [.label q.label]) with
        | none => rw [hs] at hgiven; exact absurd hgiven id
        | some v =>
          obtain ⟨b, hb⟩ := H.site (d := true) (hsub (by simp)) hsite
          refine ⟨b, _, _, .request hnarg hs, hb.analysis, .cons hb.demanded .nil, fun m => ?_⟩
          simp only [refusal, ite_true, Meaning.ofData]
          exact .invalidData (by rw [hplace]; exact (hp.key _).mpr rfl)
      | none =>
        rw [hg] at hgiven
        simp only [hg] at hsub ⊢
        have hs : σ (i.path ++ [.label q.label]) = none := by
          cases hs : σ (i.path ++ [.label q.label]) with
          | none => rfl
          | some v => rw [hs] at hgiven; exact absurd hgiven id
        have hdefault := hw.default
        cases hdf : parameter.default with
        | some a =>
          rw [hdf] at hdefault
          simp only [hdf] at hsub ⊢
          cases hqd : q.default with
          | none => rw [hqd] at hdefault; exact absurd hdefault id
          | some t =>
            rw [hqd] at hdefault
            obtain ⟨b, hb⟩ := H.term (f := e.place.frame) (a := a) (d := true) (hsub (by simp)) hfi
              (by rw [hcount]; exact hdefault)
            exact ⟨b, _, _, .default hnarg hs hqd, hb.analysis, .cons hb.demanded .nil,
              fun m => .computation .program⟩
        | none =>
          rw [hdf] at hdefault
          simp only [hdf] at hsub ⊢
          have hqd : q.default = none := by
            cases hqd : q.default with
            | none => rfl
            | some t => rw [hqd] at hdefault; exact absurd hdefault id
          obtain ⟨b, hb⟩ := H.site (d := true) (hsub (by simp)) hsite
          exact ⟨b, _, _, .nothing hnarg hs hqd, hb.analysis, .cons hb.demanded .nil,
            fun m => .computation .program⟩
    · simp only [harg] at hsub ⊢
      obtain ⟨b, hb⟩ := H.term (f := place.frame) (a := place.term) (d := true) (hsub (by simp))
        hΦa hwa
      exact ⟨b, _, _, .argument hsarg, hb.analysis, .cons hb.demanded .nil,
        fun m => .computation .program⟩
  obtain ⟨a, rs, f, hgives, hwa, hrs, href⟩ := hraw
  rcases hrest with ⟨hstop, ha, hr⟩ | ⟨v, k, hv, hne, hpred, ha, hr⟩
  · refine ⟨a, rs, .parameter hp.ofP hp.atP hgives ?_, by rw [ha]; exact hwa,
      by rw [hr]; exact hrs⟩
    refine hstop.imp (fun hno hval => ?_) fun hnone => ?_
    · obtain ⟨v, hv⟩ := (value_iff hwa).mpr hval
      exact hno v hv
    · have := hw.predicates.length_eq
      rw [hnone] at this
      exact List.length_eq_zero_iff.mp this.symm
  · have hao := hwa.outcome
    rw [hv] at hao
    generalize hae : a.outcome = y at hao
    cases hao with
    | @value _ v' hvw =>
      obtain ⟨fk, caller, hfk, hcaller, hks, hki, -, hkimp, -, w, hkv, hkw⟩ := hpred
      have hkind' : scopeAt p fk = some (.Predicate dn x) := by
        unfold scopeAt
        rw [hks]
        exact hkind
      rw [hframe] at hcaller
      obtain rfl := Option.some.inj hcaller
      have hk : WrittenFrame p request answer.frames.val k (.mk i [.ready v']) := by
        refine .mk hfk hkind' rfl (by rw [hki]; exact hframe) hkimp
          (by rw [hki]; exact hp.inst) (by rw [hkv]; rfl) ?_
        intro n b v1 hb hv1
        rw [hkv] at hb
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv1
          subst hb hv1
          rw [bound, hkw]
          exact .ready hvw
        | succ n => simp at hb
      have hkd : countAt p answer.frames.val k = definition.parameters.val.length :=
        countAt_of (definitionAt_scope hfk hkind' rfl hp.isIn.isOf)
      -- the checks
      let cs : List Place := parameter.predicates.val.map fun c => ⟨k, c.condition⟩
      let checks : List Reading := parameter.predicates.val.map fun c => Specification.check
        (refusal e.place (Specification.raw p request (analysisAt answer.entries.val) frame
          parameter e.place x).provided c.message)
        (analysisAt answer.entries.val ⟨k, c.condition⟩)
      have hcl : cs.length = checks.length := by simp [cs, checks]
      obtain ⟨cks, h1, h2, h3, h4⟩ := walk_reads (p := p) (request := request)
        (frames := answer.frames.val) (fun _ _ h => definitive_iff h) (fun _ _ h => hard_iff h)
        checks (q.predicates.map fun c => Meaning.Site.term (.mk i [.ready v']) c.condition)
        (fun n b => ∃ c c' b', parameter.predicates.val[n]? = some c ∧ q.predicates[n]? = some c' ∧
          IsRead p request answer.frames.val P σ (analysisAt answer.entries.val)
            ⟨k, c.condition⟩ (.term (.mk i [.ready v']) c'.condition) b' ∧
          b = Meaning.checked (f c'.message) b')
        true True (by simpa [checks] using hw.predicates.length_eq) (by simp)
        (fun n b hb => by
          have hnl := (List.getElem?_eq_some_iff.mp hb).1
          have hget := read_get hb
          simp only [checks] at hget
          rw [List.getElem?_map] at hget
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hget
          have hc' := List.getElem?_eq_getElem (l := q.predicates) (i := n) (by
            rw [← hw.predicates.length_eq]; exact (List.getElem?_eq_some_iff.mp hc).1)
          obtain ⟨hm, hcond⟩ := get_of_forall hw.predicates hc hc'
          obtain ⟨b', hb'⟩ := H.term (f := k) (a := c.condition) (by
            rw [hr]
            refine List.mem_append_right _ (List.mem_of_getElem? (i := n)
              (List.getElem?_zip_eq_some.mpr ⟨?_, List.getElem?_eq_getElem (i := n)
                (by rw [demand_length]; exact hnl)⟩))
            rw [List.getElem?_map, hc]; rfl) hk (by rw [hkd]; exact hcond)
          refine ⟨_, checked_means hb'.analysis (href c.message), c, _, b', hc, hc', hb', ?_⟩
          rw [hm])
      obtain ⟨o, ho, hwo⟩ := strict_written h2 (f := fun _ => .value v)
        (g := fun _ => some (.value v')) (fun _ _ _ _ _ => ⟨_, rfl, .value hvw⟩)
      -- the reads of the conditions
      obtain ⟨qs, hql, hqs⟩ := reads_of (l := cks)
        (R := fun n (y : Meaning.Read) (z : Meaning.Read) => ∃ c c',
          parameter.predicates.val[n]? = some c ∧ q.predicates[n]? = some c' ∧
          IsRead p request answer.frames.val P σ (analysisAt answer.entries.val)
            ⟨k, c.condition⟩ z.site z.analysis ∧ y.site = z.site ∧ y.demanded = z.demanded ∧
          y.analysis = Meaning.checked (f c'.message) z.analysis)
        (fun n y hy => by
          obtain ⟨hsite, c, c', b', hc, hc', hb', hcb⟩ := h3 n y hy
          rw [List.getElem?_map, hc'] at hsite
          have hsite' := Option.some.inj hsite
          exact ⟨⟨y.site, b', y.demanded⟩, c, c', hc, hc', by rw [← hsite']; exact hb', rfl, rfl,
            hcb⟩)
      have hflags : List.Forall₂ (ReadIs p request answer.frames.val P σ
          (analysisAt answer.entries.val))
          (cs.zip (demandUntil Reading.Hard (readUntil Reading.Definitive checks))) qs := by
        have hlen := h4.length_eq
        simp only [demandFrom, ite_true] at hlen
        have hle : (readUntil Reading.Definitive checks).length ≤ checks.length := by
          by_contra hc
          have := read_get (List.getElem?_eq_getElem (l := readUntil Reading.Definitive checks)
            (i := checks.length) (by omega))
          simp at this
        refine forall_of_get ?_ ?_
        · rw [List.length_zip, ← hql, ← hlen, demand_length]
          omega
        · intro n r z hrn hz
          obtain ⟨hcn, hdn⟩ := List.getElem?_zip_eq_some.mp hrn
          have hnl := (List.getElem?_eq_some_iff.mp hz).1
          have hy := List.getElem?_eq_getElem (l := cks) (i := n) (by omega)
          obtain ⟨c, c', hc, -, hread, -, hdem, -⟩ := hqs n _ _ hy hz
          simp only [cs] at hcn
          rw [List.getElem?_map, hc] at hcn
          have hrc : r.1 = ⟨k, c.condition⟩ := (Option.some.inj hcn).symm
          refine ⟨by rw [hrc]; exact hread, ?_⟩
          rw [← hdem]
          exact get_of_forall h4 hdn hy
      have hqne : q.predicates ≠ [] := by
        intro hnil
        have := hw.predicates.length_eq
        rw [hnil] at this
        exact hne (List.length_eq_zero_iff.mp this)
      refine ⟨_, _, .refined hp.ofP hp.atP hgives hae hqne (.mk ⟨cks, hql, ?_, .mk h1 ho⟩), ?_, ?_⟩
      · intro n c z y hc hz hy
        obtain ⟨-, c', -, hc', -, hs1, hs2, hs3⟩ := hqs n y z hy hz
        rw [hc] at hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨hs1, hs2, hs3⟩
      · rw [ha]
        exact dependent_means hwa hwo
      · rw [hr]
        exact forall_append hrs hflags

/-! ## The rule of every site -/

theorem Here.found (H : Here p limits request answer P σ e reads node frame) {s : Meaning.Site}
    (hs : WrittenSite p request answer.frames.val e.place s) :
    Found p request answer P σ e reads s := by
  have hrule := H.rule
  cases hs with
  | parameter hi hd hx hpl =>
    obtain ⟨_, u, D, q, d, rfl, hp⟩ := placed H.isAnswer H.program H.data hi hd hx
    exact H.foundParameter hp hpl
  | given hi hd hx hpl =>
    obtain ⟨_, u, D, q, d, rfl, hp⟩ := placed H.isAnswer H.program H.data hi hd hx
    exact H.foundGiven hp hpl
  | term hn hnot hΦ ht =>
    have hat : ∀ {node'}, p.terms.val[e.place.term.val]? = some node' → node' = node :=
      fun hn' => Option.some.inj (hn'.symm.trans H.atTerm)
    rw [hat hn] at hnot
    cases ht with
    | boolean hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .boolean (by rw [hrule.1]; exact settled_means .boolean)
    | number hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .number (by rw [hrule.1]; exact settled_means .number)
    | ratio hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .ratio (by rw [hrule.1]; exact settled_means .ratio)
    | text hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .text (by rw [hrule.1]; exact settled_means .text)
    | date hn' hterm =>
      rw [hat hn'] at hterm
      have hty := H.typed
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      refine found_nothing hrule.2 .date ?_
      rw [hrule.1, ← H.data.1, offset_means, ← placed_date_means]
      exact settled_means
        (.date (placedDate_valid hty.2 (offset_valid H.isAnswer.instant_valid)))
    | time hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      refine found_nothing hrule.2 .time ?_
      rw [hrule.1, ← H.data.1, offset_means, ← placed_time_means]
      exact settled_means .time
    | instant hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      refine found_nothing hrule.2 .instant ?_
      rw [hrule.1, ← H.data.1]
      exact settled_means (.date H.isAnswer.instant_valid)
    | veto hn' hterm =>
      rename_i kind m
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      cases kind with
      | user => exact found_nothing hrule.2 .user (by rw [hrule.1]; exact fixed_means .user)
      | computation =>
        exact found_nothing hrule.2 .computation
          (by rw [hrule.1]; exact fixed_means (.computation .program))
    | own hn' hterm =>
      rw [hat hn'] at hterm
      exact absurd hterm (hnot _)
    | parameter hn' hterm hl => exact H.foundRead hΦ (by rw [← hat hn']; exact hterm) hl
    | result hn' hterm hl => exact H.foundResult hΦ (by rw [← hat hn']; exact hterm) hl
    | binder hn' hterm => exact H.foundBinder hΦ (by rw [← hat hn']; exact hterm)
    | primitive hn' hterm hlen hw =>
      exact H.foundPrimitive hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | junction hn' hterm hlen hw =>
      exact H.foundJunction hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | choose hn' hterm hdw hlen hc hb =>
      exact H.foundChoose hΦ (by rw [← hat hn']; exact hterm) hdw hlen hc hb
    | isVeto hn' hterm hw => exact H.foundProbe hΦ (by rw [← hat hn']; exact hterm) hw
    | self hn' hterm => exact H.foundSelf hΦ (by rw [← hat hn']; exact hterm)
    | project hn' hterm hw => exact H.foundProject hΦ (by rw [← hat hn']; exact hterm) hw
    | list hn' hterm hlen hw => exact H.foundList hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | each hn' hterm hop hwl hwb =>
      exact H.foundEach hΦ (by rw [← hat hn']; exact hterm) hop hwl hwb
    | end' hn' hterm hw => exact H.foundEnd hΦ (by rw [← hat hn']; exact hterm) hw
    | quantity hn' hterm hown => exact H.foundQuantity (by rw [← hat hn']; exact hterm) hown
    | owned hn' hterm hown hw => exact H.foundOwned hΦ (by rw [← hat hn']; exact hterm) hown hw
    | magnitude hn' hterm hw => exact H.foundMagnitude hΦ (by rw [← hat hn']; exact hterm) hw
    | keep hn' hterm hlen hw => exact H.foundKeep hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | fresh hn' hterm hlen hw => exact H.foundFresh hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | freshOwned hn' hterm hlen hwa hw =>
      exact H.foundFreshOwned hΦ (by rw [← hat hn']; exact hterm) hlen hwa hw
    | total hn' hterm hop hwl hwb =>
      rename_i each F t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      simp only at hop
      subst hop
      exact H.foundTotal hΦ (by rw [← hat hn']; exact hterm) hwl hwb
    | totalOwned hn' hterm hop hwa hwl hwb =>
      rename_i each F a' t' t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      simp only at hop
      subst hop
      exact H.foundTotalOwned hΦ (by rw [← hat hn']; exact hterm) hwa hwl hwb
    | implicit hn' hterm => exact H.foundImplicit hΦ (by rw [← hat hn']; exact hterm)
    | apply hn' hterm hlen h1 h2 hl hlen' h3 h4 =>
      exact H.foundApply hΦ (by rw [← hat hn']; exact hterm)
        (.apply hn' hterm hlen h1 h2 hl hlen' h3 h4)

/-- A place that is read has an earlier entry. -/
theorem read_entry (h : IsAnswer p request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {reads : List (Place × Bool)}
    (hr : readPlaces answer.entries.val e.reads.val = reads.map fun r => (some r.1, r.2))
    {q : Place} {d : Bool} (hq : (q, d) ∈ reads) :
    ∃ j e', j < i ∧ answer.entries.val[j]? = some e' ∧ e'.place = q := by
  have hmem : (some q, d) ∈ readPlaces answer.entries.val e.reads.val := by
    rw [hr]
    exact List.mem_map.mpr ⟨_, hq, rfl⟩
  obtain ⟨r, hrm, hrq⟩ := List.mem_map.mp hmem
  obtain ⟨hp, -⟩ := Prod.mk.inj hrq
  obtain ⟨e', he', hq'⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  exact ⟨r.entry.val, e', h.before i hi r hrm, he', hq'⟩

/-- Every entry at a place that is written has the rule of its site, with what it reads. -/
theorem entry_found (h : AnswerOf p limits request answer) (hP : WrittenProgram p P)
    (hσ : WrittenRequest p request σ) : ∀ (i : Nat) (e : Entry), answer.entries.val[i]? = some e →
    ∃ reads, readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)) ∧
      ∀ s, WrittenSite p request answer.frames.val e.place s →
        Found p request answer P σ e reads s := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    obtain ⟨node, frame, hn, hframe, hscope, reads, hreads, hrule⟩ := h.isAnswer.ruled e hmem
    rw [← Provenance.analysisAt_entry h.isAnswer.once hmem] at hrule
    refine ⟨reads, hreads, fun s hs => Here.found (limits := limits) (node := node)
      (frame := frame) ⟨h, hP, hσ, hmem, hn, hframe, hscope, hrule, ?_, ?_⟩ hs⟩
    · intro q d hq
      obtain ⟨j, e', -, he', hp⟩ := read_entry h.isAnswer he hreads hq
      exact ⟨e', List.mem_of_getElem? he', hp⟩
    · intro q d s hq hs
      obtain ⟨j, e', hj, he', rfl⟩ := read_entry h.isAnswer he hreads hq
      obtain ⟨reads', -, hfound⟩ := ih j hj e' he'
      obtain ⟨a, rs, h1, h2, h3⟩ := hfound s hs
      refine ⟨a, h2, .mk h1 fun r hr => ?_⟩
      obtain ⟨_, _, hread, -⟩ := forall_mem h3 r hr
      exact hread.derived

end Entries

/-! ## The link -/

/-- Every entry of an answer has the analysis of its site, and reads what that reads. -/
theorem analyses_mean : AnalysesMean := by
  intro p limits request answer P σ hobtained hP hσ e he s hs
  obtain ⟨outlets, h⟩ := Theorems.obtained hobtained
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨reads, hreads, hfound⟩ := entry_found h hP hσ i e hi
  obtain ⟨a, rs, h1, h2, h3⟩ := hfound s hs
  have honce := h.isAnswer.once
  rw [Provenance.analysisAt_entry honce he] at h2
  refine ⟨a, rs, ⟨h1, fun r hr => ?_⟩, h2, ?_⟩
  · obtain ⟨_, _, hread, -⟩ := forall_mem h3 r hr
    exact hread.derived
  · have hlen : e.reads.val.length = reads.length := by
      have := congrArg List.length hreads
      simpa [readPlaces] using this
    refine forall_of_get (hlen.trans h3.length_eq) fun n r x hr hx => ?_
    have hnl := (List.getElem?_eq_some_iff.mp hr).1
    have hq := List.getElem?_eq_getElem (l := reads) (i := n) (by omega)
    obtain ⟨hread, hdem⟩ := get_of_forall h3 hq hx
    have hboth := congrArg (fun l => l[n]?) hreads
    simp only [readPlaces, List.getElem?_map, hr, hq, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hboth
    obtain ⟨hp, hd⟩ := hboth
    obtain ⟨e', he', hpl⟩ := Option.map_eq_some_iff.mp hp
    have hsite := hread.site
    have hana := hread.analysis
    rw [← hpl] at hsite hana
    rw [Provenance.analysisAt_entry honce (List.mem_of_getElem? he')] at hana
    exact ⟨e', he', hsite, hana, by rw [hd]; exact hdem⟩

/-- The results of an evaluation have the analyses of the results of the root. -/
theorem results_mean : ResultsMean := by
  intro p rk limits plan request answer P σ D h hi ha hP hσ hD
  have hA := eval_answer h hi ha
  obtain ⟨frame, dn, d, hii⟩ := instance_is hA (φ := 2#usize) .root
  have hidx : dn = p.root := by
    have := hii.index
    exact (UScalar.eq_of_val_eq this).symm
  subst hidx
  obtain ⟨hlen, hout⟩ := hA.isAnswer.outlets d hii.isOf
  obtain ⟨D', hDn, hwd⟩ := written_definition hP hii.isOf
  rw [hP.root, hD] at hDn
  obtain rfl := Option.some.inj hDn
  refine forall_of_get (hlen.trans hwd.results.length_eq) fun r n q hn hq => ?_
  have hrl := (List.getElem?_eq_some_iff.mp hn).1
  have ho := List.getElem?_eq_getElem (l := d.outlets.val) (i := r) (by omega)
  obtain ⟨n', hn', hpl⟩ := hout r _ ho
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨e, he, hpe⟩ := Option.map_eq_some_iff.mp hpl
  obtain ⟨-, hw⟩ := get_of_forall hwd.results ho hq
  have hmem := List.mem_of_getElem? he
  -- the result, read as any other place
  have hΦ := instance_frame .root hii
  have hwt : WrittenTerm p (countAt p answer.frames.val 2#usize) (d.outlets.val[r]).body
      q.body := by
    rw [countAt_of hii.atFrame]
    exact hw
  obtain ⟨b, hb⟩ : ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val)
      ⟨2#usize, (d.outlets.val[r]).body⟩ (.term (Meaning.Instance.root p.root.val).frame q.body)
      b := by
    refine read_term hA hP ⟨e, hmem, hpe⟩ (fun s hs => ?_) hΦ hwt
    obtain ⟨reads, -, hfound⟩ := entry_found hA hP hσ n.val e he
    rw [← hpe] at hs ⊢
    obtain ⟨a, rs, h1, h2, h3⟩ := hfound s hs
    refine ⟨a, h2, .mk h1 fun x hx => ?_⟩
    obtain ⟨_, _, hread, -⟩ := forall_mem h3 x hx
    exact hread.derived
  have hana := hb.analysis
  rw [← hpe, Provenance.analysisAt_entry hA.isAnswer.once hmem] at hana
  exact ⟨e, b, he, by rw [← hP.root]; exact hb.derived, hana⟩

end Lemma.Proofs
