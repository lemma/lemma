module
public import Proofs.PassedList

/-! Theorem 4, provenance (`CORE.md` 12), the sources of every outcome of an answer are without
duplicates (3.2): the functions of values and the rules give outcomes whose sources are, from
the operators' `dedup`, a single raised source, or the sources of an outcome read. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The sources of a violation are without duplicates. -/
def Outcome.Tidy (o : Outcome) : Prop := o.sources.Nodup

def Memo.Tidy (M : Memo) : Prop := ∀ π o, M π = some o → o.Tidy

theorem Outcome.Tidy.of_val (v : Value) : (Outcome.val v).Tidy := by
  simp [Outcome.Tidy, Outcome.sources]

theorem Ctx.raise_tidy (c : Ctx) (Φ : Frame) (r : Requirement) : (c.raise Φ r).Tidy := by
  simp [Outcome.Tidy, Ctx.raise, Outcome.sources]

theorem Outcome.tidy_of_violationOf {S : List Source} {o : Outcome} (ho : violationOf S = some o)
    (h : S.Nodup) : o.Tidy := by
  obtain ⟨hs, _⟩ := violationOf_sources ho
  unfold Outcome.Tidy
  rw [hs]
  exact h

theorem Sources.needed_nodup {ss : List Source} (h : ss.Nodup) : (Sources.needed ss).Nodup := by
  unfold Sources.needed
  split_ifs
  · exact h.filter _
  · exact h

theorem Sources.mayYet_nodup {ss : List Source} (h : ss.Nodup) : (Sources.mayYet ss).Nodup := by
  unfold Sources.mayYet
  split_ifs
  · exact h.filter _
  · exact h

theorem Outcome.needed_tidy {os : List Outcome} {o : Outcome} (h : Outcome.needed os = some o) :
    o.Tidy := Outcome.tidy_of_violationOf h (Sources.needed_nodup (Sources.nodup_dedup _))

theorem Outcome.mayYet_tidy {os : List Outcome} {o : Outcome} (h : Outcome.mayYet os = some o) :
    o.Tidy := Outcome.tidy_of_violationOf h (Sources.mayYet_nodup (Sources.nodup_dedup _))

/-- A function of values gives outcomes without duplicates. -/
def TidyF (f : List Value → Option Outcome) : Prop := ∀ vs o, f vs = some o → o.Tidy

theorem strict_tidy {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hf : TidyF f) (h : strict os f = some o) : o.Tidy := by
  unfold strict at h
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall, ↓reduceIte] at h
    obtain ⟨vs, _, hvs⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs o hvs
  · simp only [hall] at h
    exact Outcome.needed_tidy h

theorem Ctx.raiseAll_tidy (c : Ctx) (Φ : Frame) (rs : List Requirement) {o : Outcome}
    (h : c.raiseAll Φ rs = some o) : o.Tidy := by
  unfold Ctx.raiseAll at h
  exact Outcome.tidy_of_violationOf h (Sources.nodup_dedup _)

theorem junction_tidy {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    o.Tidy := by
  unfold junction at h
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact Outcome.Tidy.of_val _
  · simp only [h1] at h
    by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact Outcome.Tidy.of_val _
    · simp only [h2] at h
      exact Outcome.mayYet_tidy h

theorem tidyF_val (g : List Value → Value) : TidyF (fun vs => some (.val (g vs))) := by
  intro vs o h
  cases h
  exact Outcome.Tidy.of_val _

theorem tidyF_raise (c : Ctx) (Φ : Frame) (g : List Value → Requirement) :
    TidyF (fun vs => some (c.raise Φ (g vs))) := by
  intro vs o h
  cases h
  exact c.raise_tidy _ _


theorem tidyF_primOut (c : Ctx) (Φ : Frame) (op : Op) : TidyF (primOut c Φ op) := by
  intro vs o h
  unfold primOut at h
  obtain ⟨r, _, hr⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v => subst hr; exact Outcome.Tidy.of_val _
  | error cause => subst hr; exact c.raise_tidy _ _

theorem tidyF_rangeOut : TidyF rangeOut := by
  intro vs o h
  unfold rangeOut at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact Outcome.Tidy.of_val _
  · simp at h

theorem tidyF_endOut (upper : Bool) : TidyF (endOut upper) := by
  intro vs o h
  unfold endOut at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact Outcome.Tidy.of_val _
  · simp at h

theorem tidyF_withinOut : TidyF withinOut := by
  intro vs o h
  unfold withinOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact Outcome.Tidy.of_val _
    · simp at h
  · simp at h

theorem tidyF_appendOut : TidyF appendOut := by
  intro vs o h
  unfold appendOut at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact Outcome.Tidy.of_val _
  · simp at h

theorem foldOut_tidy (c : Ctx) (Φ : Frame) (op : Op) :
    ∀ (vs : List Value) (acc : Value) (o : Outcome), foldOut c Φ op acc vs = some o → o.Tidy
  | [], acc, o, h => by
    simp only [foldOut, Option.some.injEq] at h; subst h; exact Outcome.Tidy.of_val _
  | v :: vs, acc, o, h => by
    unfold foldOut at h
    cases hm : op.apply c.δ [acc, v] with
    | none => simp [hm] at h
    | some r =>
      cases r with
      | ok r' => simp only [hm] at h; exact foldOut_tidy c Φ op vs r' o h
      | error cause =>
        simp only [hm, Option.some.injEq] at h; subst h; exact c.raise_tidy _ _

theorem tidyF_sumOut (c : Ctx) (Φ : Frame) (ty : Elem) : TidyF (sumOut c Φ ty) := by
  intro vs o h
  unfold sumOut at h
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp h
  exact foldOut_tidy c Φ _ vs z o hz

theorem tidyF_productOut (c : Ctx) (Φ : Frame) : TidyF (productOut c Φ) := by
  intro vs o h
  cases vs with
  | nil =>
    simp only [productOut, Option.some.injEq] at h; subst h; exact c.raise_tidy _ _
  | cons v vs => exact foldOut_tidy c Φ _ vs v o h

theorem tidyF_topOut (c : Ctx) (Φ : Frame) : TidyF (topOut c Φ) := by
  intro vs o h
  unfold topOut at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts, -, h⟩ := h
    split at h
    · subst h; exact Outcome.Tidy.of_val _
    · subst h; exact c.raise_tidy _ _
  · simp at h

theorem tidyF_keyedOut (c : Ctx) (Φ : Frame) (index : Bool) : TidyF (keyedOut c Φ index) := by
  intro vs o h
  unfold keyedOut at h
  obtain ⟨rows, _, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ (index = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at hr
    exact c.raiseAll_tidy Φ _ hr
  · simp only [h1, ↓reduceIte] at hr
    split at hr
    · cases index <;> simp only [Option.some.injEq] at hr <;> subst hr <;>
        exact Outcome.Tidy.of_val _
    · simp only [Option.some.injEq] at hr; subst hr; exact Outcome.Tidy.of_val _

theorem tidyF_lookupOut (c : Ctx) (Φ : Frame) : TidyF (lookupOut c Φ) := by
  intro vs o h
  unfold lookupOut at h
  split at h
  · obtain ⟨ks, _, hk⟩ := Option.map_eq_some_iff.mp h
    subst hk
    split
    · exact Outcome.Tidy.of_val _
    · exact c.raise_tidy _ _
  · simp at h

theorem tidyF_unitOut (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (exps : List Int)
    (dim : Dimension) : TidyF (unitOut c Φ names exps dim) := by
  intro vs o h
  unfold unitOut at h
  obtain ⟨qs, _, hq⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
  cases hp : unitProduct 1 (qs.zip exps) with
  | ok p => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact Outcome.Tidy.of_val _
  | error cause => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact c.raise_tidy _ _

theorem tidyF_suppliedOut (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (n : ℚ)
    (exps : List Int) (dim : Dimension) : TidyF (suppliedOut c Φ names n exps dim) := by
  intro vs o h
  unfold suppliedOut at h
  obtain ⟨qs, _, hq⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
  cases hp : suppliedProduct n (qs.zip exps) with
  | ok p => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact Outcome.Tidy.of_val _
  | error cause => rw [hp] at hq; simp only [Option.some.injEq] at hq; subst hq; exact c.raise_tidy _ _


theorem sizeOut_tidy {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome} (hP : oe.Tidy)
    (h : sizeOut c Φ m u oe = some o) : o.Tidy := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; exact hP
  | val v =>
    simp only [sizeOut] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact c.raise_tidy _ _
      · simp only [Option.some.injEq] at h; subst h; exact Outcome.Tidy.of_val _
    · simp at h

/-! ## Every outcome of an answer is tidy -/

theorem Forces.tidy {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome} (hP : M.Tidy)
    (h : Forces M t rs o) : o.Tidy := by
  cases h with
  | ready => exact Outcome.Tidy.of_val _
  | pending hm => exact hP _ _ hm

theorem Chooses.tidy {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (hP : M.Tidy) (h : Chooses M Φ bs d rs o) : o.Tidy := by
  induction h with
  | default hm => exact hP _ _ hm
  | isTrue hc hb => exact hP _ _ hb
  | isFalse hc hr ih => exact ih
  | other hc hn => exact hP _ _ hc

theorem Finds.tidy {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk}
    {rs : List Place} {o : Outcome} (hP : M.Tidy) (h : Finds c M op Φ cond k ts rs o) : o.Tidy := by
  induction h with
  | nil => exact c.raise_tidy _ _
  | isTrue hc hf => exact hf.tidy hP
  | isFalse hc hr ih => exact ih
  | other hc hn => exact hP _ _ hc

mutual

theorem ReadsSup.tidy {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    o.Tidy := by
  cases h with
  | wrong hn => exact c.raise_tidy _ _
  | bool => exact Outcome.Tidy.of_val _
  | num hf => exact Outcome.Tidy.of_val _
  | text hs => exact Outcome.Tidy.of_val _
  | amount hs hj hg ho => exact strict_tidy (fun vs o h => tidyF_suppliedOut _ _ _ _ _ _ _ o h) ho
  | ratio hs ho =>
    obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
    have hp := tidyF_primOut c Φ .mul _ r hr
    cases r with
    | val v => cases v <;> (subst hro; exact Outcome.Tidy.of_val _)
    | violation S hS => subst hro; exact hp
  | range hs ha hb ho => exact strict_tidy tidyF_rangeOut ho
  | list hs hi ho => exact strict_tidy (tidyF_val _) ho
  | rowsInst hS => exact Outcome.Tidy.of_val _
  | rowsRow => exact Outcome.Tidy.of_val _

end

theorem Step.tidy {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hP : M.Tidy) (h : Step c M π rs o) : o.Tidy := by
  cases h with
  | boolean => exact Outcome.Tidy.of_val _
  | number => exact Outcome.Tidy.of_val _
  | text => exact Outcome.Tidy.of_val _
  | self => exact Outcome.Tidy.of_val _
  | apply => exact Outcome.Tidy.of_val _
  | list => exact Outcome.Tidy.of_val _
  | member hD hm hh => exact hP _ _ hh
  | binder ht hf => exact hf.tidy hP
  | project he hD hm hh => exact hP _ _ hh
  | projectNone he hn => exact hP _ _ he
  | givenBound hb hf => exact hf.tidy hP
  | givenSupplied hb hD hm hr hs => exact ReadsSup.tidy hs
  | givenFallback hb hr hh => exact hP _ _ hh
  | givenPresent hb hr => exact c.raise_tidy _ _
  | unit hg hs ho =>
    exact strict_tidy (fun vs o h => tidyF_unitOut _ _ _ _ _ _ o h) ho
  | sizeOf hΦ hD he hh ho => exact sizeOut_tidy (hP _ _ hh) ho
  | prim hg ho => exact strict_tidy (tidyF_primOut _ _ _) ho
  | range hg ho => exact strict_tidy tidyF_rangeOut ho
  | lower hg ho => exact strict_tidy (tidyF_endOut _) ho
  | upper hg ho => exact strict_tidy (tidyF_endOut _) ho
  | within hg ho => exact strict_tidy tidyF_withinOut ho
  | and hg ho => exact junction_tidy ho
  | or hg ho => exact junction_tidy ho
  | choose hc => exact hc.tidy hP
  | violate hg ho => exact strict_tidy (tidyF_raise _ _ _) ho
  | append hg ho => exact strict_tidy tidyF_appendOut ho
  | map hl _ => exact Outcome.Tidy.of_val _
  | mapNone hl hn => exact hP _ _ hl
  | filter hl _ hg ho => exact strict_tidy (tidyF_val _) ho
  | filterNone hl hn => exact hP _ _ hl
  | sort hl _ hg ho => exact strict_tidy (tidyF_val _) ho
  | sortNone hl hn => exact hP _ _ hl
  | find hl _ hf => exact hf.tidy hP
  | findNone hl hn => exact hP _ _ hl
  | any hl _ hg ho => exact junction_tidy ho
  | anyNone hl hn => exact hP _ _ hl
  | all hl _ hg ho => exact junction_tidy ho
  | allNone hl hn => exact hP _ _ hl
  | sum hl _ hg ho => exact strict_tidy (tidyF_sumOut _ _ _) ho
  | sumNone hl hn => exact hP _ _ hl
  | product hl _ hg ho => exact strict_tidy (tidyF_productOut _ _) ho
  | productNone hl hn => exact hP _ _ hl
  | top hg ho => exact strict_tidy (tidyF_topOut _ _) ho
  | first hl _ hf => exact hf.tidy hP
  | firstEmpty hl _ => exact c.raise_tidy _ _
  | firstNone hl hn => exact hP _ _ hl
  | last hl _ ht hf => exact hf.tidy hP
  | lastEmpty hl _ => exact c.raise_tidy _ _
  | lastNone hl hn => exact hP _ _ hl
  | unique hl _ hk ho => exact strict_tidy (tidyF_keyedOut _ _ _) ho
  | uniqueNone hl hn => exact hP _ _ hl
  | index hl _ hk ho => exact strict_tidy (tidyF_keyedOut _ _ _) ho
  | indexNone hl hn => exact hP _ _ hl
  | lookup hg ho => exact strict_tidy (tidyF_lookupOut _ _) ho

/-- The outcome of every entry of an answer is tidy. -/
theorem IsAnswer.tidy {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → e.outcome.Tidy := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hM : (Memo.ofEntries (es.take i)).Tidy := by
      intro π o h
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take h
      rw [← hao]
      exact ih k hk a hka
    exact (hA.2 i e he).tidy hM

end Lemma.Ir
