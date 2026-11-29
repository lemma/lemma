module
public import Proofs.PassedTidy
public import Proofs.Defined

/-! Theorem 4, provenance (`CORE.md` 12), the sources that the places of a rule hold: what the
sources of the places read are, in order, for every way a rule reads places. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## The sources held by places -/

theorem Memo.sourcesOf_nil {M : Memo} : M.sourcesOf [] = [] := rfl

theorem Memo.sourcesOf_cons {M : Memo} {π : Place} {rs : List Place} :
    M.sourcesOf (π :: rs) = (M π).toList.flatMap Outcome.sources ++ M.sourcesOf rs := by
  simp [Memo.sourcesOf]

theorem Memo.sourcesOf_append {M : Memo} {a b : List Place} :
    M.sourcesOf (a ++ b) = M.sourcesOf a ++ M.sourcesOf b := by
  simp [Memo.sourcesOf]

theorem Memo.sourcesOf_single {M : Memo} {π : Place} {o : Outcome} (h : M π = some o) :
    M.sourcesOf [π] = o.sources := by
  simp [Memo.sourcesOf, h]

theorem Memo.sourcesOf_val {M : Memo} {π : Place} {v : Value} (h : M π = some (.val v)) :
    M.sourcesOf [π] = [] := by
  rw [Memo.sourcesOf_single h]
  rfl

theorem Memo.mem_sourcesOf {M : Memo} {rs : List Place} {s : Source} :
    s ∈ M.sourcesOf rs ↔ M.Reads rs s := by
  simp only [Memo.sourcesOf, List.mem_flatMap, Memo.Reads, Option.mem_toList]

theorem Memo.sourcesOf_eq_nil {M : Memo} {rs : List Place} (h : M.sourcesOf rs = [])
    {r : Place} (hr : r ∈ rs) {o : Outcome} (ho : M r = some o) : o.sources = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  have : s ∈ M.sourcesOf rs := Memo.mem_sourcesOf.mpr ⟨r, hr, o, ho, hs⟩
  rw [h] at this
  simp at this

theorem Gets.sourcesOf {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    M.sourcesOf ps = os.flatMap Outcome.sources := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    rw [Memo.sourcesOf_cons, ih]
    simp [hm]

theorem Forces.sourcesOf {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) : M.sourcesOf rs = o.sources := by
  cases h with
  | ready => rfl
  | pending hm => exact Memo.sourcesOf_single hm

theorem GetJunction.sourcesOf {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : M.sourcesOf rs = os.flatMap Outcome.sources := by
  induction h with
  | nil => rfl
  | hit hm hd =>
    rw [Memo.sourcesOf_single hm]
    simp
  | next hm hd _ ih =>
    rw [Memo.sourcesOf_cons, ih]
    simp [hm]

theorem Chooses.sourcesOf {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) :
    M.sourcesOf rs = o.sources := by
  induction h with
  | default hm => exact Memo.sourcesOf_single hm
  | isTrue hc hb =>
    rw [← List.singleton_append, Memo.sourcesOf_append, Memo.sourcesOf_val hc,
      Memo.sourcesOf_single hb]
    rfl
  | isFalse hc _ ih =>
    rw [Memo.sourcesOf_cons, ih]
    simp [hc, Outcome.sources]
  | other hc hn => exact Memo.sourcesOf_single hc

theorem Finds.sourcesOf {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) :
    M.sourcesOf rs = o.sources ∨ M.sourcesOf rs = [] := by
  induction h with
  | nil => exact Or.inr rfl
  | isTrue hc hf =>
    left
    rw [Memo.sourcesOf_cons, hf.sourcesOf]
    simp [hc, Outcome.sources]
  | isFalse hc _ ih =>
    rw [Memo.sourcesOf_cons]
    simp only [hc, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Outcome.sources, List.nil_append]
    exact ih
  | other hc hn =>
    left
    exact Memo.sourcesOf_single hc

theorem Keys.sourcesOf {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    M.sourcesOf rs = os.flatMap Outcome.sources := by
  induction h with
  | nil => rfl
  | cons hf hp hk _ ih =>
    rw [Memo.sourcesOf_append, Memo.sourcesOf_append, hf.sourcesOf, hk.sourcesOf, ih]
    simp [Outcome.sources]
  | none hf hn _ ih =>
    rw [Memo.sourcesOf_append, hf.sourcesOf, ih]
    simp

theorem InstanceAt.sourcesOf {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : M.sourcesOf rs = [] := by
  induction h with
  | root => rfl
  | app hi he hm hp hq ih =>
    rw [Memo.sourcesOf_append, ih, Memo.sourcesOf_val hm]
    rfl
  | row hi hD hmm hm ht hf hp hq ih =>
    rw [Memo.sourcesOf_append, Memo.sourcesOf_append, ih, Memo.sourcesOf_val hm, hf.sourcesOf]
    rfl

theorem PathRead.sourcesOf {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : M.sourcesOf rs = o.sources := by
  cases h with
  | inst hi hm => rw [hi.sourcesOf]; rfl
  | missing hi hm hD hmm hg hb hr hq hM =>
    rw [Memo.sourcesOf_append, hi.sourcesOf, Memo.sourcesOf_single hM]
    rfl

/-- The sources of the outcomes of the paths that an amount names, but for the violation `w` that it
raises for a path that no request can make, are those of the places read (7.2). -/
theorem PathsReadW.filter {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w ks os rs) (p : Source → Bool)
    (hw : (∃ q ∈ ks, ¬ (c.PathMade q ∨ c.PathPending q)) → ∀ x ∈ w.sources, p x = false) :
    (os.flatMap Outcome.sources).filter p = (M.sourcesOf rs).filter p ∧
      ∀ x ∈ M.sourcesOf rs, x ∈ os.flatMap Outcome.sources := by
  induction h with
  | nil => simp [Memo.sourcesOf_nil]
  | read hok hp _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ⟨q', hq', hn⟩ => hw ⟨q', List.mem_cons_of_mem _ hq', hn⟩)
    rw [Memo.sourcesOf_append, hp.sourcesOf]
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_cons, List.filter_append, ih1]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [List.flatMap_cons, List.mem_append]
        exact Or.inl hx
      · simp only [List.flatMap_cons, List.mem_append]
        exact Or.inr (ih2 x hx)
  | @wrong q rest os' rr hn _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ⟨q', hq', hn'⟩ => hw ⟨q', List.mem_cons_of_mem _ hq', hn'⟩)
    have hfw := hw ⟨q, List.mem_cons_self .., hn⟩
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_cons, List.filter_append, ih1]
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [hfw x hx])]
      rfl
    · intro x hx
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inr (ih2 x hx)

/-! ## The sources of a strict operator -/

theorem Outcome.all_val_sources {os : List Outcome} (h : os.all Outcome.IsVal = true) :
    os.flatMap Outcome.sources = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  have := List.all_eq_true.mp h x hx
  cases x with
  | val v => rfl
  | violation S hS => simp [Outcome.IsVal] at this

/-- A strict operator gives the sources that all needed select of those of its operands, or all of
its operands are values. -/
theorem strict_split {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (ho : strict os f = some o) :
    (os.all Outcome.IsVal = false ∧ o.sources = Sources.nd (os.flatMap Outcome.sources)) ∨
      (os.all Outcome.IsVal = true ∧ ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o) := by
  unfold strict at ho
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall, ↓reduceIte] at ho
    obtain ⟨vs, hvs, hf⟩ := Option.bind_eq_some_iff.mp ho
    exact Or.inr ⟨hall, vs, hvs, hf⟩
  · simp only [hall] at ho
    unfold Outcome.needed at ho
    obtain ⟨hs, _⟩ := violationOf_sources ho
    refine Or.inl ⟨by simpa using hall, ?_⟩
    rw [hs]
    rfl

theorem strict_sources {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    {ss : List Source} (hss : ss = os.flatMap Outcome.sources) (ho : strict os f = some o) :
    o.sources = Sources.nd ss ∨ ss = [] := by
  rcases strict_split ho with ⟨_, h⟩ | ⟨hall, _⟩
  · exact Or.inl (hss ▸ h)
  · exact Or.inr (hss ▸ Outcome.all_val_sources hall)

/-! ## What an expression selects of the sources it reads -/

theorem Expr.selects_nil (e : Expr) : e.Selects (Sources.dedup []) = [] := by
  have : Sources.dedup [] = [] := rfl
  rw [this]
  cases e <;> simp [Expr.Selects, Sources.needed_nil, Sources.mayYet_nil]

theorem Outcome.pure_tidy_sources {o : Outcome} (hP : o.Pure) :
    (∀ s ∈ o.sources, s.IsFinal = true) ∨ ∀ s ∈ o.sources, s.IsFinal = false := hP

/-- What any expression selects of the sources of one outcome that it passes on, is its sources. -/
theorem Expr.selects_pass (e : Expr) {o : Outcome} (hP : o.Pure) (hT : o.Tidy) :
    e.Selects (Sources.dedup o.sources) = o.sources := by
  rw [Sources.dedup_of_nodup hT]
  cases e <;> simp [Expr.Selects, Sources.needed_of_pure hP, Sources.mayYet_of_pure hP]

theorem Sources.nd_self {o : Outcome} (hP : o.Pure) (hT : o.Tidy) :
    Sources.nd o.sources = o.sources := by
  unfold Sources.nd
  rw [Sources.dedup_of_nodup hT]
  exact Sources.needed_of_pure hP

end Lemma.Ir
