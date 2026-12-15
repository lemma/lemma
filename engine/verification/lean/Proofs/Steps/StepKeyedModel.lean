module
public import Proofs.Steps.StepKeyedKeys
public import Proofs.Steps.StepKeyedPlace

/-! Package K2: the reading of `unique` and `index` as a function of the memo (`listScan`): for every
element in order the thunk, then the members of the key of its instance, each place read as far as
the memo has an outcome of it. The reads and outcomes of `Keys` (`Specification/Ir/Steps.lean`) are
what it gives when it ends (`listScan_done_iff`), the first place the memo has no outcome of is what
every extension of the memo reads at that place (`listScan_need`), and what it does not read at all
has no `Keys` in any extension (`listScan_stuck`). -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Ir.ListKeysProof Classical

/-- What reading some places gives: the place the memo has no outcome of, or a place that cannot be
made, or the places and outcomes. -/
inductive KScan where
  | need (q : Place)
  | stuck
  | done (rs : List Place) (os : List Outcome)

def KScan.prepend (rs : List Place) (os : List Outcome) : KScan → KScan
  | .need q => .need q
  | .stuck => .stuck
  | .done rs' os' => .done (rs ++ rs') (os ++ os')

/-- The reads of one part, then of the next. -/
def KScan.seq : KScan → KScan → KScan
  | .need q, _ => .need q
  | .stuck, _ => .stuck
  | .done rs os, b => b.prepend rs os

/-- The members of a key, in order, each read in the memo. -/
def keyScan (M : Memo) (kp : Nat → Option Place) : List Nat → KScan
  | [] => .done [] []
  | l :: ls =>
    match kp l with
    | none => .stuck
    | some q =>
      match M q with
      | none => .need q
      | some o => (keyScan M kp ls).prepend [q] [o]

/-- What an element gives after its thunk is forced to `o`, having read the places `rt`. -/
def afterForce (c : Ctx) (M : Memo) (rt : List Place) : Outcome → KScan
  | .val (.inst j) =>
    match c.prog.definitions[j.definition]? with
    | none => .stuck
    | some D =>
      match keyScan M (Lemma.Proofs.KdKeyPlace D j) D.key with
      | .need q => .need q
      | .stuck => .stuck
      | .done ps oks => .done (rt ++ ps) (.val (.inst j) :: oks)
  | .val _ => .stuck
  | .violation S h => .done rt [.violation S h]

/-- An element: the thunk, then the members of the key of its instance. -/
def elemScan (c : Ctx) (M : Memo) : Thunk → KScan
  | .ready v => afterForce c M [] (.val v)
  | .pending e Φ =>
    match M ⟨Φ, e⟩ with
    | none => .need ⟨Φ, e⟩
    | some o => afterForce c M [⟨Φ, e⟩] o

/-- The elements of a list, in order. -/
def listScan (c : Ctx) (M : Memo) : List Thunk → KScan
  | [] => .done [] []
  | t :: ts => (elemScan c M t).seq (listScan c M ts)

theorem gets_cons_iff {M : Memo} {q : Place} {ps : List Place} {oks : List Outcome} :
    Gets M (q :: ps) oks ↔ ∃ o oks', M q = some o ∧ Gets M ps oks' ∧ oks = o :: oks' := by
  constructor
  · intro h
    cases h with
    | cons hm hr => exact ⟨_, _, hm, hr, rfl⟩
  · rintro ⟨o, oks', hm, hr, rfl⟩
    exact Gets.cons hm hr

theorem gets_nil_iff {M : Memo} {oks : List Outcome} : Gets M [] oks ↔ oks = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Gets.nil

theorem keyScan_done_iff (M : Memo) (kp : Nat → Option Place) (ls : List Nat) (ps : List Place)
    (oks : List Outcome) :
    keyScan M kp ls = .done ps oks ↔ ls.mapM kp = some ps ∧ Gets M ps oks := by
  induction ls generalizing ps oks with
  | nil =>
    simp only [keyScan, KScan.done.injEq, List.mapM_nil]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, Gets.nil⟩
    · rintro ⟨h, hg⟩
      have h' : ps = [] := (Option.some.inj h).symm
      subst h'
      exact ⟨rfl, (gets_nil_iff.mp hg).symm⟩
  | cons l ls ih =>
    cases hk : kp l with
    | none => simp [keyScan, hk, List.mapM_cons]
    | some q =>
      cases hm : M q with
      | none =>
        simp only [keyScan, hk, hm]
        constructor
        · intro h; cases h
        · rintro ⟨h1, h2⟩
          obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some h1
          obtain ⟨o, oks', hmo, -, -⟩ := gets_cons_iff.mp h2
          have : y = q := by rw [hk] at hy; exact (Option.some.inj hy).symm
          subst this
          rw [hm] at hmo; cases hmo
      | some o =>
        simp only [keyScan, hk, hm]
        cases hs : keyScan M kp ls with
        | need q' =>
          simp only [KScan.prepend]
          constructor
          · intro h; cases h
          · rintro ⟨h1, h2⟩
            obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some h1
            obtain ⟨o', oks', hmo, hg, rfl⟩ := gets_cons_iff.mp h2
            have := (ih r' oks').mpr ⟨hr', hg⟩
            rw [hs] at this; cases this
        | stuck =>
          simp only [KScan.prepend]
          constructor
          · intro h; cases h
          · rintro ⟨h1, h2⟩
            obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some h1
            obtain ⟨o', oks', hmo, hg, rfl⟩ := gets_cons_iff.mp h2
            have := (ih r' oks').mpr ⟨hr', hg⟩
            rw [hs] at this; cases this
        | done rs os =>
          simp only [KScan.prepend, List.singleton_append, KScan.done.injEq]
          have hih := ih rs os
          rw [hs] at hih
          have hih' := hih.mp rfl
          constructor
          · rintro ⟨rfl, rfl⟩
            refine ⟨?_, gets_cons_iff.mpr ⟨o, os, hm, hih'.2, rfl⟩⟩
            simp [List.mapM_cons, hk, hih'.1]
          · rintro ⟨h1, h2⟩
            obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some h1
            obtain ⟨o', oks', hmo, hg, rfl⟩ := gets_cons_iff.mp h2
            have h3 := (ih r' oks').mpr ⟨hr', hg⟩
            rw [hs] at h3
            cases h3
            have : y = q := by rw [hk] at hy; exact (Option.some.inj hy).symm
            subst this
            rw [hm] at hmo
            cases hmo
            exact ⟨rfl, rfl⟩

theorem keyScan_need (M : Memo) (kp : Nat → Option Place) (ls : List Nat) (q : Place)
    (h : keyScan M kp ls = .need q) :
    ∀ ps, ls.mapM kp = some ps → ∃ pre post, ps = pre ++ q :: post ∧ M q = none ∧
      ∀ r ∈ pre, M r ≠ none := by
  induction ls with
  | nil => simp [keyScan] at h
  | cons l ls ih =>
    intro ps hps
    obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some hps
    cases hk : kp l with
    | none => rw [hk] at hy; cases hy
    | some q0 =>
      rw [hk] at hy
      have hy' : q0 = y := Option.some.inj hy
      subst hy'
      cases hm : M q0 with
      | none =>
        simp only [keyScan, hk, hm, KScan.need.injEq] at h
        subst h
        exact ⟨[], r', rfl, hm, by simp⟩
      | some o =>
        simp only [keyScan, hk, hm] at h
        cases hs : keyScan M kp ls with
        | need q' =>
          rw [hs] at h
          simp only [KScan.prepend, KScan.need.injEq] at h
          subst h
          obtain ⟨pre, post, h1, h2, h3⟩ := ih hs r' hr'
          refine ⟨q0 :: pre, post, by simp [h1], h2, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · rw [hm]; simp
          · exact h3 r hr
        | stuck => rw [hs] at h; simp [KScan.prepend] at h
        | done rs os => rw [hs] at h; simp [KScan.prepend] at h

theorem keyScan_stuck (M : Memo) (kp : Nat → Option Place) (ls : List Nat)
    (h : keyScan M kp ls = .stuck) : ls.mapM kp = none := by
  induction ls with
  | nil => simp [keyScan] at h
  | cons l ls ih =>
    cases hk : kp l with
    | none => simp [List.mapM_cons, hk]
    | some q =>
      cases hm : M q with
      | none => simp [keyScan, hk, hm] at h
      | some o =>
        simp only [keyScan, hk, hm] at h
        cases hs : keyScan M kp ls with
        | need q' => rw [hs] at h; simp [KScan.prepend] at h
        | stuck => simp [List.mapM_cons, hk, ih hs]
        | done rs os => rw [hs] at h; simp [KScan.prepend] at h

/-- The places of the key of an instance, from its definition. -/
theorem keyPlaces_eq (P : Program) (j : Instance) :
    keyPlaces P j = (P.definitions[j.definition]?).bind fun D =>
      D.key.mapM (Lemma.Proofs.KdKeyPlace D j) := rfl

theorem keyPlaces_iff (P : Program) (j : Instance) (ps : List Place) :
    keyPlaces P j = some ps ↔ ∃ D, P.definitions[j.definition]? = some D ∧
      D.key.mapM (Lemma.Proofs.KdKeyPlace D j) = some ps := by
  rw [keyPlaces_eq]
  simp [Option.bind_eq_some_iff]

theorem keyPlaces_none (P : Program) (j : Instance) :
    keyPlaces P j = none ↔ ∀ D, P.definitions[j.definition]? = some D →
      D.key.mapM (Lemma.Proofs.KdKeyPlace D j) = none := by
  rw [keyPlaces_eq]
  cases hD : P.definitions[j.definition]? with
  | none => simp
  | some D => simp

theorem afterForce_nonInst (c : Ctx) (M : Memo) (rt : List Place) (v : Value)
    (hv : ∀ j, v ≠ .inst j) : afterForce c M rt (.val v) = .stuck := by
  cases v <;> first | rfl | exact absurd rfl (hv _)

theorem afterForce_done_iff (c : Ctx) (M : Memo) (rt : List Place) (o : Outcome) (rs : List Place)
    (os : List Outcome) :
    afterForce c M rt o = .done rs os ↔
      (∃ j ps oks, o = .val (.inst j) ∧ keyPlaces c.prog j = some ps ∧ Gets M ps oks ∧
        rs = rt ++ ps ∧ os = .val (.inst j) :: oks) ∨ (o.NoValue ∧ rs = rt ∧ os = [o]) := by
  cases o with
  | violation S h =>
    simp only [afterForce, KScan.done.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨fun v => by simp, rfl, rfl⟩
    · rintro (⟨j, ps, oks, h1, -⟩ | ⟨-, rfl, rfl⟩)
      · cases h1
      · exact ⟨rfl, rfl⟩
  | val v =>
    by_cases hv : ∃ j, v = .inst j
    · obtain ⟨j, rfl⟩ := hv
      simp only [afterForce]
      cases hD : c.prog.definitions[j.definition]? with
      | none =>
        simp only
        constructor
        · intro h; cases h
        · rintro (⟨j', ps, oks, h1, h2, -⟩ | ⟨h, -, -⟩)
          · cases h1
            rw [keyPlaces_iff] at h2
            obtain ⟨D, hD', -⟩ := h2
            rw [hD] at hD'; cases hD'
          · exact absurd rfl (h _)
      | some D =>
        simp only
        cases hs : keyScan M (Lemma.Proofs.KdKeyPlace D j) D.key with
        | need q =>
          simp only
          constructor
          · intro h; cases h
          · rintro (⟨j', ps, oks, h1, h2, h3, -⟩ | ⟨h, -, -⟩)
            · cases h1
              rw [keyPlaces_iff] at h2
              obtain ⟨D', hD', hm⟩ := h2
              rw [hD] at hD'; cases hD'
              have := (keyScan_done_iff M _ _ ps oks).mpr ⟨hm, h3⟩
              rw [hs] at this; cases this
            · exact absurd rfl (h _)
        | stuck =>
          simp only
          constructor
          · intro h; cases h
          · rintro (⟨j', ps, oks, h1, h2, h3, -⟩ | ⟨h, -, -⟩)
            · cases h1
              rw [keyPlaces_iff] at h2
              obtain ⟨D', hD', hm⟩ := h2
              rw [hD] at hD'; cases hD'
              have := (keyScan_done_iff M _ _ ps oks).mpr ⟨hm, h3⟩
              rw [hs] at this; cases this
            · exact absurd rfl (h _)
        | done ps oks =>
          simp only [KScan.done.injEq]
          have hih := (keyScan_done_iff M _ _ ps oks).mp hs
          constructor
          · rintro ⟨rfl, rfl⟩
            exact Or.inl ⟨j, ps, oks, rfl, (keyPlaces_iff _ _ _).mpr ⟨D, hD, hih.1⟩, hih.2, rfl, rfl⟩
          · rintro (⟨j', ps', oks', h1, h2, h3, rfl, rfl⟩ | ⟨h, -, -⟩)
            · cases h1
              rw [keyPlaces_iff] at h2
              obtain ⟨D', hD', hm⟩ := h2
              rw [hD] at hD'; cases hD'
              have := (keyScan_done_iff M _ _ ps' oks').mpr ⟨hm, h3⟩
              rw [hs] at this
              cases this
              exact ⟨rfl, rfl⟩
            · exact absurd rfl (h _)
    · rw [afterForce_nonInst c M rt v (fun j h => hv ⟨j, h⟩)]
      constructor
      · intro h; cases h
      · rintro (⟨j, ps, oks, h1, -⟩ | ⟨h, -, -⟩)
        · cases h1; exact absurd ⟨j, rfl⟩ hv
        · exact absurd rfl (h _)

theorem afterForce_need (c : Ctx) (M : Memo) (rt : List Place) (o : Outcome) (q : Place)
    (h : afterForce c M rt o = .need q) :
    ∃ j, o = .val (.inst j) ∧ ∀ ps, keyPlaces c.prog j = some ps →
      ∃ pre post, ps = pre ++ q :: post ∧ M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  cases o with
  | violation S hS => simp [afterForce] at h
  | val v =>
    by_cases hv : ∃ j, v = .inst j
    · obtain ⟨j, rfl⟩ := hv
      refine ⟨j, rfl, ?_⟩
      intro ps hps
      obtain ⟨D, hD, hm⟩ := (keyPlaces_iff _ _ _).mp hps
      simp only [afterForce, hD] at h
      cases hs : keyScan M (Lemma.Proofs.KdKeyPlace D j) D.key with
      | need q' =>
        rw [hs] at h
        simp only [KScan.need.injEq] at h
        subst h
        exact keyScan_need M _ _ _ hs ps hm
      | stuck => rw [hs] at h; simp at h
      | done ps' oks => rw [hs] at h; simp at h
    · rw [afterForce_nonInst c M rt v (fun j h => hv ⟨j, h⟩)] at h
      cases h

theorem afterForce_stuck (c : Ctx) (M : Memo) (rt : List Place) (o : Outcome)
    (h : afterForce c M rt o = .stuck) :
    (∀ j, o = .val (.inst j) → keyPlaces c.prog j = none) ∧ ¬ o.NoValue := by
  cases o with
  | violation S hS => simp [afterForce] at h
  | val v =>
    refine ⟨?_, fun hn => hn v rfl⟩
    intro j hj
    cases hj
    cases hD : c.prog.definitions[j.definition]? with
    | none =>
      rw [keyPlaces_eq, hD]; rfl
    | some D =>
      simp only [afterForce, hD] at h
      cases hs : keyScan M (Lemma.Proofs.KdKeyPlace D j) D.key with
      | need q => rw [hs] at h; simp at h
      | stuck =>
        rw [keyPlaces_eq, hD]
        simpa using keyScan_stuck M _ _ hs
      | done ps oks => rw [hs] at h; simp at h

theorem forces_ready_inv {M : Memo} {v : Value} {rt : List Place} {o : Outcome}
    (h : Forces M (.ready v) rt o) : rt = [] ∧ o = .val v := by
  cases h; exact ⟨rfl, rfl⟩

theorem forces_pending_inv {M : Memo} {e : Expr} {Φ : Frame} {rt : List Place} {o : Outcome}
    (h : Forces M (.pending e Φ) rt o) : rt = [⟨Φ, e⟩] ∧ M ⟨Φ, e⟩ = some o := by
  cases h with
  | pending hh => exact ⟨rfl, hh⟩

theorem keys_single_iff {c : Ctx} {M : Memo} {t : Thunk} {rs : List Place} {os : List Outcome} :
    Keys c M [t] rs os ↔
      (∃ rt j ps oks, Forces M t rt (.val (.inst j)) ∧ keyPlaces c.prog j = some ps ∧
        Gets M ps oks ∧ rs = rt ++ ps ∧ os = .val (.inst j) :: oks) ∨
      (∃ rt o, Forces M t rt o ∧ o.NoValue ∧ rs = rt ∧ os = [o]) := by
  constructor
  · intro h
    cases h with
    | cons hf hp hk hr =>
      obtain ⟨rfl, rfl⟩ := keys_nil_iff.mp hr
      exact Or.inl ⟨_, _, _, _, hf, hp, hk, by simp, by simp⟩
    | none hf hn hr =>
      obtain ⟨rfl, rfl⟩ := keys_nil_iff.mp hr
      exact Or.inr ⟨_, _, hf, hn, by simp, by simp⟩
  · rintro (⟨rt, j, ps, oks, hf, hp, hk, rfl, rfl⟩ | ⟨rt, o, hf, hn, rfl, rfl⟩)
    · have := Keys.cons hf hp hk (Keys.nil (c := c) (M := M))
      simpa using this
    · have := Keys.none hf hn (Keys.nil (c := c) (M := M))
      simpa using this

theorem elemScan_done_iff (c : Ctx) (M : Memo) (t : Thunk) (rs : List Place) (os : List Outcome) :
    elemScan c M t = .done rs os ↔ Keys c M [t] rs os := by
  rw [keys_single_iff]
  cases t with
  | ready v =>
    simp only [elemScan, afterForce_done_iff]
    constructor
    · rintro (⟨j, ps, oks, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩)
      · have h1' : v = Value.inst j := Outcome.val.inj h1
        subst h1'
        exact Or.inl ⟨[], j, ps, oks, Forces.ready, h2, h3, h4, h5⟩
      · exact Or.inr ⟨[], _, Forces.ready, h1, h2, h3⟩
    · rintro (⟨rt, j, ps, oks, hf, h2, h3, h4, h5⟩ | ⟨rt, o, hf, h2, h3, h4⟩)
      · obtain ⟨rfl, h6⟩ := forces_ready_inv hf
        exact Or.inl ⟨j, ps, oks, h6.symm, h2, h3, h4, h5⟩
      · obtain ⟨rfl, rfl⟩ := forces_ready_inv hf
        exact Or.inr ⟨h2, h3, h4⟩
  | pending e Φ =>
    simp only [elemScan]
    cases hm : M ⟨Φ, e⟩ with
    | none =>
      simp only
      constructor
      · intro h; cases h
      · rintro (⟨rt, j, ps, oks, hf, -⟩ | ⟨rt, o, hf, -⟩)
        · have := (forces_pending_inv hf).2; rw [hm] at this; cases this
        · have := (forces_pending_inv hf).2; rw [hm] at this; cases this
    | some o =>
      simp only [afterForce_done_iff]
      constructor
      · rintro (⟨j, ps, oks, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩)
        · subst h1
          exact Or.inl ⟨_, j, ps, oks, Forces.pending hm, h2, h3, h4, h5⟩
        · exact Or.inr ⟨_, o, Forces.pending hm, h1, h2, h3⟩
      · rintro (⟨rt, j, ps, oks, hf, h2, h3, h4, h5⟩ | ⟨rt, o', hf, h2, h3, h4⟩)
        · obtain ⟨rfl, h6⟩ := forces_pending_inv hf
          rw [hm] at h6
          exact Or.inl ⟨j, ps, oks, Option.some.inj h6, h2, h3, h4, h5⟩
        · obtain ⟨rfl, h6⟩ := forces_pending_inv hf
          rw [hm] at h6
          have := Option.some.inj h6
          subst this
          exact Or.inr ⟨h2, h3, h4⟩

theorem elemScan_need {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    {t : Thunk} {q : Place} (h : elemScan c M t = .need q) {rs : List Place} {os : List Outcome}
    (hk : Keys c M' [t] rs os) :
    ∃ pre post, rs = pre ++ q :: post ∧ M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  rcases keys_single_iff.mp hk with ⟨rt, j, ps, oks, hf, hp, hg, rfl, rfl⟩ | ⟨rt, o, hf, hn, rfl, rfl⟩
  · cases t with
    | ready v =>
      obtain ⟨rfl, h6⟩ := forces_ready_inv hf
      cases h6
      simp only [elemScan] at h
      obtain ⟨j', hj', hneed⟩ := afterForce_need c M [] _ q h
      have hjj : j' = j := by cases hj'; rfl
      subst hjj
      obtain ⟨pre, post, h1, h2, h3⟩ := hneed ps hp
      exact ⟨pre, post, by simpa using h1, h2, h3⟩
    | pending e Φ =>
      obtain ⟨rfl, h6⟩ := forces_pending_inv hf
      simp only [elemScan] at h
      cases hm : M ⟨Φ, e⟩ with
      | none =>
        rw [hm] at h
        simp only [KScan.need.injEq] at h
        subst h
        exact ⟨[], ps, by simp, hm, by simp⟩
      | some o0 =>
        rw [hm] at h
        simp only at h
        obtain ⟨j', hj', hneed⟩ := afterForce_need c M _ _ q h
        have h7 := hext _ _ hm
        rw [h6] at h7
        have h8 := Option.some.inj h7
        have hjj : j' = j := by
          have h9 : Outcome.val (Value.inst j) = Outcome.val (Value.inst j') := h8.trans hj'
          exact (Value.inst.inj (Outcome.val.inj h9)).symm
        subst hjj
        obtain ⟨pre, post, h1, h2, h3⟩ := hneed ps hp
        refine ⟨⟨Φ, e⟩ :: pre, post, by simp [h1], h2, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [hm]; simp
        · exact h3 r hr
  · cases t with
    | ready v =>
      obtain ⟨rfl, rfl⟩ := forces_ready_inv hf
      exact absurd rfl (hn _)
    | pending e Φ =>
      obtain ⟨rfl, h6⟩ := forces_pending_inv hf
      simp only [elemScan] at h
      cases hm : M ⟨Φ, e⟩ with
      | none =>
        rw [hm] at h
        simp only [KScan.need.injEq] at h
        subst h
        exact ⟨[], [], by simp, hm, by simp⟩
      | some o0 =>
        rw [hm] at h
        simp only at h
        have h7 := hext _ _ hm
        rw [h6] at h7
        have h8 := Option.some.inj h7
        subst h8
        obtain ⟨j', hj', -⟩ := afterForce_need c M _ _ q h
        exact absurd hj' (hn _)

theorem elemScan_stuck {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    {t : Thunk} (h : elemScan c M t = .stuck) {rs : List Place} {os : List Outcome}
    (hk : Keys c M' [t] rs os) : False := by
  rcases keys_single_iff.mp hk with ⟨rt, j, ps, oks, hf, hp, hg, rfl, rfl⟩ | ⟨rt, o, hf, hn, rfl, rfl⟩
  · cases t with
    | ready v =>
      obtain ⟨rfl, h6⟩ := forces_ready_inv hf
      cases h6
      simp only [elemScan] at h
      have := (afterForce_stuck c M [] _ h).1 j rfl
      rw [hp] at this; cases this
    | pending e Φ =>
      obtain ⟨rfl, h6⟩ := forces_pending_inv hf
      simp only [elemScan] at h
      cases hm : M ⟨Φ, e⟩ with
      | none => rw [hm] at h; cases h
      | some o0 =>
        rw [hm] at h
        simp only at h
        have h7 := hext _ _ hm
        rw [h6] at h7
        have h8 := Option.some.inj h7
        subst h8
        have := (afterForce_stuck c M _ _ h).1 j rfl
        rw [hp] at this; cases this
  · cases t with
    | ready v =>
      obtain ⟨rfl, rfl⟩ := forces_ready_inv hf
      exact absurd rfl (hn _)
    | pending e Φ =>
      obtain ⟨rfl, h6⟩ := forces_pending_inv hf
      simp only [elemScan] at h
      cases hm : M ⟨Φ, e⟩ with
      | none => rw [hm] at h; cases h
      | some o0 =>
        rw [hm] at h
        simp only at h
        have h7 := hext _ _ hm
        rw [h6] at h7
        have h8 := Option.some.inj h7
        subst h8
        exact (afterForce_stuck c M _ _ h).2 hn

theorem listScan_done_iff (c : Ctx) (M : Memo) (ts : List Thunk) (rs : List Place)
    (os : List Outcome) : listScan c M ts = .done rs os ↔ Keys c M ts rs os := by
  induction ts generalizing rs os with
  | nil =>
    simp only [listScan, KScan.done.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Keys.nil
    · intro h; obtain ⟨rfl, rfl⟩ := keys_nil_iff.mp h; exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    simp only [listScan]
    cases he : elemScan c M t with
    | need q =>
      simp only [KScan.seq]
      constructor
      · intro h; cases h
      · intro h
        have h' : Keys c M ([t] ++ ts) rs os := by simpa using h
        obtain ⟨r1, r2, o1, o2, k1, -, -, -⟩ := keys_append_elim h'
        have := (elemScan_done_iff c M t r1 o1).mpr k1
        rw [he] at this; cases this
    | stuck =>
      simp only [KScan.seq]
      constructor
      · intro h; cases h
      · intro h
        have h' : Keys c M ([t] ++ ts) rs os := by simpa using h
        obtain ⟨r1, r2, o1, o2, k1, -, -, -⟩ := keys_append_elim h'
        have := (elemScan_done_iff c M t r1 o1).mpr k1
        rw [he] at this; cases this
    | done r1 o1 =>
      simp only [KScan.seq]
      have k1 := (elemScan_done_iff c M t r1 o1).mp he
      cases hl : listScan c M ts with
      | need q =>
        simp only [KScan.prepend]
        constructor
        · intro h; cases h
        · intro h
          have h' : Keys c M ([t] ++ ts) rs os := by simpa using h
          obtain ⟨r1', r2, o1', o2, k1', k2, rfl, rfl⟩ := keys_append_elim h'
          have := (ih r2 o2).mpr k2
          rw [hl] at this; cases this
      | stuck =>
        simp only [KScan.prepend]
        constructor
        · intro h; cases h
        · intro h
          have h' : Keys c M ([t] ++ ts) rs os := by simpa using h
          obtain ⟨r1', r2, o1', o2, k1', k2, rfl, rfl⟩ := keys_append_elim h'
          have := (ih r2 o2).mpr k2
          rw [hl] at this; cases this
      | done r2 o2 =>
        simp only [KScan.prepend, KScan.done.injEq]
        have k2 := (ih r2 o2).mp hl
        constructor
        · rintro ⟨rfl, rfl⟩
          have := keys_append_intro k1 k2
          simpa using this
        · intro h
          have h' : Keys c M ([t] ++ ts) rs os := by simpa using h
          obtain ⟨r1', r2', o1', o2', k1', k2', rfl, rfl⟩ := keys_append_elim h'
          have e1 := (elemScan_done_iff c M t r1' o1').mpr k1'
          rw [he] at e1
          cases e1
          have e2 := (ih r2' o2').mpr k2'
          rw [hl] at e2
          cases e2
          exact ⟨rfl, rfl⟩

theorem listScan_need {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    {q : Place} {ts : List Thunk} (h : listScan c M ts = .need q) {rs : List Place}
    {os : List Outcome} (hk : Keys c M' ts rs os) :
    ∃ pre post, rs = pre ++ q :: post ∧ M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  induction ts generalizing rs os with
  | nil => simp [listScan] at h
  | cons t ts ih =>
    simp only [listScan] at h
    have hk' : Keys c M' ([t] ++ ts) rs os := by simpa using hk
    obtain ⟨r1, r2, o1, o2, k1, k2, rfl, rfl⟩ := keys_append_elim hk'
    cases he : elemScan c M t with
    | need q' =>
      rw [he] at h
      simp only [KScan.seq, KScan.need.injEq] at h
      subst h
      obtain ⟨pre, post, h1, h2, h3⟩ := elemScan_need hext he k1
      exact ⟨pre, post ++ r2, by simp [h1], h2, h3⟩
    | stuck => rw [he] at h; simp [KScan.seq] at h
    | done rr oo =>
      rw [he] at h
      simp only [KScan.seq] at h
      cases hl : listScan c M ts with
      | need q' =>
        rw [hl] at h
        simp only [KScan.prepend, KScan.need.injEq] at h
        subst h
        have d1 := (elemScan_done_iff c M t rr oo).mp he
        obtain ⟨e1, -⟩ := Keys.det (Memo.agree_of_ext hext) d1 k1
        subst e1
        obtain ⟨pre, post, h1, h2, h3⟩ := ih hl k2
        refine ⟨rr ++ pre, post, by simp [h1], h2, ?_⟩
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact keys_defd' d1 r hr
        · exact h3 r hr
      | stuck => rw [hl] at h; simp [KScan.prepend] at h
      | done rr2 oo2 => rw [hl] at h; simp [KScan.prepend] at h

theorem listScan_stuck {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    {ts : List Thunk} (h : listScan c M ts = .stuck) {rs : List Place} {os : List Outcome}
    (hk : Keys c M' ts rs os) : False := by
  induction ts generalizing rs os with
  | nil => simp [listScan] at h
  | cons t ts ih =>
    simp only [listScan] at h
    have hk' : Keys c M' ([t] ++ ts) rs os := by simpa using hk
    obtain ⟨r1, r2, o1, o2, k1, k2, rfl, rfl⟩ := keys_append_elim hk'
    cases he : elemScan c M t with
    | need q' => rw [he] at h; simp [KScan.seq] at h
    | stuck => exact elemScan_stuck hext he k1
    | done rr oo =>
      rw [he] at h
      simp only [KScan.seq] at h
      cases hl : listScan c M ts with
      | need q' => rw [hl] at h; simp [KScan.prepend] at h
      | stuck => exact ih hl k2
      | done rr2 oo2 => rw [hl] at h; simp [KScan.prepend] at h

end Lemma.Link.Lists
