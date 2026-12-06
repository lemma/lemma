module
public import Specification.Ir.QueryWorld

/-! Part C9d of goal 5: what `AInstanceAt` is at the keys that a walk of `world.rs` follows from the
front (`walk_steps`), one application or one row `[label, position]` at a time.

- `walkable`: the keys made of such parts; every key of `AInstanceAt` is one (`ainst_walkable`), and
  a walkable key followed by more is walkable as the more is (`walkable_append`).
- `ainst_path`: the instance at a key has that key as its path.
- `ainst_prefix`: an instance at a key gives one at every walkable prefix of it.
- `ainst_app_iff`, `ainst_row_iff`: the instances at a key that ends in an application or a row, by
  the instances at the key before it. -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Lemma.Ir

/-- The keys a walk follows: applications, and rows (a label followed by a position). -/
def walkable : Key → Bool
  | [] => true
  | .application _ :: r => walkable r
  | .label _ :: .position _ :: r => walkable r
  | _ => false

theorem walkable_append : ∀ (K : Key), walkable K = true → ∀ T, walkable (K ++ T) = walkable T
  | [], _, _ => rfl
  | .application _ :: r, h, T => by
    simp only [walkable] at h
    simp only [List.cons_append, walkable]
    exact walkable_append r h T
  | .label _ :: .position _ :: r, h, T => by
    simp only [walkable] at h
    simp only [List.cons_append, walkable]
    exact walkable_append r h T
  | [.label _], h, _ => by simp [walkable] at h
  | .label _ :: .label _ :: _, h, _ => by simp [walkable] at h
  | .label _ :: .application _ :: _, h, _ => by simp [walkable] at h
  | .position _ :: _, h, _ => by simp [walkable] at h

variable {w : World}

/-- Every key of `AInstanceAt` is walkable. -/
theorem ainst_walkable {K : Key} {I : Instance} {rs : List Place} (h : AInstanceAt w K I rs) :
    walkable K = true := by
  match K, I, rs, h with
  | _, _, _, .root => rfl
  | _, _, _, .app hi _ _ _ => rw [walkable_append _ (ainst_walkable hi)]; rfl
  | _, _, _, .row hi _ _ _ _ _ _ => rw [walkable_append _ (ainst_walkable hi)]; rfl
termination_by K.length
decreasing_by all_goals simp

/-- The instance at a key has the key as its path. -/
theorem ainst_path {K : Key} {I : Instance} {rs : List Place} (h : AInstanceAt w K I rs) :
    I.path = K := by
  cases h with
  | root => rfl
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

/-- A walkable key followed by a label alone is not walkable. -/
theorem walkable_label {P : Key} (hP : walkable P = true) (l : Nat) :
    walkable (P ++ [.label l]) = false := by
  rw [walkable_append _ hP]; rfl

/-- An instance at a key gives an instance at every walkable prefix of it. -/
theorem ainst_prefix {K : Key} {J : Instance} {rs : List Place} (h : AInstanceAt w K J rs) :
    ∀ P T, K = P ++ T → walkable P = true → ∃ I rs', AInstanceAt w P I rs' := by
  match K, J, rs, h with
  | _, _, _, .root =>
    intro P T hK _
    have : P = [] := (List.append_eq_nil_iff.mp hK.symm).1
    subst this
    exact ⟨_, _, .root⟩
  | _, _, _, .app hi he hm hp =>
    intro P T hK hP
    rcases List.eq_nil_or_concat T with hT | ⟨T', x, hT⟩
    · subst hT
      rw [List.append_nil] at hK
      subst hK
      exact ⟨_, _, .app hi he hm hp⟩
    · subst hT
      rw [List.concat_eq_append, ← List.append_assoc] at hK
      obtain ⟨h1, -⟩ := List.append_inj' hK rfl
      exact ainst_prefix hi P T' h1 hP
  | _, _, _, .row (l := l) (k := k) hi hD hmm hr ht hf hp =>
    intro P T hK hP
    rcases List.eq_nil_or_concat T with hT | ⟨T', x, hT⟩
    · subst hT
      rw [List.append_nil] at hK
      subst hK
      exact ⟨_, _, .row hi hD hmm hr ht hf hp⟩
    · subst hT
      rw [List.concat_eq_append, ← List.append_assoc, List.append_cons _ (Segment.label l) [.position k]] at hK
      obtain ⟨h1, -⟩ := List.append_inj' hK rfl
      rcases List.eq_nil_or_concat T' with hT' | ⟨T'', y, hT'⟩
      · subst hT'
        rw [List.append_nil] at h1
        subst h1
        rw [walkable_label (ainst_walkable hi)] at hP
        exact absurd hP (by decide)
      · subst hT'
        rw [List.concat_eq_append, ← List.append_assoc] at h1
        obtain ⟨h2, -⟩ := List.append_inj' h1 rfl
        exact ainst_prefix hi P T'' h2 hP
termination_by K.length
decreasing_by all_goals simp

/-- The instances at a key that ends in an application. -/
theorem ainst_app_iff {P : Key} {n : Nat} {J : Instance} :
    (∃ rs, AInstanceAt w (P ++ [.application n]) J rs) ↔
      ∃ I rs l e, AInstanceAt w P I rs ∧ w.ctx.evidence.application I.definition n = some (l, e) ∧
        MayOut w ⟨I.frameOf l, e⟩ (.val (.inst J)) ∧ J.path = P ++ [.application n] := by
  constructor
  · rintro ⟨rs, h⟩
    generalize hK : P ++ [Segment.application n] = K at h
    cases h with
    | root => simp at hK
    | app hi he hm hp =>
      obtain ⟨h1, h2⟩ := List.append_inj' hK rfl
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at h2
      subst h1 h2
      exact ⟨_, _, _, _, hi, he, hm, hp⟩
    | row hi _ _ _ _ _ _ =>
      rw [show ∀ (q : Key) a b, q ++ [a, b] = (q ++ [a]) ++ [b] by simp] at hK
      have := (List.append_inj' hK rfl).2
      simp at this
  · rintro ⟨I, rs, l, e, hi, he, hm, hp⟩
    exact ⟨_, .app hi he hm hp⟩

/-- The instances at a key that ends in a row. -/
theorem ainst_row_iff {P : Key} {l k : Nat} {J : Instance} :
    (∃ rs, AInstanceAt w (P ++ [.label l, .position k]) J rs) ↔
      ∃ I rs D m t, AInstanceAt w P I rs ∧ w.ctx.prog.definitions[I.definition]? = some D ∧
        D.member l = some m ∧ w.RowsRead I l m ∧ ElemFrom w ⟨I.frame l, m.expr⟩ t ∧
        ForceOut w t (.val (.inst J)) ∧ J.path = P ++ [.label l, .position k] := by
  constructor
  · rintro ⟨rs, h⟩
    generalize hK : P ++ [Segment.label l, .position k] = K at h
    cases h with
    | root => simp at hK
    | app hi he hm hp =>
      rw [show ∀ (q : Key) a b, q ++ [a, b] = (q ++ [a]) ++ [b] by simp] at hK
      have := (List.append_inj' hK rfl).2
      simp at this
    | row hi hD hmm hr ht hf hp =>
      obtain ⟨h1, h2⟩ := List.append_inj' hK rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      subst h1
      exact ⟨_, _, _, _, _, hi, hD, hmm, hr, ht, hf, hp⟩
  · rintro ⟨I, rs, D, m, t, hi, hD, hmm, hr, ht, hf, hp⟩
    exact ⟨_, .row hi hD hmm hr ht hf hp⟩

/-- No instance at a key that is not walkable. -/
theorem ainst_not_walkable {K : Key} (hK : walkable K = false) (I : Instance) (rs : List Place) :
    ¬ AInstanceAt w K I rs := fun h => by rw [ainst_walkable h] at hK; cases hK

end Lemma.Link.QueryWorld
