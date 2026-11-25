import Specification.Core

/-! The combinators of outcomes (`CORE.md` 7.4, 7.5, 7.6), and what they read. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open Specification

/-- The operands read are a prefix: all of them, or up to the first that stops the walk. -/
theorem readUntil_prefix {A : Type} {P : A → Prop} {ops rest : List A}
    (hn : ∀ a ∈ ops.dropLast, ¬ P a) (he : rest = [] ∨ ∃ a ∈ ops, P a) :
    readUntil P (ops ++ rest) = ops := by
  induction ops with
  | nil =>
    rcases he with rfl | ⟨a, ha, -⟩
    · rfl
    · simp at ha
  | cons b ops ih =>
    simp only [List.cons_append, readUntil]
    split_ifs with hb
    · cases ops with
      | nil => rfl
      | cons c ops => exact absurd hb (hn b (by simp))
    · congr 1
      apply ih
      · intro a ha
        cases ops with
        | nil => simp at ha
        | cons c ops =>
          apply hn
          rw [List.dropLast_cons_of_ne_nil (by simp)]
          exact List.mem_cons_of_mem _ ha
      · rcases he with rfl | ⟨a, ha, hd⟩
        · exact .inl rfl
        · right
          rcases List.mem_cons.mp ha with rfl | ha
          · exact absurd hd hb
          · exact ⟨a, ha, hd⟩

theorem readUntil_past {A : Type} {P : A → Prop} {ops : List A} (rest : List A)
    (h : ∀ a ∈ ops, ¬ P a) : readUntil P (ops ++ rest) = ops ++ readUntil P rest := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    simp only [List.cons_append, readUntil]
    rw [ite_eq_right (h a List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem readUntil_map {A B : Type} {P : B → Prop} (f : A → B) (l : List A) :
    readUntil P (l.map f) = (readUntil (fun a => P (f a)) l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, readUntil]
    split_ifs
    · rfl
    · rw [ih, List.map_cons]

/-- A strict operator is what it is of the operands that are read. -/
theorem strict_readUntil (os : List Out) (f : List Val → Out) :
    strict (Specification.readUntil Out.IsVeto os) f = strict os f := by
  by_cases h : ∃ o ∈ os, o.IsVeto
  · have key : ∀ os : List Out, (∃ o ∈ os, o.IsVeto) →
        ((Specification.readUntil Out.IsVeto os).filterMap Out.veto?).head? =
          (os.filterMap Out.veto?).head? ∧ (os.filterMap Out.veto?).head? ≠ none := by
      intro os
      induction os with
      | nil => simp
      | cons o os ih =>
        intro h
        simp only [Specification.readUntil]
        by_cases ho : o.IsVeto
        · rw [ite_eq_left ho]
          obtain ⟨m, rfl⟩ := ho
          simp [Out.veto?]
        · rw [ite_eq_right ho]
          have h' : ∃ o ∈ os, o.IsVeto := by
            obtain ⟨x, hx, hv⟩ := h
            rcases List.mem_cons.mp hx with rfl | hx
            · exact absurd hv ho
            · exact ⟨x, hx, hv⟩
          have hn : o.veto? = none := by
            cases o with
            | veto m => exact absurd ⟨m, rfl⟩ ho
            | value v => rfl
            | waits N => rfl
          rw [List.filterMap_cons_none hn, List.filterMap_cons_none hn]
          exact ih h'
    obtain ⟨h1, h2⟩ := key os h
    unfold strict
    rw [h1]
    cases hm : (os.filterMap Out.veto?).head? with
    | none => exact absurd hm h2
    | some m => rfl
  · have : Specification.readUntil Out.IsVeto os = os := by
      push Not at h
      have := readUntil_past (P := Out.IsVeto) [] h
      simpa [Specification.readUntil] using this
    rw [this]

/-- A junction is what it is of the operands that are read. -/
theorem junction_readUntil (β : Bool) (os : List Out) :
    Specification.junction β (Specification.readUntil (Out.Absorbs β) os) =
      Specification.junction β os := by
  by_cases h : ∃ o ∈ os, o.Absorbs β
  · have key : ∀ os : List Out, (∃ o ∈ os, o.Absorbs β) →
        ∃ o ∈ Specification.readUntil (Out.Absorbs β) os, o.Absorbs β := by
      intro os
      induction os with
      | nil => simp
      | cons o os ih =>
        rintro ⟨x, hx, hv⟩
        simp only [Specification.readUntil]
        split_ifs with ho
        · exact ⟨o, by simp, ho⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hv ho
          · obtain ⟨y, hy, hy'⟩ := ih ⟨x, hx, hv⟩
            exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    unfold Specification.junction
    rw [ite_eq_left h, ite_eq_left (key os h)]
  · have : Specification.readUntil (Out.Absorbs β) os = os := by
      push Not at h
      have := readUntil_past (P := Out.Absorbs β) [] h
      simpa [Specification.readUntil] using this
    rw [this]

theorem branch_false {v : Val} (hv : v ≠ .boolean true) (b d : Out) :
    Specification.branch (.value v) b d = d := by
  unfold Specification.branch
  split
  · rename_i he
    exact absurd (Out.value.inj he) hv
  · rfl
  · rename_i h1 h2
    exact absurd rfl (h2 v)

theorem branch_stop {c : Out} (hc : c.NoValue) (b d : Out) : Specification.branch c b d = c := by
  unfold Specification.branch
  split
  · exact absurd rfl (hc _)
  · exact absurd rfl (hc _)
  · rfl

/-! ## The cases of walks -/

/-- The first with a property, if there is one. -/
theorem first_split {A : Type} (P : A → Prop) (l : List A) :
    (∃ pre a post, l = pre ++ a :: post ∧ (∀ x ∈ pre, ¬ P x) ∧ P a) ∨ ∀ x ∈ l, ¬ P x := by
  induction l with
  | nil => exact .inr (by simp)
  | cons b l ih =>
    by_cases hb : P b
    · exact .inl ⟨[], b, l, rfl, by simp, hb⟩
    · rcases ih with ⟨pre, a, post, rfl, hp, ha⟩ | hn
      · refine .inl ⟨b :: pre, a, post, rfl, ?_, ha⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hp x hx
      · refine .inr fun x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hn x hx

theorem readUntil_all {A : Type} {P : A → Prop} {l : List A} (h : ∀ a ∈ l, ¬ P a) :
    readUntil P l = l := by
  have := readUntil_past (P := P) [] h
  simpa [Specification.readUntil] using this

theorem readUntil_split {A : Type} {P : A → Prop} {pre post : List A} {a : A}
    (h : ∀ x ∈ pre, ¬ P x) (ha : P a) : readUntil P (pre ++ a :: post) = pre ++ [a] := by
  rw [readUntil_past _ h, readUntil, ite_eq_left ha]

theorem mem_readUntil {A : Type} {P : A → Prop} {l : List A} {a : A} (h : a ∈ readUntil P l) :
    a ∈ l := by
  induction l with
  | nil => simp [readUntil] at h
  | cons b l ih =>
    simp only [readUntil] at h
    split_ifs at h
    · rw [List.mem_singleton.mp h]; simp
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem noVeto_filterMap {os : List Out} (h : ∀ o ∈ os, ¬ o.IsVeto) :
    os.filterMap Out.veto? = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro o ho
  cases o with
  | veto m => exact absurd ⟨m, rfl⟩ (h _ ho)
  | value v => rfl
  | waits N => rfl

theorem values_map {os : List Out} (hv : ∀ o ∈ os, ¬ o.IsVeto) (hw : ∀ o ∈ os, ¬ o.IsWaiting) :
    os = (os.filterMap Out.value?).map .value := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have ih := ih (fun x hx => hv x (by simp [hx])) (fun x hx => hw x (by simp [hx]))
    cases o with
    | value v =>
      rw [List.filterMap_cons_some (f := Out.value?) (b := v) rfl, List.map_cons, ← ih]
    | veto m => exact absurd ⟨m, rfl⟩ (hv _ (by simp))
    | waits N => exact absurd ⟨N, rfl⟩ (hw _ (by simp))

/-- What a strict operator gives: the first veto, or what is waited for, or what the values give. -/
theorem strict_cases (os : List Out) (f : List Val → Out) :
    (∃ pre m post, os = pre ++ .veto m :: post ∧ (∀ o ∈ pre, ¬ o.IsVeto) ∧
      strict os f = .veto m) ∨
    ((∀ o ∈ os, ¬ o.IsVeto) ∧ (∃ o ∈ os, o.IsWaiting) ∧ strict os f = .waits (waited os)) ∨
    ∃ vs, os = vs.map .value ∧ strict os f = f vs := by
  rcases first_split Out.IsVeto os with ⟨pre, a, post, rfl, hp, m, rfl⟩ | hv
  · refine .inl ⟨pre, m, post, rfl, hp, ?_⟩
    unfold strict
    rw [List.filterMap_append, noVeto_filterMap hp, List.nil_append,
      List.filterMap_cons_some (f := Out.veto?) (b := m) rfl]
    rfl
  · by_cases hw : ∃ o ∈ os, o.IsWaiting
    · refine .inr (.inl ⟨hv, hw, ?_⟩)
      unfold strict
      rw [noVeto_filterMap hv]
      simp only [List.head?_nil]
      rw [ite_eq_left hw]
    · refine .inr (.inr ⟨os.filterMap Out.value?, ?_, ?_⟩)
      · exact values_map hv fun o ho h => hw ⟨o, ho, h⟩
      · unfold strict
        rw [noVeto_filterMap hv]
        simp only [List.head?_nil]
        rw [ite_eq_right hw]

/-- What a junction gives: the value that absorbs, or what is waited for, or the first veto, or the
other value. -/
theorem junction_cases (β : Bool) (os : List Out) :
    (∃ pre post, os = pre ++ .value (.boolean β) :: post ∧ (∀ o ∈ pre, ¬ o.Absorbs β) ∧
      junction β os = .value (.boolean β)) ∨
    ((∀ o ∈ os, ¬ o.Absorbs β) ∧ (∃ o ∈ os, o.IsWaiting) ∧ junction β os = .waits (waited os)) ∨
    ((∀ o ∈ os, ¬ o.Absorbs β) ∧ (∀ o ∈ os, ¬ o.IsWaiting) ∧ ∃ pre m post,
      os = pre ++ .veto m :: post ∧ (∀ o ∈ pre, ¬ o.IsVeto) ∧ junction β os = .veto m) ∨
    ((∀ o ∈ os, ¬ o.Absorbs β) ∧ (∃ vs : List Val, os = vs.map .value) ∧
      junction β os = .value (.boolean !β)) := by
  rcases first_split (Out.Absorbs β) os with ⟨pre, a, post, rfl, hp, rfl⟩ | ha
  · refine .inl ⟨pre, post, rfl, hp, ?_⟩
    unfold junction
    exact ite_eq_left ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
  · have hna : ¬ ∃ o ∈ os, o.Absorbs β := fun ⟨o, ho, h⟩ => ha o ho h
    by_cases hw : ∃ o ∈ os, o.IsWaiting
    · refine .inr (.inl ⟨ha, hw, ?_⟩)
      unfold junction
      rw [ite_eq_right hna, ite_eq_left hw]
    · have hw' : ∀ o ∈ os, ¬ o.IsWaiting := fun o ho h => hw ⟨o, ho, h⟩
      rcases first_split Out.IsVeto os with ⟨pre, a, post, rfl, hp, m, rfl⟩ | hv
      · refine .inr (.inr (.inl ⟨ha, hw', pre, m, post, rfl, hp, ?_⟩))
        unfold junction
        rw [ite_eq_right hna, ite_eq_right hw, List.filterMap_append, noVeto_filterMap hp,
          List.nil_append, List.filterMap_cons_some (f := Out.veto?) (b := m) rfl]
        rfl
      · refine .inr (.inr (.inr ⟨ha, ⟨_, values_map hv hw'⟩, ?_⟩))
        unfold junction
        rw [ite_eq_right hna, ite_eq_right hw, noVeto_filterMap hv]
        rfl

end Lemma.Proofs
