module

public import Specification.Ir.Reports

/-! Planning and its reports agree (`CORE.md` 6.6): a program is planned exactly when no spot has a
report. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Rejection.mem_order (k : Rejection) : k ∈ Rejection.order := by
  cases k <;> simp [Rejection.order]

theorem Spot.first_eq_none {P : Program} {A : Annotations} {L : Limits} {s : Spot} :
    s.first P A L = none ↔ ∀ k, Spot.Holds P A L k s := by
  unfold Spot.first
  rw [List.find?_eq_none]
  constructor
  · intro h k
    have := h k (Rejection.mem_order k)
    simpa using this
  · intro h k _
    simpa using h k

theorem Reports.eq_empty_iff {P : Program} {A : Annotations} {L : Limits} :
    Reports P A L = ∅ ↔ ∀ s k, Spot.Holds P A L k s := by
  constructor
  · intro h s k
    have : s.first P A L = none := by
      cases hf : s.first P A L with
      | none => rfl
      | some k' =>
        have : (s, k') ∈ Reports P A L := hf
        rw [h] at this
        exact absurd this (by simp)
    exact Spot.first_eq_none.mp this k
  · intro h
    ext r
    simp only [Reports, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hr
    have := Spot.first_eq_none.mpr (h r.1)
    rw [this] at hr
    cases hr

theorem Definition.member_mem {D : Definition} {l : Nat} {m : MemberDecl}
    (h : D.member l = some m) : m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Definition.member_of_nodup {D : Definition} {m : MemberDecl}
    (hn : (D.members.map (·.label)).Nodup) (hm : m ∈ D.members) : D.member m.label = some m := by
  unfold Definition.member
  cases hf : D.members.find? (·.label = m.label) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf m hm)
  | some m' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : m'.label = m.label := by simpa using List.find?_some hf
    have : m' = m := by
      have := List.inj_on_of_nodup_map hn h1 hm h2
      exact this
    rw [this]

theorem Definition.mem_roots {A : Annotations} {d : Nat} {D : Definition} {r : Expr × Ann} :
    r ∈ D.roots A d ↔ (∃ m ∈ D.members, r = (m.expr, A.member d m.label)) ∨
      ∃ t ∈ D.tables, ∃ row ∈ t.rows, r = (row.size, A.size d t.measure row.name) := by
  unfold Definition.roots Definition.rootsOf
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨o, e, a⟩, (⟨m, hm, h⟩ | ⟨t, ht, row, hr, h⟩), rfl⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact Or.inl ⟨m, hm, rfl⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact Or.inr ⟨t, ht, row, hr, rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, row, hr, rfl⟩)
    · exact ⟨_, Or.inl ⟨m, hm, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨t, ht, row, hr, rfl⟩, rfl⟩

theorem Program.mem_applications {P : Program} {A : Annotations} {d f : Nat}
    {args : List (Nat × Expr)} {b : Bool} {ann : Ann} :
    (d, f, args, b, ann) ∈ P.applications A ↔ ∃ D, P.definitions[d]? = some D ∧
      ∃ r ∈ D.roots A d, ∃ o ∈ Expr.occ 0 r.2 r.1, ∃ n, o.1 = .apply f n args ∧
        b = o.2.2.1 ∧ ann = o.2.2.2 := by
  unfold Program.applications Definition.occs
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨D, i⟩, hDi, o, ⟨r, hr, ho⟩, hmatch⟩
    split at hmatch
    · rename_i f' n args' hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmatch
      exact ⟨D, hDi, r, hr, o, ho, n, hq, rfl, rfl⟩
    · simp at hmatch
  · rintro ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩
    refine ⟨(D, d), hD, o, ⟨r, hr, ho⟩, ?_⟩
    simp only [hq]

theorem planned_holds {P : Program} {A : Annotations} {L : Limits} (h : Planned P A L) :
    ∀ s k, Spot.Holds P A L k s := by
  have hacc := h.haccepted
  have root_scope : ∀ {d : Nat} {D : Definition}, P.definitions[d]? = some D →
      ∀ r ∈ D.roots A d, P.ScopeOk d r.1 r.2 := by
    intro d D hD r hr
    refine ⟨hacc.hshaped d D hD r hr, hacc.hscope.2.2.2.1 d D hD r hr, ?_⟩
    intro o ho f n args hq
    have hmem : (d, f, args, o.2.2.1, o.2.2.2) ∈ P.applications A :=
      Program.mem_applications.mpr ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩
    exact ⟨hacc.hscope.2.1 _ hmem, fun hb => hacc.hscope.2.2.1 _ hmem hb⟩
  intro s k
  cases s with
  | program =>
    cases k <;> simp only [Spot.Holds]
    · exact hacc.hscope.2.2.2.2
    · exact hacc.htyped.1
    · exact h.hsmall
    · exact ⟨h.hsteps, h.hlimit⟩
  | measure m =>
    cases k <;> simp only [Spot.Holds]
    · exact hacc.htyped.2.1 m
  | definition d =>
    cases k <;> simp only [Spot.Holds]
    · intro D hD; exact hacc.hscope.1 d D hD
    · intro D hD; exact (hacc.htyped.2.2 d D hD).1
  | member d l =>
    cases k <;> simp only [Spot.Holds]
    · intro D m hD hm
      obtain ⟨hmem, rfl⟩ := Definition.member_mem hm
      exact root_scope hD _ (Definition.mem_roots.mpr (Or.inl ⟨m, hmem, rfl⟩))
    · intro D m hD hm
      obtain ⟨hmem, rfl⟩ := Definition.member_mem hm
      exact (hacc.hranked d D hD).1 _ (Definition.mem_roots.mpr (Or.inl ⟨m, hmem, rfl⟩))
    · intro D m hD hm
      obtain ⟨hmem, rfl⟩ := Definition.member_mem hm
      exact (hacc.htyped.2.2 d D hD).2.1 m hmem
    · intro D m hD hm
      obtain ⟨hmem, rfl⟩ := Definition.member_mem hm
      exact ⟨hacc.hlengths.1 d D hD _ (Definition.mem_roots.mpr (Or.inl ⟨m, hmem, rfl⟩)),
        hacc.hlengths.2 d D hD m hmem⟩
  | size d m u =>
    cases k <;> simp only [Spot.Holds]
    · intro D t r hD ht hm hr hu
      subst hm hu
      exact root_scope hD _ (Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩))
    · intro D t r hD ht hm hr hu
      subst hm hu
      exact ⟨(hacc.hranked d D hD).1 _ (Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩)),
        (hacc.hranked d D hD).2 t ht r hr⟩
    · intro D t r hD ht hm hr hu
      exact (hacc.htyped.2.2 d D hD).2.2 t ht r hr
    · intro D t r hD ht hm hr hu
      subst hm hu
      exact hacc.hlengths.1 d D hD _ (Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩))

theorem holds_planned {P : Program} {A : Annotations} {L : Limits}
    (h : ∀ s k, Spot.Holds P A L k s) : Planned P A L := by
  have hn : ∀ {d : Nat} {D : Definition}, P.definitions[d]? = some D →
      (D.members.map (·.label)).Nodup := fun {d D} hD =>
    (h (.definition d) .typing D hD).1
  have hroot : ∀ {d : Nat} {D : Definition}, P.definitions[d]? = some D →
      ∀ r ∈ D.roots A d, P.ScopeOk d r.1 r.2 := by
    intro d D hD r hr
    rcases Definition.mem_roots.mp hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
    · exact h (.member d m.label) .scope D m hD (Definition.member_of_nodup (hn hD) hm)
    · exact h (.size d t.measure row.name) .scope D t row hD ht rfl hrow rfl
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d D hD r hr
    exact (hroot hD r hr).1
  · intro d D hD
    exact h (.definition d) .scope D hD
  · rintro ⟨d, f, args, b, ann⟩ ha
    obtain ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩ := Program.mem_applications.mp ha
    exact ((hroot hD r hr).2.2 o ho f n args hq).1
  · rintro ⟨d, f, args, b, ann⟩ ha hb
    obtain ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩ := Program.mem_applications.mp ha
    exact ((hroot hD r hr).2.2 o ho f n args hq).2 hb
  · intro d D hD r hr
    exact (hroot hD r hr).2.1
  · exact h .program .scope
  · intro d D hD
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases Definition.mem_roots.mp hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
      · exact h (.member d m.label) .ranking D m hD (Definition.member_of_nodup (hn hD) hm)
      · exact (h (.size d t.measure row.name) .ranking D t row hD ht rfl hrow rfl).1
    · intro t ht r hr
      exact (h (.size d t.measure r.name) .ranking D t r hD ht rfl hr rfl).2
  · refine ⟨(h .program .typing : P.root < P.definitions.length), fun i => h (.measure i) .typing, ?_⟩
    intro d D hD
    refine ⟨h (.definition d) .typing D hD, ?_, ?_⟩
    · intro m hm
      exact h (.member d m.label) .typing D m hD (Definition.member_of_nodup (hn hD) hm)
    · intro t ht r hr
      exact h (.size d t.measure r.name) .typing D t r hD ht rfl hr rfl
  · refine ⟨?_, ?_⟩
    · intro d D hD r hr
      rcases Definition.mem_roots.mp hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
      · exact (h (.member d m.label) .lengths D m hD (Definition.member_of_nodup (hn hD) hm)).1
      · exact h (.size d t.measure row.name) .lengths D t row hD ht rfl hrow rfl
    · intro d D hD m hm
      exact (h (.member d m.label) .lengths D m hD (Definition.member_of_nodup (hn hD) hm)).2
  · exact (h .program .size : ¬ TooLarge P A)
  · exact ((h .program .steps : P.bound A L.rows ≤ L.steps ∧ P.bound A L.rows ≤ longest)).1
  · exact ((h .program .steps : P.bound A L.rows ≤ L.steps ∧ P.bound A L.rows ≤ longest)).2

/-- Planning and its reports agree. -/
theorem reportsComplete : ReportsComplete := by
  intro P A L
  rw [Reports.eq_empty_iff]
  exact ⟨planned_holds, holds_planned⟩

end Lemma.Ir
