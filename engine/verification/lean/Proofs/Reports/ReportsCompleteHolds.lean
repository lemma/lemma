module

public import Specification.Ir.Reports
public import Proofs.RankParts

/-! Acceptance is the local planning checks of every kind at every spot. -/

@[expose] public section

namespace Lemma.Ir

open Classical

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

theorem Program.mem_applications {P : Program} {A : Annotations} {d f : Nat}
    {args : List (Nat × Expr)} {b : Bool} {ann : Ann} :
    (d, f, args, b, ann) ∈ P.applications A ↔ ∃ D, P.definitions[d]? = some D ∧
      ∃ r ∈ D.roots A d, ∃ o ∈ Expr.occ r.2 r.1, ∃ n, o.1 = .apply f n args ∧
        b = o.2.1 ∧ ann = o.2.2 := by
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

theorem accepted_holds {P : Program} {A : Annotations} (hacc : Accepted P A) :
    ∀ s k, Spot.Holds P A k s := by
  have root_scope : ∀ {d : Nat} {D : Definition}, P.definitions[d]? = some D →
      ∀ r ∈ D.roots A d, P.ScopeOk A d r.1 r.2 := by
    intro d D hD r hr
    refine ⟨hacc.hshaped d D hD r hr, hacc.hscope.2.2.2.1 d D hD r hr, ?_⟩
    intro o ho f n args hq
    have hmem : (d, f, args, o.2.1, o.2.2) ∈ P.applications A :=
      Program.mem_applications.mpr ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩
    exact ⟨hacc.hscope.2.1 _ hmem, fun hb => hacc.hscope.2.2.1 _ hmem hb⟩
  intro s k
  cases s with
  | program =>
    cases k <;> simp only [Spot.Holds]
    · exact hacc.hscope.2.2.2.2
    · exact hacc.htyped.1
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

/-- The local checks of the three kinds at every spot are acceptance. -/
theorem holds_accepted {P : Program} {A : Annotations}
    (scope : ∀ s, Spot.Holds P A .scope s)
    (ranking : ∀ s, Spot.Holds P A .ranking s)
    (typing : ∀ s, Spot.Holds P A .typing s) :
    Accepted P A := by
  have hn : ∀ {d : Nat} {D : Definition}, P.definitions[d]? = some D →
      (D.members.map (·.label)).Nodup := fun {d D} hD =>
    (typing (.definition d) D hD).1
  have hroot : ∀ {d : Nat} {D : Definition}, P.definitions[d]? = some D →
      ∀ r ∈ D.roots A d, P.ScopeOk A d r.1 r.2 := by
    intro d D hD r hr
    rcases Definition.mem_roots.mp hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
    · exact scope (.member d m.label) D m hD (Definition.member_of_nodup (hn hD) hm)
    · exact scope (.size d t.measure row.name) D t row hD ht rfl hrow rfl
  have hranked : RankedProgram P A := by
    intro d D hD
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases Definition.mem_roots.mp hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
      · exact ranking (.member d m.label) D m hD (Definition.member_of_nodup (hn hD) hm)
      · exact (ranking (.size d t.measure row.name) D t row hD ht rfl hrow rfl).1
    · intro t ht r hr
      exact (ranking (.size d t.measure r.name) D t r hD ht rfl hr rfl).2
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hranked, ?_⟩
  · intro d D hD r hr
    exact (hroot hD r hr).1
  · intro d D hD
    exact scope (.definition d) D hD
  · rintro ⟨d, f, args, b, ann⟩ ha
    obtain ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩ := Program.mem_applications.mp ha
    exact ((hroot hD r hr).2.2 o ho f n args hq).1
  · rintro ⟨d, f, args, b, ann⟩ ha hb
    obtain ⟨D, hD, r, hr, o, ho, n, hq, rfl, rfl⟩ := Program.mem_applications.mp ha
    exact ((hroot hD r hr).2.2 o ho f n args hq).2 hb
  · intro d D hD r hr
    exact (hroot hD r hr).2.1
  · exact scope .program
  · refine ⟨(typing .program : P.root < P.definitions.length), fun i => typing (.measure i), ?_⟩
    intro d D hD
    refine ⟨typing (.definition d) D hD, ?_, ?_⟩
    · intro m hm
      exact typing (.member d m.label) D m hD (Definition.member_of_nodup (hn hD) hm)
    · intro t ht r hr
      exact typing (.size d t.measure r.name) D t r hD ht rfl hr rfl

theorem accepted_iff_holds {P : Program} {A : Annotations} :
    Accepted P A ↔ ∀ s k, Spot.Holds P A k s :=
  ⟨accepted_holds, fun h => holds_accepted (fun s => h s .scope) (fun s => h s .ranking)
    (fun s => h s .typing)⟩

end Lemma.Ir
