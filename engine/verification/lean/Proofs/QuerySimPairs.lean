module
public import Proofs.QuerySimRestPass
public import Proofs.QueryOwner
public import Proofs.Stability

/-! The simulation for the pairs of worlds of the theorems, at every place of the source: the pair of
Shrinking (`c'.widening A` into `c.widening A`) and the pair of the answer (`c'.answerWorld` into
`c.widening A`). What the simulation needs is `SimOkAtR` at every place (`simOkAtR_all`) and
`SimChange`: a list changes only at a good place, where it follows by induction on `μ`
(`QuerySimChange`); in the answer world no list changes. The requests of the target give no rows, so
no frame need be at the site of its path.

A key that a key of a source frame becomes matches what the key matches when every row on the
matched key is on the path of a site (`Key.Gen.matches`); the rows on the path of a frame of an
answer are (`entry_rowsSited`). -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank

/-- The labels of the members of a definition of a planned program are distinct. -/
theorem labels_nodup {c : Ctx} {A : Annotations} (hS : Setup c A) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (D.members.map (·.label)).Nodup :=
  fun d D hD => (hS.planned.htyped.2.2 d D hD).1.1

/-! ## The pair of Shrinking -/

theorem simOkS_widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c') (π : Place) :
    SimOkS (c'.widening A) (c.widening A) π :=
  ⟨fun _ _ _ hκ => simOkAtR_all hκ, simChange_widening hS hS' hE (fun _ _ hκ => simOkAtR_all hκ) π⟩

theorem sim_mayOut_widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    {π₁ π₂ : Place} {o : Outcome}
    (h : MayOut (c'.widening A) π₁ o)
    (hπ : PRel (c.widening A) π₁ π₂) : Covered (c.widening A) π₂ o :=
  sim_mayOut (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_widening hS' hE π₁) (simOkS_widening hS hS' hE π₁) hπ

theorem sim_mayBePresent_widening {c c' : Ctx} {A : Annotations}
    (hS : Setup c A) (hS' : Setup c' A) (hE : Extends c c')
    {π₁ π₂ : Place}
    (h : MayBePresent (c'.widening A) π₁)
    (hπ : PRel (c.widening A) π₁ π₂) : MayBePresent (c.widening A) π₂ :=
  sim_mayBePresent (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_widening hS' hE π₁) (simOkS_widening hS hS' hE π₁) hπ

theorem sim_pending_widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Pending (c'.widening A) π₁ ρ₁)
    (hπ : PRel (c.widening A) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A) ρ₁ ρ₂ ∧ Pending (c.widening A) π₂ ρ₂ :=
  sim_pending (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_widening hS' hE π₁) (simOkS_widening hS hS' hE π₁) hπ

theorem sim_reaches_widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Reaches (c'.widening A) π₁ ρ₁)
    (hπ : PRel (c.widening A) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A) ρ₁ ρ₂ ∧ Reaches (c.widening A) π₂ ρ₂ :=
  sim_reaches (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_widening hS' hE π₁) (simOkS_widening hS hS' hE π₁) hπ

/-! ## The pair of the answer -/

theorem KeyAgree.answer {c c' : Ctx} {A : Annotations}
    (hS' : Setup c' A) (hE : Extends c c') (K : Key) :
    KeyAgree (c'.answerWorld) (c.widening A) c'.openW c.openW K :=
  KeyAgree.widening hS' hE K

theorem simOkS_answer {c c' : Ctx} {A : Annotations} (π : Place) :
    SimOkS (c'.answerWorld) (c.widening A) π :=
  simOkS_answer_of (fun _ _ hκ => simOkAtR_all hκ) π

/-- The two worlds of the answer pair agree on what every place may be: the requests of the target
give no rows. -/
theorem simAgree_answer {c c' : Ctx} {A : Annotations} (hS' : Setup c' A)
    (hE : Extends c c') (π : Place) :
    SimAgree (c'.answerWorld) (c.widening A) c'.openW c.openW π :=
  SimAgree.of_global (KeyAgree.answer hS' hE) fun h => h.elim

theorem sim_mayOut_answer {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    {π₁ π₂ : Place} {o : Outcome}
    (h : MayOut (c'.answerWorld) π₁ o)
    (hπ : PRel (c.widening A) π₁ π₂) : Covered (c.widening A) π₂ o :=
  sim_mayOut (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_answer hS' hE π₁) (simOkS_answer π₁) hπ

theorem sim_mayBePresent_answer {c c' : Ctx} {A : Annotations}
    (hS : Setup c A) (hS' : Setup c' A) (hE : Extends c c')
    {π₁ π₂ : Place}
    (h : MayBePresent (c'.answerWorld) π₁)
    (hπ : PRel (c.widening A) π₁ π₂) : MayBePresent (c.widening A) π₂ :=
  sim_mayBePresent (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_answer hS' hE π₁) (simOkS_answer π₁) hπ

theorem sim_pending_answer {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Pending (c'.answerWorld) π₁ ρ₁)
    (hπ : PRel (c.widening A) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A) ρ₁ ρ₂ ∧ Pending (c.widening A) π₂ ρ₂ :=
  sim_pending (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_answer hS' hE π₁) (simOkS_answer π₁) hπ

theorem sim_reaches_answer {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Reaches (c'.answerWorld) π₁ ρ₁)
    (hπ : PRel (c.widening A) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A) ρ₁ ρ₂ ∧ Reaches (c.widening A) π₂ ρ₂ :=
  sim_reaches (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A) h
    (simAgree_answer hS' hE π₁) (simOkS_answer π₁) hπ

/-! ## The rows on the path of a frame of an answer -/

/-- A row on a path that ends in an application and the positions of its elements is on the part
before the application. -/
theorem row_before_app {a P : Key} {l j n : Nat} : ∀ (Q : List Nat) (rest : Key),
    a ++ [.label l, .position j] ++ rest = P ++ [.application n] ++ Q.map Segment.position →
    ∃ rest', P = a ++ [.label l, .position j] ++ rest' := by
  intro Q
  induction Q using List.reverseRecOn with
  | nil =>
    intro rest e
    rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
    · have e' : (a ++ [.label l]) ++ [.position j] = P ++ [Segment.application n] := by
        simpa using e
      have := (List.append_inj' e' rfl).2
      simp at this
    · have e' : (a ++ [.label l, .position j] ++ r0) ++ [x] = P ++ [Segment.application n] := by
        simpa using e
      exact ⟨r0, (List.append_inj' e' rfl).1.symm⟩
  | append_singleton Q0 q ih =>
    intro rest e
    rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
    · exfalso
      rcases List.eq_nil_or_concat Q0 with rfl | ⟨Q1, q1, rfl⟩
      · have e' : a ++ [Segment.label l, .position j] =
            P ++ [Segment.application n, Segment.position q] := by simpa using e
        have := (List.append_inj' e' rfl).2
        simp at this
      · have e' : a ++ [Segment.label l, .position j] =
            (P ++ [Segment.application n] ++ Q1.map Segment.position) ++
              [Segment.position q1, Segment.position q] := by simpa using e
        have := (List.append_inj' e' rfl).2
        simp at this
    · have e' : (a ++ [.label l, .position j] ++ r0) ++ [x] =
          (P ++ [Segment.application n] ++ Q0.map Segment.position) ++ [Segment.position q] := by
        simpa using e
      exact ih r0 (List.append_inj' e' rfl).1

/-- Every row on the path of an instance that an answer makes is on the path of a site: a row is a
row that the request gives of a list of a member of the site of its instance. -/
theorem made_rowsSited {c : Ctx} {A : Annotations} {es : List Entry}
    (hS : Setup c A) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ (n : Nat) (i : Instance), i.path.length = n → BoundProof.Made c es i →
      c.RowsSited i.path := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hi
    cases hi with
    | root =>
      intro a l j rest e
      simp [Ctx.rootInstance, Instance.path] at e
    | @apply e Φ f n' args he hp =>
      have hm := BoundProof.answer_made hS hA hall e he
      rw [hp] at hm
      have hlt : Φ.instance.path.length < n := by
        rw [← hn]
        simp [BoundProof.applyInst, Instance.path]
      have h0 := ih _ hlt Φ.instance rfl hm
      intro a l j rest hq
      obtain ⟨rest', hr⟩ := row_before_app Φ.positions rest hq.symm
      exact h0 a l j rest' hr
    | @row e Φ l fb dd n' j0 D m hi' he hp hb hD hm hty hr hj =>
      have hlt : Φ.instance.path.length < n := by
        rw [← hn]
        simp [Instance.path]
      have h0 := ih _ hlt Φ.instance rfl hi'
      intro a l' j rest hq
      have e0 : a ++ [Segment.label l', .position j] ++ rest =
          Φ.instance.path ++ [.label l, .position (j0 + 1)] := hq.symm
      rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
      · rw [List.append_nil] at e0
        rw [e0]
        obtain ⟨p, l₀, d, D₀, m₀, hk, hs, hD₀, hm₀, hg, -⟩ :=
          hS.intake.legal _ (by rw [hr]; simp)
        obtain ⟨hp', hl⟩ := List.append_inj' hk rfl
        have hl' : l = l₀ := by simpa using hl
        subst hl' hp'
        have hd : d = Φ.instance.definition := by
          have := framesSited' hS hA hall e he d (by rw [hp]; exact hs)
          rw [hp] at this
          exact this
        subst hd
        cases hD.symm.trans hD₀
        cases hm.symm.trans hm₀
        exact ⟨dd, (Ctx.sitesRight c _ _).mpr
          (.row ((Ctx.sitesRight c _ _).mp hs) hD hm hg hty (by omega))⟩
      rcases List.eq_nil_or_concat r0 with rfl | ⟨r1, y, rfl⟩
      · exfalso
        have e' : (a ++ [Segment.label l'] ++ [.position j]) ++ [x] =
            (Φ.instance.path ++ [.label l]) ++ [.position (j0 + 1)] := by simpa using e0
        have := (List.append_inj' (List.append_inj' e' rfl).1 rfl).2
        simp at this
      · have e' : (a ++ [Segment.label l', .position j] ++ r1) ++ [y, x] =
            Φ.instance.path ++ [.label l, .position (j0 + 1)] := by simpa using e0
        exact h0 a l' j r1 (List.append_inj' e' rfl).1.symm

/-- Every row on the key of a member of the frame of a place of an answer is on the path of a
site. -/
theorem entry_rowsSited {c : Ctx} {A : Annotations} {es : List Entry}
    (hS : Setup c A) (hT : TotalLaw c es) {e : Entry} (he : e ∈ es) (l : Nat) :
    c.RowsSited (e.place.frame.keyOf l) := by
  have h := made_rowsSited hS hT.1 hT.placedIn _ _ rfl
    (BoundProof.answer_made hS hT.1 hT.placedIn e he)
  intro a l' j rest e0
  rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
  · exfalso
    have e' : e.place.frame.instance.path ++ [Segment.label l] =
        (a ++ [.label l']) ++ [.position j] := by simpa [Frame.keyOf] using e0
    have := (List.append_inj' e' rfl).2
    simp at this
  · have e' : e.place.frame.instance.path ++ [Segment.label l] =
        (a ++ [.label l', .position j] ++ r0) ++ [x] := by simpa [Frame.keyOf] using e0
    exact h a l' j r0 (List.append_inj' e' rfl).1

end Lemma.Ir
