module
public import Proofs.QueryOutcomeChainSibBind
public import Proofs.QueryClosureKnown

/-! Part OE of goal 5, run 28, step (c), first part: **made instances with one skeleton path have one
definition** (`OutcomeSib.madeX_def`), and the tools of the argument case.

`madeX_def`: two made instances (`MadeX`) whose paths are equal up to their positions (`finPZero`)
have one definition. By induction on the first: a path ends in an application, a label and a
position (a row, a root), or is empty (the root); the part before the trailing positions is told by
`finPZero` (`trail_eq`). Two applications: one maker definition (induction), one name, so one
definition applied (`apply_key_unique`). Two rows: one definition outside (induction), one member,
one row type. A root and a row or a root: the sites of their paths with every position `0` made `1`
are one (`finP_site_eq`), and a root and a made row are at the site of that path (`isRoot_site`,
`madeX_ms`).

Also: `FrameOwn.HoldF.mono_io` (`mono` whose owner part may use the instance part), `avoidI` failing,
the makers of the accepting world of an application of the world, and `ProvW` of a frame that
satisfies `madeXC`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand QueryFinitePattern

variable {w : World} {A : Annotations}

/-! ## Trailing positions -/

/-- A list that ends in a part other than `z` and `a` copies of `z` tells the part, what is before it
and `a`. -/
theorem trail_eq {α : Type} {z s s' : α} (hs : s ≠ z) (hs' : s' ≠ z) :
    ∀ (a b : Nat) {xs ys : List α}, xs ++ s :: List.replicate a z = ys ++ s' :: List.replicate b z →
      xs = ys ∧ s = s' ∧ a = b
  | 0, 0, xs, ys, h => by
    have h' : xs ++ [s] = ys ++ [s'] := h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨h1, h2, rfl⟩
  | 0, b + 1, xs, ys, h => by
    exfalso
    have h' : xs ++ [s] = (ys ++ s' :: List.replicate b z) ++ [z] := by
      simpa [List.replicate_succ'] using h
    obtain ⟨-, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    exact hs h2
  | a + 1, 0, xs, ys, h => by
    exfalso
    have h' : (xs ++ s :: List.replicate a z) ++ [z] = ys ++ [s'] := by
      simpa [List.replicate_succ'] using h
    obtain ⟨-, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    exact hs' h2.symm
  | a + 1, b + 1, xs, ys, h => by
    have h' : (xs ++ s :: List.replicate a z) ++ [z] = (ys ++ s' :: List.replicate b z) ++ [z] := by
      simpa [List.replicate_succ'] using h
    obtain ⟨h1, -⟩ := List.append_inj' h' rfl
    obtain ⟨r1, r2, r3⟩ := trail_eq hs hs' a b h1
    exact ⟨r1, r2, by omega⟩

theorem finPZero_app_path (P : Key) (n : Nat) (ps : List Nat) :
    finPZero (P ++ [.application n] ++ ps.map Segment.position) =
      finPZero P ++ .application n :: List.replicate ps.length (.position 0) := by
  rw [finPZero_append, finPZero_append, finPZero_positions]
  simp [finPZero, finPZ]

theorem finPZero_row_path (P : Key) (l k : Nat) :
    finPZero (P ++ [.label l, .position k]) =
      finPZero P ++ .label l :: List.replicate 1 (.position 0) := by
  rw [finPZero_append]
  simp [finPZero, finPZ]

theorem zero_not_mem_zeroToOne (k : Key) : Segment.position 0 ∉ zeroToOne k := by
  intro h
  obtain ⟨s, -, hs⟩ := List.mem_map.mp h
  by_cases h0 : s = .position 0
  · simp [h0] at hs
  · simp [h0] at hs

/-- **The sites of two paths with one skeleton, with every position `0` made `1`, are one.** -/
theorem site_zeroToOne_eq (c : Ctx) {x x' : Key} (hz : finPZero x = finPZero x') :
    c.evidence.site (zeroToOne x) = c.evidence.site (zeroToOne x') :=
  finP_site_eq c (by rw [Closure.finPZero_zeroToOne, Closure.finPZero_zeroToOne, hz])
    (iff_of_false (zero_not_mem_zeroToOne x) (zero_not_mem_zeroToOne x'))

/-! ## One definition per skeleton path -/

section Def

variable {L : Limits} {Src : Place → Value → Prop}

/-- The definition of a root of the world, at a path with the skeleton of that of a made instance at
the site of its path with every position `0` made `1`. -/
theorem root_def_of_ms (E : Env w A L) {R P : Key} {dd d : Nat} (hR : Ren.IsRoot w R dd)
    (hms : Ren.MS w.ctx.evidence d P) (hz : finPZero R = finPZero P) : dd = d := by
  have hs := isRoot_site E hR
  rw [site_zeroToOne_eq w.ctx hz] at hs
  exact hms _ (matches_zeroToOne P) dd hs

theorem app_ne_trail {P Q : Key} {n l : Nat} {a b : Nat} :
    finPZero P ++ Segment.application n :: List.replicate a (.position 0) ≠
      finPZero Q ++ .label l :: List.replicate b (.position 0) := by
  intro h
  have := (trail_eq (by simp) (by simp) a b h).2.1
  simp at this

/-- **Two made instances whose paths have one skeleton have one definition.** -/
theorem madeX_def (E : Env w A L) {i₁ : Instance} (h₁ : MadeX w A Src i₁) :
    ∀ {i₂ : Instance}, MadeX w A Src i₂ → finPZero i₁.path = finPZero i₂.path →
      i₁.definition = i₂.definition := by
  have hsc : Scoped w.ctx.prog A := E.scope
  induction h₁ with
  | root =>
    intro i₂ h₂ hp
    cases h₂ with
    | root => rfl
    | row => exact absurd (congrArg List.length hp) (by simp [finPZero, Instance.path])
    | rootRow hR =>
      obtain ⟨q, l, rfl⟩ := hR.shape
      exact absurd (congrArg List.length hp) (by simp [finPZero, Instance.path])
    | app => exact absurd (congrArg List.length hp) (by simp [finPZero, appInstW, Instance.path])
  | @row i₁ l₁ D₁ m₁ dd₁ k₁ hi₁ hRg₁ hD₁ hm₁ hT₁ ih =>
    intro i₂ h₂ hp
    change finPZero (i₁.path ++ [.label l₁, .position k₁]) = _ at hp
    rw [finPZero_row_path] at hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [finPZero, Instance.path])
    | @row i₂ l₂ D₂ m₂ dd₂ k₂ hi₂ hRg₂ hD₂ hm₂ hT₂ =>
      change _ = finPZero (i₂.path ++ [.label l₂, .position k₂]) at hp
      rw [finPZero_row_path] at hp
      obtain ⟨h1, h2, -⟩ := trail_eq (by simp) (by simp) 1 1 hp
      simp only [Segment.label.injEq] at h2
      subst h2
      have hd := ih hi₂ h1
      rw [hd, hD₂] at hD₁
      cases hD₁
      rw [hm₂] at hm₁
      cases hm₁
      change dd₁ = dd₂
      rcases hT₁ with h | h <;> rcases hT₂ with h' | h' <;> rw [h] at h' <;> simp_all
    | @rootRow R₂ d₂ hR₂ =>
      have hms : Ren.MS w.ctx.evidence dd₁ (i₁.path ++ [.label l₁, .position k₁]) :=
        madeX_ms E (.row (k := k₁) hi₁ hRg₁ hD₁ hm₁ hT₁)
      have hz : finPZero R₂ = finPZero (i₁.path ++ [.label l₁, .position k₁]) := by
        rw [finPZero_row_path]; exact hp.symm
      exact (root_def_of_ms E hR₂ hms hz).symm
    | @app Φ f n args _ _ _ _ =>
      change _ = finPZero (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position)
        at hp
      rw [finPZero_app_path] at hp
      exact absurd hp.symm app_ne_trail
  | @rootRow R₁ d₁ hR₁ =>
    intro i₂ h₂ hp
    obtain ⟨q, l, hq⟩ := hR₁.shape
    have hp' : finPZero R₁ = finPZero i₂.path := hp
    cases h₂ with
    | root =>
      rw [hq] at hp'
      exact absurd (congrArg List.length hp') (by simp [finPZero, Instance.path])
    | @row i₂ l₂ D₂ m₂ dd₂ k₂ hi₂ hRg₂ hD₂ hm₂ hT₂ =>
      exact root_def_of_ms E hR₁ (madeX_ms E (.row (k := k₂) hi₂ hRg₂ hD₂ hm₂ hT₂)) hp'
    | @rootRow R₂ d₂ hR₂ =>
      exact root_def_of_ms E hR₁ (madeX_ms (Src := Src) E (.rootRow hR₂)) hp'
    | @app Φ f n args hg hI hRg hi =>
      exact root_def_of_ms E hR₁ (madeX_ms E (.app hg hI hRg hi)) hp'
  | @app Φ₁ f₁ n₁ args₁ hg₁ hI₁ hRg₁ hi₁ ih =>
    intro i₂ h₂ hp
    change finPZero (Φ₁.instance.path ++ [.application n₁] ++ Φ₁.positions.map Segment.position) = _
      at hp
    rw [finPZero_app_path] at hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [finPZero, Instance.path])
    | @row i₂ l₂ D₂ m₂ dd₂ k₂ hi₂ hRg₂ hD₂ hm₂ hT₂ =>
      change _ = finPZero (i₂.path ++ [.label l₂, .position k₂]) at hp
      rw [finPZero_row_path] at hp
      exact absurd hp app_ne_trail
    | @rootRow R₂ d₂ hR₂ =>
      obtain ⟨q, l, hq⟩ := hR₂.shape
      change _ = finPZero R₂ at hp
      rw [hq, finPZero_row_path] at hp
      exact absurd hp app_ne_trail
    | @app Φ₂ f₂ n₂ args₂ hg₂ hI₂ hRg₂ hi₂ =>
      change _ = finPZero (Φ₂.instance.path ++ [.application n₂] ++ Φ₂.positions.map Segment.position)
        at hp
      rw [finPZero_app_path] at hp
      obtain ⟨h1, h2, -⟩ := trail_eq (by simp) (by simp) _ _ hp
      simp only [Segment.application.injEq] at h2
      subst h2
      have hd := ih hi₂ h1
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hg₁
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply hg₂
      rw [hd] at ho₁
      exact (apply_key_unique hsc ho₁ ho₂).2.2.1

end Def

end OutcomeSib

end Lemma.Ir
