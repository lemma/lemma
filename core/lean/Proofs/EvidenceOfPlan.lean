module
public import Specification.Ir.Theorems

/-! The evidence of a plan is right (`Site`): a path has at most one site, so the sites of
`Evidence.ofPlan` are the sites of the program; and the application with a name in a planned
definition is unique, so the applications of `Evidence.ofPlan` are those of the program. Both
follow from the definitions and the plan; nothing is given with a context. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Sites -/

/-- A site depends on the evidence only through its applications. -/
theorem Site.congr {P : Program} {ev ev' : Evidence} (hev : ev.application = ev'.application)
    {k : Key} {d : Nat} (h : Site P ev k d) : Site P ev' k d := by
  induction h with
  | root => exact .root
  | app _ ha ih => exact .app ih (by rw [← hev]; exact ha)
  | row _ hD hm hg ht hj ih => exact .row ih hD hm hg ht hj

/-- A path has at most one site. -/
theorem Site.unique {P : Program} {ev : Evidence} {k : Key} {d d' : Nat} (h1 : Site P ev k d)
    (h2 : Site P ev k d') : d = d' := by
  induction h1 generalizing d' with
  | root =>
    generalize hq : ([] : Key) = q at h2
    cases h2 with
    | root => rfl
    | app _ _ => simp at hq
    | row _ _ _ _ _ _ => simp at hq
  | @app p d0 n f args hp ha ih =>
    generalize hq : p ++ [.application n] = q at h2
    cases h2 with
    | root => simp at hq
    | @app p' d1 n' f' args' hp' ha' =>
      have e1 := List.append_inj' hq (by simp)
      obtain ⟨rfl, hn⟩ := e1
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at hn
      subst hn
      have := ih hp'
      subst this
      obtain ⟨l, hl⟩ := ha
      obtain ⟨l', hl'⟩ := ha'
      rw [hl] at hl'
      simp only [Option.some.injEq, Prod.mk.injEq, Expr.apply.injEq] at hl'
      exact hl'.2.1
    | row _ _ _ _ _ _ =>
      have h2 := congrArg List.getLast? hq
      simp at h2
  | @row p d0 l f j D m hp hD hm hg ht hj ih =>
    generalize hq : p ++ [.label l, .position j] = q at h2
    cases h2 with
    | root => simp at hq
    | app _ _ =>
      have h2 := congrArg List.getLast? hq
      simp at h2
    | @row p' d1 l' f' j' D' m' hp' hD' hm' hg' ht' hj' =>
      have e1 := List.append_inj' hq (by simp)
      obtain ⟨rfl, hn⟩ := e1
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at hn
      obtain ⟨rfl, rfl⟩ := hn
      have := ih hp'
      subst this
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hm] at hm'
      obtain rfl := Option.some.inj hm'
      rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> rw [ht] at ht' <;>
        simp at ht' <;> exact ht'

/-- The sites of the evidence of a plan are the sites of the program. -/
theorem Evidence.ofPlan_sitesRight (P : Program) (A : Annotations) :
    (Evidence.ofPlan P A).SitesRight P := by
  have happ : (Evidence.ofPlan P A).application = (Evidence.beforeSites P A).application := rfl
  intro k d
  constructor
  · intro h
    have hex : ∃ d0, Site P (Evidence.beforeSites P A) k d0 := by
      by_contra hn
      simp [Evidence.ofPlan, hn] at h
    have h' : Classical.choose hex = d := by
      simp only [Evidence.ofPlan, hex, ↓reduceDIte, Option.some.injEq] at h
      exact h
    rw [← h']
    exact (Classical.choose_spec hex).congr happ.symm
  · intro h
    have h0 : Site P (Evidence.beforeSites P A) k d := h.congr happ
    have hex : ∃ d0, Site P (Evidence.beforeSites P A) k d0 := ⟨d, h0⟩
    simp only [Evidence.ofPlan, hex, ↓reduceDIte, Option.some.injEq]
    exact (Classical.choose_spec hex).unique h0

/-! ## Applications -/

theorem nodup_filterMap_inj {α β : Type} {g : α → Option β} :
    ∀ {l : List α}, (l.filterMap g).Nodup → ∀ a ∈ l, ∀ b ∈ l, ∀ c, g a = some c → g b = some c →
      a = b
  | [], _, a, ha, _, _, _, _, _ => by simp at ha
  | z :: l, hn, a, ha, b, hb, c, hga, hgb => by
    rcases hz : g z with _ | w
    · rw [List.filterMap_cons_none hz] at hn
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | h
        · rw [hz] at hga; simp at hga
        · exact h
      have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with rfl | h
        · rw [hz] at hgb; simp at hgb
        · exact h
      exact nodup_filterMap_inj hn a ha' b hb' c hga hgb
    · rw [List.filterMap_cons_some hz] at hn
      have hnot : w ∉ l.filterMap g := (List.nodup_cons.mp hn).1
      have hl := (List.nodup_cons.mp hn).2
      have key : ∀ x ∈ l, g x = some c → c = w → False := by
        intro x hx hgx hcw
        apply hnot
        rw [List.mem_filterMap]
        exact ⟨x, hx, by rw [hgx, hcw]⟩
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · rw [hz] at hga
        obtain rfl := (Option.some.inj hga)
        exact (key b hb' hgb rfl).elim
      · rw [hz] at hgb
        obtain rfl := (Option.some.inj hgb)
        exact (key a ha' hga rfl).elim
      · exact nodup_filterMap_inj hl a ha' b hb' c hga hgb

/-- Two elements of the lists of a list of lists that a function maps to the same value, when the
mapped lists put together have no repetition, are the same elements of the same list. -/
theorem nodup_filterMap_flatMap {α β γ : Type} {h : α → List β} {g : β → Option γ} :
    ∀ {L : List α}, ((L.flatMap h).filterMap g).Nodup → ∀ x ∈ L, ∀ y ∈ L, ∀ a ∈ h x, ∀ b ∈ h y,
      ∀ c, g a = some c → g b = some c → x = y ∧ a = b
  | [], _, x, hx, _, _, _, _, _, _, _, _, _ => by simp at hx
  | z :: L, hn, x, hx, y, hy, a, ha, b, hb, c, hga, hgb => by
    rw [List.flatMap_cons, List.filterMap_append, List.nodup_append] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    have hmem : ∀ (u : α) (v : β), v ∈ h u → g v = some c → u = z → c ∈ (h z).filterMap g := by
      intro u v hv hgv hu
      subst hu
      exact List.mem_filterMap.mpr ⟨v, hv, hgv⟩
    have hmem' : ∀ (u : α) (v : β), v ∈ h u → g v = some c → u ∈ L →
        c ∈ (L.flatMap h).filterMap g := by
      intro u v hv hgv hu
      exact List.mem_filterMap.mpr ⟨v, List.mem_flatMap.mpr ⟨u, hu, hv⟩, hgv⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨rfl, nodup_filterMap_inj h1 a ha b hb c hga hgb⟩
    · exact (h3 c (hmem _ a ha hga rfl) c (hmem' y b hb hgb hy') rfl).elim
    · exact (h3 c (hmem _ b hb hgb rfl) c (hmem' x a ha hga hx') rfl).elim
    · exact nodup_filterMap_flatMap h2 x hx' y hy' a ha b hb c hga hgb

/-- Two applications with one name in a definition of a planned program are the same (the names of
the applications in a definition are distinct, `Scoped`). -/
theorem Program.ApplicationAt.unique {P : Program} {A : Annotations}
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup)
    {d n : Nat} {l l' : Option Nat} {e e' : Expr} (h1 : P.ApplicationAt A d n l e)
    (h2 : P.ApplicationAt A d n l' e') : l = l' ∧ e = e' := by
  obtain ⟨D, hD, r, hr, hl, o, ho, -, hoe, f, args, he⟩ := h1
  obtain ⟨D', hD', r', hr', hl', o', ho', -, hoe', f', args', he'⟩ := h2
  rw [hD] at hD'
  obtain rfl := Option.some.inj hD'
  have hnd := hn d D hD
  have hocc : D.occs A d 0 = (D.rootsOf A d).flatMap (fun q => Expr.occ 0 q.2.2 q.2.1) := by
    simp [Definition.occs, Definition.roots, List.flatMap_map]
  have hnames : D.names A d = ((D.rootsOf A d).flatMap
      (fun q => Expr.occ 0 q.2.2 q.2.1)).filterMap fun o =>
        match o.1 with
        | .apply _ n _ => some n
        | _ => none := by
    simp only [Definition.names, hocc]
    rfl
  rw [hnames] at hnd
  have hg : ∀ (o : Expr × Nat × Bool × Ann) (f : Nat) (args : List (Nat × Expr)),
      o.1 = .apply f n args →
      (match o.1 with
        | .apply _ n _ => some n
        | _ => none) = some n := by
    intro o f args h
    rw [h]
  obtain ⟨hrr, hoo⟩ := nodup_filterMap_flatMap hnd r hr r' hr' o ho o' ho' n
    (hg o f args (by rw [hoe, he])) (hg o' f' args' (by rw [hoe', he']))
  refine ⟨by rw [← hl, ← hl', hrr], ?_⟩
  rw [← hoe, ← hoe', hoo]

/-- The applications of the evidence of a plan are those of the program, in a planned program
(`Evidence.ofPlan`). -/
theorem Evidence.ofPlan_application {P : Program} {A : Annotations}
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup)
    (d n : Nat) (l : Option Nat) (e : Expr) :
    (Evidence.ofPlan P A).application d n = some (l, e) ↔ P.ApplicationAt A d n l e := by
  change P.application A d n = some (l, e) ↔ _
  unfold Program.application
  constructor
  · intro h
    by_cases hex : ∃ x : Option Nat × Expr, P.ApplicationAt A d n x.1 x.2
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
      have hs := Classical.choose_spec hex
      rw [h] at hs
      exact hs
    · simp only [hex, ↓reduceDIte] at h
      exact absurd h (by simp)
  · intro h
    have hex : ∃ x : Option Nat × Expr, P.ApplicationAt A d n x.1 x.2 := ⟨(l, e), h⟩
    have := Program.ApplicationAt.unique hn (Classical.choose_spec hex) h
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact Prod.ext this.1 this.2

/-- The evidence of a plan agrees with the annotations (`Evidence.Agrees`): the ranks are those of the annotations
and the application of a name is that of the program. -/
theorem Evidence.ofPlan_agrees {P : Program} {A : Annotations} (hs : Scoped P A) :
    (Evidence.ofPlan P A).Agrees P A :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, Evidence.ofPlan_application hs.1⟩

/-! ## The setup -/

/-- The evidence of the plan of a context agrees with its annotations. -/
theorem Setup.agrees {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    c.evidence.Agrees c.prog A := by
  have h := hS.ann
  unfold Ctx.evidence
  rw [h]
  exact Evidence.ofPlan_agrees hS.planned.haccepted.hscope

/-- The sites of the evidence of the plan of a context are the sites of its program. -/
theorem Ctx.sitesRight (c : Ctx) : c.evidence.SitesRight c.prog :=
  Evidence.ofPlan_sitesRight c.prog c.ann

end Lemma.Ir
