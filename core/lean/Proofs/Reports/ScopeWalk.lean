module

public import Proofs.Reports.ScopeOf

/-! The canonical walks of the reports (package Q6): `Program.TypeStep` and `Program.RankStep` choose
the scope of a body by the least element type of the operand (`Typed.LeastElem`). The failure at the
end of such a walk is a failure in the scope of every element type (`ranked_canon_genuine`), the
existence of an innermost failure is as for any walk (`exists_failsAt`), and what an innermost failure
at a node with a body is (`Ranked.canon_innermost_body`). -/

@[expose] public section

namespace Lemma.Ir

open Classical
open Lemma.Ir.Typing

namespace Scoped

/-! ## (i) A root failure has an innermost failure -/

/-- A relation that fails at a node fails innermost at the end of a walk, when every step shrinks a
measure of the node. -/
theorem exists_failsAt {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (μ : N → Nat) (hμ : ∀ c n i c' n', step c n i c' n' → μ n' < μ n) (c : C) (n : N)
    (h : ¬ R c n) : ∃ path, Walk.FailsAt step R c n path := by
  suffices key : ∀ k (c : C) (n : N), μ n = k → ¬ R c n → ∃ path, Walk.FailsAt step R c n path from
    key _ c n rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c n hk h
  by_cases hall : ∀ i c' n', step c n i c' n' → R c' n'
  · exact ⟨[], h, c, n, ⟨rfl, rfl⟩, h, hall⟩
  · push Not at hall
    obtain ⟨i, c', n', hs, hn⟩ := hall
    obtain ⟨p, _, c'', n'', hw, hi⟩ := ih (μ n') (hk ▸ hμ _ _ _ _ _ hs) c' n' rfl hn
    exact ⟨i :: p, h, c'', n'', ⟨c', n', hs, hw⟩, hi⟩

theorem sizeOf_part {e p : Expr} {i : Nat} (h : e.parts[i]? = some p) : sizeOf p < sizeOf e :=
  parts_sizeOf_lt (List.mem_of_getElem? h)

/-- Q-d (i), the typing: a root with no type has an innermost failure on the canonical walk. -/
theorem typed_exists_failsAt (P : Program) (Γ : Scope) (e : Expr) (h : ¬ Typed.Has P Γ e) :
    ∃ path, Walk.FailsAt P.TypeStep (fun Γ x => Typed.Has P Γ x) Γ e path :=
  exists_failsAt P.TypeStep (fun Γ x => Typed.Has P Γ x) (fun x => sizeOf x)
    (fun _ _ _ _ _ hs => sizeOf_part hs.1) Γ e h

/-- Q-d (i), the ranking: a root that is no ranking has an innermost failure on the canonical walk. -/
theorem ranked_exists_failsAt (P : Program) (A : Annotations) (c : Scope × List (Nat × Nat))
    (n : Expr × Ann) (h : ¬ Ranked P A c.1 c.2 n.1 n.2) :
    ∃ path, Walk.FailsAt P.RankStep (fun c n => Ranked P A c.1 c.2 n.1 n.2) c n path :=
  exists_failsAt P.RankStep (fun c n => Ranked P A c.1 c.2 n.1 n.2) (fun n => sizeOf n.1)
    (fun _ _ _ _ _ hs => sizeOf_part hs.1) c n h

/-! ## (iii) The canonical failure is a failure in every scope -/

theorem bodyOp_parts {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

/-- One step of the canonical walk and one step of the walk of `RankStep`, from nodes of one
expression with scopes of the canonical one below: they reach one part, the scopes stay below, the
ranks of the operands are the same, and the scope of the walk of `RankStep` stays well formed. -/
theorem rankStep_below {P : Program} {c c' : Scope × List (Nat × Nat)} {n : Expr × Ann} {i : Nat}
    {c1 c2 : Scope × List (Nat × Nat)} {n1 n2 : Expr × Ann}
    (hle : ScopeLe c.1 c'.1) (hops : c.2 = c'.2) (hΓ : Scope.WF P c'.1) (hΓc : Scope.WF P c.1)
    (s1 : P.RankStep c n i c1 n1) (s2 : P.RankStep c' n i c2 n2) :
    n1 = n2 ∧ ScopeLe c1.1 c2.1 ∧ c1.2 = c2.2 ∧ Scope.WF P c2.1 ∧ Scope.WF P c1.1 := by
  obtain ⟨p1, a1, m1⟩ := s1
  obtain ⟨p2, a2, m2⟩ := s2
  refine ⟨Prod.ext (Option.some.inj (p1.symm.trans p2)) (Option.some.inj (a1.symm.trans a2)), ?_⟩
  rcases hb : n.1.bodyOp? with _ | ⟨l, b⟩
  · simp only [hb] at m1 m2
    subst m1 m2
    exact ⟨hle, hops, hΓ, hΓc⟩
  · simp only [hb] at m1 m2
    by_cases hi : i = 1
    · simp only [hi, ite_true] at m1 m2
      obtain ⟨E, al, hal, hE, hc1, hc1'⟩ := m1
      obtain ⟨E', al', hal', hT, hc2, hc2'⟩ := m2
      rw [hal] at hal'
      cases hal'
      have hsub := hE.2 E' (Typed.narrow hT.1 c.1 hle hΓ)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc1, hc2]; exact scopeLe_push hle hsub
      · rw [hc1', hc2', hops]
      · rw [hc2]; exact scopeWF_push hΓ (Typed.wf hT.1 hΓ)
      · rw [hc1]; exact scopeWF_push hΓc (Typed.wf hE.1 hΓc)
    · simp only [hi, ite_false] at m1 m2
      subst m1 m2
      exact ⟨hle, hops, hΓ, hΓc⟩

/-- The same along a walk of one path. -/
theorem rank_walk_below {P : Program} :
    ∀ (ns : List Nat) (c c' : Scope × List (Nat × Nat)) (n : Expr × Ann)
      (cc co : Scope × List (Nat × Nat)) (nn no : Expr × Ann),
      Walk P.RankStep ns c n cc nn → Walk P.RankStep ns c' n co no →
      ScopeLe c.1 c'.1 → c.2 = c'.2 → Scope.WF P c'.1 → Scope.WF P c.1 →
      nn = no ∧ ScopeLe cc.1 co.1 ∧ cc.2 = co.2 ∧ Scope.WF P co.1 ∧ Scope.WF P cc.1 := by
  intro ns
  induction ns with
  | nil =>
    intro c c' n cc co nn no w1 w2 hle hops hΓ hΓc
    obtain ⟨rfl, rfl⟩ := w1
    obtain ⟨rfl, rfl⟩ := w2
    exact ⟨rfl, hle, hops, hΓ, hΓc⟩
  | cons i ns ih =>
    intro c c' n cc co nn no w1 w2 hle hops hΓ hΓc
    obtain ⟨c1, n1, s1, w1⟩ := w1
    obtain ⟨c2, n2, s2, w2⟩ := w2
    obtain ⟨hn, hle', hops', hΓ', hΓc'⟩ := rankStep_below hle hops hΓ hΓc s1 s2
    subst hn
    exact ih c1 c2 n1 cc co nn no w1 w2 hle' hops' hΓ' hΓc'

/-- Q-d (iii), the ranking. The ranking that holds at the end of a walk of `RankStep` holds at the end
of the canonical walk of the same path: a failure at the end of the canonical walk is a failure at
the end of the walk of that path with every choice of the element types. -/
theorem ranked_canon_genuine {P : Program} {A : Annotations} {Γ : Scope}
    {ops : List (Nat × Nat)} {n : Expr × Ann} {ns : List Nat}
    {cc co : Scope × List (Nat × Nat)} {nn no : Expr × Ann} (hΓ : Scope.WF P Γ)
    (w1 : Walk P.RankStep ns (Γ, ops) n cc nn) (w2 : Walk P.RankStep ns (Γ, ops) n co no)
    (hR : Ranked P A co.1 co.2 no.1 no.2) : Ranked P A cc.1 cc.2 nn.1 nn.2 := by
  obtain ⟨hn, hle, hops, hΓ', hΓc⟩ := rank_walk_below ns _ _ n cc co nn no w1 w2
    (scopeLe_refl Γ) rfl hΓ hΓ
  subst hn
  rw [hops]
  exact Ranked.narrow hR cc.1 hle hΓ' hΓc

theorem typeStep_below {P : Program} {Γ Γ' : Scope} {e : Expr} {i : Nat} {Γ1 Γ2 : Scope}
    {p1 p2 : Expr} (hle : ScopeLe Γ Γ') (hΓ : Scope.WF P Γ')
    (s1 : P.TypeStep Γ e i Γ1 p1) (s2 : P.TypeStep Γ' e i Γ2 p2) :
    p1 = p2 ∧ ScopeLe Γ1 Γ2 ∧ Scope.WF P Γ2 := by
  obtain ⟨p1', m1⟩ := s1
  obtain ⟨p2', m2⟩ := s2
  refine ⟨Option.some.inj (p1'.symm.trans p2'), ?_⟩
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · simp only [hb] at m1 m2
    subst m1 m2
    exact ⟨hle, hΓ⟩
  · simp only [hb] at m1 m2
    by_cases hi : i = 1
    · simp only [hi, ite_true] at m1 m2
      obtain ⟨E, hE, hc1⟩ := m1
      obtain ⟨E', hT, hc2⟩ := m2
      have hsub := hE.2 E' (Typed.narrow hT.1 Γ hle hΓ)
      subst hc1 hc2
      exact ⟨scopeLe_push hle hsub, scopeWF_push hΓ (Typed.wf hT.1 hΓ)⟩
    · simp only [hi, ite_false] at m1 m2
      subst m1 m2
      exact ⟨hle, hΓ⟩

theorem type_walk_below {P : Program} :
    ∀ (ns : List Nat) (Γ Γ' : Scope) (e : Expr) (Γc Γo : Scope) (xc xo : Expr),
      Walk P.TypeStep ns Γ e Γc xc → Walk P.TypeStep ns Γ' e Γo xo →
      ScopeLe Γ Γ' → Scope.WF P Γ' → xc = xo ∧ ScopeLe Γc Γo ∧ Scope.WF P Γo := by
  intro ns
  induction ns with
  | nil =>
    intro Γ Γ' e Γc Γo xc xo w1 w2 hle hΓ
    obtain ⟨rfl, rfl⟩ := w1
    obtain ⟨rfl, rfl⟩ := w2
    exact ⟨rfl, hle, hΓ⟩
  | cons i ns ih =>
    intro Γ Γ' e Γc Γo xc xo w1 w2 hle hΓ
    obtain ⟨Γ1, p1, s1, w1⟩ := w1
    obtain ⟨Γ2, p2, s2, w2⟩ := w2
    obtain ⟨hn, hle', hΓ'⟩ := typeStep_below hle hΓ s1 s2
    subst hn
    exact ih Γ1 Γ2 p1 Γc Γo xc xo w1 w2 hle' hΓ'

/-- Q-d (iii), the typing. An expression that has a type at the end of a walk of `TypeStep` has one at
the end of the canonical walk of the same path. -/
theorem typed_canon_genuine {P : Program} {Γ : Scope} {e : Expr} {ns : List Nat}
    {Γc Γo : Scope} {xc xo : Expr} (hΓ : Scope.WF P Γ)
    (w1 : Walk P.TypeStep ns Γ e Γc xc) (w2 : Walk P.TypeStep ns Γ e Γo xo)
    (h : Typed.Has P Γo xo) : Typed.Has P Γc xc := by
  obtain ⟨hn, hle, hΓ'⟩ := type_walk_below ns Γ Γ e Γc Γo xc xo w1 w2 (scopeLe_refl Γ) hΓ
  subst hn
  obtain ⟨T, hT⟩ := h
  exact ⟨T, Typed.narrow hT Γc hle hΓ'⟩

/-- The canonical walk of the ranking from a well formed scope stays in well formed scopes. -/
theorem rank_walk_wf {P : Program} :
    ∀ (ns : List Nat) (c : Scope × List (Nat × Nat)) (n : Expr × Ann)
      (cc : Scope × List (Nat × Nat)) (nn : Expr × Ann),
      Walk P.RankStep ns c n cc nn → Scope.WF P c.1 → Scope.WF P cc.1 := by
  intro ns
  induction ns with
  | nil =>
    intro c n cc nn w hΓ
    obtain ⟨rfl, rfl⟩ := w
    exact hΓ
  | cons i ns ih =>
    intro c n cc nn w hΓ
    obtain ⟨c1, n1, ⟨_, _, hm⟩, w⟩ := w
    refine ih c1 n1 cc nn w ?_
    rcases hb : n.1.bodyOp? with _ | ⟨l, b⟩
    · simp only [hb] at hm
      subst hm
      exact hΓ
    · simp only [hb] at hm
      by_cases hi : i = 1
      · simp only [hi, ite_true] at hm
        obtain ⟨E, al, _, hE, hc1, _⟩ := hm
        rw [hc1]
        exact scopeWF_push hΓ (Typed.wf hE.1 hΓ)
      · simp only [hi, ite_false] at hm
        subst hm
        exact hΓ

/-- The canonical walk of the typing from a well formed scope stays in well formed scopes. -/
theorem type_walk_wf {P : Program} :
    ∀ (ns : List Nat) (Γ : Scope) (e : Expr) (Γc : Scope) (xc : Expr),
      Walk P.TypeStep ns Γ e Γc xc → Scope.WF P Γ → Scope.WF P Γc := by
  intro ns
  induction ns with
  | nil =>
    intro Γ e Γc xc w hΓ
    obtain ⟨rfl, rfl⟩ := w
    exact hΓ
  | cons i ns ih =>
    intro Γ e Γc xc w hΓ
    obtain ⟨Γ1, p1, ⟨_, hm⟩, w⟩ := w
    refine ih Γ1 p1 Γc xc w ?_
    rcases hb : e.bodyOp? with _ | ⟨l, b⟩
    · simp only [hb] at hm
      subst hm
      exact hΓ
    · simp only [hb] at hm
      by_cases hi : i = 1
      · simp only [hi, ite_true] at hm
        obtain ⟨E, hE, hc1⟩ := hm
        rw [hc1]
        exact scopeWF_push hΓ (Typed.wf hE.1 hΓ)
      · simp only [hi, ite_false] at hm
        subst hm
        exact hΓ

/-! ## What an innermost canonical failure at a node with a body is -/

/-- At an innermost failure of the canonical walk of the ranking at a node with a body, either the
evidence is not of the shape of the rule (two parts, each below the node), or the operand has no
element type with a typed body: the third disjunct of `Ranked.Unsupported`. -/
theorem Ranked.canon_innermost_body {P : Program} {A : Annotations}
    {c : Scope × List (Nat × Nat)} {n : Expr × Ann} {l b : Expr} (hΓ : Scope.WF P c.1)
    (hI : Walk.Innermost P.RankStep (fun c n => Ranked P A c.1 c.2 n.1 n.2) c n)
    (hb : n.1.bodyOp? = some (l, b)) :
    ¬ (∃ al ab, n.2.parts = [al, ab] ∧ Ann.Below al n.2 ∧ Ann.Below ab n.2) ∨
      ¬ ∃ E T₀, Typed P c.1 l (.list E) ∧ Typed P (c.1.push (.elem E)) b T₀ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨al, ab, hp, hbl, hbb⟩, E, T₀, hl, hty⟩ := hcon
  obtain ⟨_, E0, _, _, h0⟩ := Typed.exists_leastElem hΓ hl
  have hparts := bodyOp_parts hb
  have s0 : P.RankStep c n 0 c (l, al) := by
    refine ⟨by simp [hparts], by simp [hp], ?_⟩
    simp [hb]
  have s1 : P.RankStep c n 1 (c.1.push (.elem E0), (al.rank, al.layer) :: c.2) (b, ab) := by
    refine ⟨by simp [hparts], by simp [hp], ?_⟩
    simp [hb]
    exact ⟨E0, al, by simp [hp], h0, rfl, rfl, rfl⟩
  have r0 := hI.2 0 c (l, al) s0
  have r1 := hI.2 1 _ (b, ab) s1
  apply hI.1
  refine (Ranked.body_canonical_iff hΓ hb h0).mpr ⟨al, ab, hp, hbl, hbb, r0, ?_, r1⟩
  exact (Typed.canonical_has_iff hΓ h0).mp ⟨E, T₀, hl, hty⟩

/-! ## The lengths: the walk is deterministic -/

/-- Each step of `Expr.LongStep` is a function of the node, the context and the index. -/
theorem longStep_det {c : Nat × Bool × List Nat} {n : Expr × Ann} {i : Nat}
    {c1 c2 : Nat × Bool × List Nat} {n1 n2 : Expr × Ann}
    (s1 : Expr.LongStep c n i c1 n1) (s2 : Expr.LongStep c n i c2 n2) : c1 = c2 ∧ n1 = n2 := by
  obtain ⟨p1, a1, f1, g1, h1⟩ := s1
  obtain ⟨p2, a2, f2, g2, h2⟩ := s2
  exact ⟨Prod.ext (f1.trans f2.symm) (Prod.ext (g1.trans g2.symm) (h1.trans h2.symm)),
    Prod.ext (Option.some.inj (p1.symm.trans p2)) (Option.some.inj (a1.symm.trans a2))⟩

/-- A walk of a path of `Expr.LongStep` ends at one node and one context. -/
theorem longWalk_det :
    ∀ (ns : List Nat) (c : Nat × Bool × List Nat) (n : Expr × Ann)
      (c1 c2 : Nat × Bool × List Nat) (n1 n2 : Expr × Ann),
      Walk Expr.LongStep ns c n c1 n1 → Walk Expr.LongStep ns c n c2 n2 → c1 = c2 ∧ n1 = n2 := by
  intro ns
  induction ns with
  | nil =>
    intro c n c1 c2 n1 n2 w1 w2
    obtain ⟨rfl, rfl⟩ := w1
    obtain ⟨rfl, rfl⟩ := w2
    exact ⟨rfl, rfl⟩
  | cons i ns ih =>
    intro c n c1 c2 n1 n2 w1 w2
    obtain ⟨d1, m1, s1, w1⟩ := w1
    obtain ⟨d2, m2, s2, w2⟩ := w2
    obtain ⟨hd, hm⟩ := longStep_det s1 s2
    subst hd hm
    exact ih d1 m1 c1 c2 n1 n2 w1 w2

end Scoped

end Lemma.Ir
