module
public import Proofs.QueryDemandCanon
public import Proofs.ApplicationFirst
public import Proofs.EvidenceOfPlan
public import Proofs.Plan.Pl2Occ
public import Proofs.Query.RustWorldGlobalApp

/-! Part C9d of goal 5: the facts of the program that the global walk uses, derived from the
program's invariants rather than taken as premises: a site is of a definition (`site_def`, from
`WellTyped`: the root and the row definitions of member types are definitions, and from `Scoped`:
an applied definition is one), the labels of members and the names of applications are below
`nameLimit` (from `Program.Named` of `Representable`), and the members of every definition are at
most `memMax` (a program quantity). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand

/-- The most members of a definition of the program. -/
def memMax (P : Program) : Nat := (P.definitions.map fun D => D.members.length).foldr max 0

theorem le_foldr_max {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

/-- **Every definition has at most `memMax` members** (`hMM` of the walk). -/
theorem members_le_memMax (P : Program) {dd : Nat} {D : Definition}
    (hD : P.definitions[dd]? = some D) : D.members.length ≤ memMax P :=
  le_foldr_max (List.mem_map.mpr ⟨D, List.mem_of_getElem? hD, rfl⟩)

/-- **The labels of the members of a definition are below `nameLimit`** (`hnl` of the walk, from
`Program.Named`). -/
theorem label_lt_of_repr {P : Program} (hr : P.Representable) {dd : Nat} {D : Definition}
    (hD : P.definitions[dd]? = some D) : ∀ mm ∈ D.members, mm.label < nameLimit :=
  fun mm hm => (hr.2.1.2.2.1 D (List.mem_of_getElem? hD)).1 mm hm |>.1

/-- An application of the evidence of a plan is an occurrence of a root of its definition. -/
theorem app_occ {P : Program} {A : Annotations} (hsh : Shaped P A) {d n : Nat} {l : Option Nat}
    {e : Expr} (h : P.application A d n = some (l, e)) :
    ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d,
      ∃ o ∈ Expr.occ 0 r.2.2 r.2.1, o.1 = e ∧ ∃ f args, e = .apply f n args := by
  have hx : (l, e) ∈ P.applicationsAt A d n := List.mem_of_mem_head? h
  obtain ⟨D, hD, r, hr, -, o, ho, -, he, f, args, hf⟩ :=
    (Program.mem_applicationsAt hsh (x := (l, e))).mp hx
  exact ⟨D, hD, r, hr, o, ho, he, f, args, hf⟩

/-- A root expression of a definition is an expression of the program. -/
theorem hasExpr_root {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (hD : P.definitions[d]? = some D) {r : Option Nat × Expr × Ann} (hr : r ∈ D.rootsOf A d)
    {e : Expr} (hs : e.Sub r.2.1) : P.HasExpr e := by
  refine ⟨D, List.mem_of_getElem? hD, ?_⟩
  unfold Definition.rootsOf at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact Or.inl ⟨m, hm, hs⟩
  · obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    exact Or.inr ⟨t, ht, row, hrow, Or.inl hs⟩

/-- **The definition an application applies is a definition of the program** (from `Scoped`). -/
theorem app_target_lt {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    {d n f : Nat} {l : Option Nat} {args : List (Nat × Expr)}
    (h : P.application A d n = some (l, .apply f n args)) : f < P.definitions.length := by
  obtain ⟨D, hD, r, hr, o, ho, he, f', args', hf⟩ := app_occ hsh h
  simp only [Expr.apply.injEq] at hf
  obtain ⟨rfl, -, rfl⟩ := hf
  have hmem : (d, f, args, o.2.2.1, o.2.2.2) ∈ P.applications A := by
    unfold Program.applications Definition.occs
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
    refine ⟨(D, d), hD, o, ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, ho⟩, ?_⟩
    simp only [he]
  exact hsc.2.1 _ hmem

/-- **The name of an application is below `nameLimit`** (from `Program.Named`). -/
theorem app_name_lt {P : Program} {A : Annotations} (hsh : Shaped P A) (hrep : P.Representable)
    {d n f : Nat} {l : Option Nat} {args : List (Nat × Expr)}
    (h : P.application A d n = some (l, .apply f n args)) : n < nameLimit := by
  obtain ⟨D, hD, r, hr, o, ho, he, -, -, -⟩ := app_occ hsh h
  have hsub : o.1.Sub r.2.1 := Lemma.Link.occ_sub 0 r.2.2 r.2.1 o ho
  have hN := hrep.2.1.2.2.2 _ (hasExpr_root hD hr hsub)
  rw [he] at hN
  exact hN.2.1

/-- **A site of the evidence of a plan is of a definition** (`hdefs` of the walk): the root is one
(`WellTyped`), an applied definition is one (`Scoped`), and the definition of the rows of a member
is one (`Ty.WF` of its type, `WellTyped`). -/
theorem site_def {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    (hty : WellTyped P A) {q : Key} {dd : Nat}
    (h : (Evidence.ofPlan P A).site q = some dd) : ∃ D, P.definitions[dd]? = some D := by
  have hS : Site P (Evidence.ofPlan P A) q dd := (Evidence.ofPlan_sitesRight P A q dd).mp h
  suffices hlt : dd < P.definitions.length from ⟨_, List.getElem?_eq_getElem hlt⟩
  cases hS with
  | root => exact hty.1
  | app _ ha =>
    obtain ⟨l, hl⟩ := ha
    exact app_target_lt hsh hsc hl
  | @row p d0 l f j D m _ hD hm _ ht _ =>
    have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
    have hok := (hty.2.2 d0 D hD).2.1 m hmem
    have hwf := hok.1
    rcases ht with ht | ht
    · rw [ht] at hwf
      exact hwf.2 _ (Finset.mem_singleton_self _)
    · rw [ht] at hwf
      exact hwf.2

/-- `site_def` in a world of the model. -/
theorem site_def_w {w : World} {A : Annotations} {L : Limits} (E : Env w A L)
    (hty : WellTyped w.ctx.prog w.ctx.ann) {q : Key} {dd : Nat}
    (h : w.ctx.evidence.site q = some dd) : ∃ D, w.ctx.prog.definitions[dd]? = some D :=
  site_def (E.ann ▸ E.shaped) (E.ann ▸ E.scope) hty h

end Lemma.Link.QueryWorld
