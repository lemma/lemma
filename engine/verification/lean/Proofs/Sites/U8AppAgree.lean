module
public import Proofs.Sites.U6SiteEdgesLoops
public import Proofs.Sites.U7Tables

/-! `Ctx::application` and `Ctx::applied_definition` against the evidence of the plan, for any
annotations: the search of the Rust (`application_table`) and the Lean (`Program.applicationsAt`)
read the expressions only (`application_agree_any`, `applied_definition_agree_any`). So the tables
of the input of a plan give `AppAgree` (`appAgree_of`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.HeapSpec

/-- An expression outside the bodies of an expression is reached from it without entering a body. -/
theorem outsideFuel_outreach : ∀ (fuel : Nat) (e x : Expr), x ∈ Expr.outsideFuel fuel e →
    OutReach e x
  | 0, e, x, h => by simp [Expr.outsideFuel] at h
  | fuel + 1, e, x, h => by
    simp only [Expr.outsideFuel, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨p, hp, hx⟩
    · exact .refl _
    · unfold Expr.outsideParts at hp
      cases hb : e.bodyOp? with
      | none =>
        rw [hb] at hp
        exact .part hb hp (outsideFuel_outreach fuel p x hx)
      | some lb =>
        obtain ⟨l, b⟩ := lb
        rw [hb] at hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact .operand hb (outsideFuel_outreach fuel _ x hx)

/-- When no root of the Rust reaches an application with the name, the Lean has none, for any
annotations. -/
theorem noApp_any {nodes : List ir.program.Node} {nm d : Nat} {P : Program}
    {A : Annotations} {D : ir.program.Definition} {Dl : Definition}
    (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl)
    (hno : ∀ r ∈ defRoots D, ∀ e, ¬ ApplicationFrom nodes nm r.2.val e)
    (l : Option Nat) (x : Expr) : P.application A d nm ≠ some (l, x) := by
  intro h
  obtain ⟨Dl', hDl', r, hr, -, hx, f, args, he⟩ :=
    Program.mem_applicationsAt_outside.mp (List.mem_of_head? h)
  rw [hDl] at hDl'
  obtain rfl := Option.some.inj hDl'
  simp only at hx he
  subst he
  have hreach : OutReach r.2.1 (.apply f nm args) := outsideFuel_outreach _ _ _ hx
  obtain ⟨r', hr', hex⟩ := rootsOf_rep hD hr
  obtain ⟨j, hj, hreach'⟩ := outreach_nodeReach hreach hex
  obtain ⟨f', n', args', hn, hnm⟩ := exprRep_apply_named hj
  exact hno r' hr' j ⟨hreach', f', n', args', hn, hnm⟩

/-- `Ctx::application` against the evidence of the plan, for any annotations. -/
theorem application_agree_any (self : eval.context.Ctx) (d nm : Usize) {P : Program}
    {A : Annotations} (hprog : ProgramRep self.program P)
    (hT : TablesRep self.program self.annotations self.tables)
    (hb : TableSpec.PartsBelow self.program.exprs.nodes.val) :
    eval.context.Ctx.application self d nm ⦃ r =>
      (r = none → ∀ l x, (Evidence.ofPlan P A).application d.val nm.val ≠ some (l, x)) ∧
      (∀ o e, r = some (o, e) → ∃ l x, ExprRep self.program.exprs.nodes.val e.val x ∧
        (Evidence.ofPlan P A).application d.val nm.val = some (l, x) ∧ o.map (·.val) = l) ⦄ := by
  refine spec_mono (TableSpec.application_spec hT d nm) ?_
  intro r hr'
  have h1 := Encode.forall₂_getElem?' hprog.1 d.val
  cases r with
  | none =>
    refine ⟨fun _ l x hx => ?_, fun o e h => by simp at h⟩
    obtain ⟨⟨Dl, hP⟩, -⟩ := Program.application_apply (P := P) (A := A) hx
    cases hD : self.program.definitions.val[d.val]? with
    | none => rw [hD, hP] at h1; simp at h1
    | some D =>
      rw [hD, hP] at h1
      exact noApp_any h1 hP (hr' D hD) l x hx
  | some p =>
    obtain ⟨o, e⟩ := p
    refine ⟨fun h => by simp at h, fun o' e' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨D, i, r, hD, hri, ho, -, hne, hfind⟩ := hr'
    rw [hD] at h1
    cases hP : P.definitions[d.val]? with
    | none => rw [hP] at h1; simp at h1
    | some Dl =>
      rw [hP] at h1
      obtain ⟨X, hX, happ⟩ := application_of_first hb h1 hP hri hne hfind
      exact ⟨_, X, hX, happ, by rw [ho]⟩

/-- `applied_definition` against the evidence of the plan, for any annotations. -/
theorem applied_definition_agree_any (self : eval.context.Ctx) (d nm : Usize) {P : Program}
    {A : Annotations} (hprog : ProgramRep self.program P)
    (hT : TablesRep self.program self.annotations self.tables)
    (hb : TableSpec.PartsBelow self.program.exprs.nodes.val) :
    eval.context.Ctx.applied_definition self d nm ⦃ r =>
      (r = none → ∀ l x, (Evidence.ofPlan P A).application d.val nm.val ≠ some (l, x)) ∧
      (∀ f, r = some f → ∃ l args,
        (Evidence.ofPlan P A).application d.val nm.val = some (l, .apply f.val nm.val args)) ⦄ := by
  unfold eval.context.Ctx.applied_definition
  refine spec_bind (application_agree_any self d nm (A := A) hprog hT hb) ?_
  intro o ⟨hn, hs⟩
  cases o with
  | none => simpa using hn rfl
  | some p =>
    obtain ⟨o', e⟩ := p
    obtain ⟨l, x, hx, hev, _⟩ := hs o' e rfl
    obtain ⟨-, f, args, rfl⟩ := Program.application_apply (P := P) (A := A) hev
    obtain ⟨fr, nr, ars, hnode, hfr, hnr⟩ := exprRep_apply_node hx
    have hlt : e.val < self.program.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
    step as ⟨nd, hnd'⟩
    have : nd = ir.program.Node.Apply fr nr ars := by
      rw [List.getElem?_eq_getElem hlt] at hnode
      rw [hnd']; exact Option.some.inj hnode
    subst this
    simp only [spec_ok]
    refine ⟨fun h => by simp at h, fun f' hf' => ?_⟩
    simp at hf'
    subst hf'
    exact ⟨l, args, by rw [hev, hfr]⟩

/-- Every application of the evidence of the plan has an entry in the table of applications. -/
theorem app_entry_any {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {t : eval.context.Tables} {P : Program} {A : Annotations} (hprog : ProgramRep rp P)
    (hT : TablesRep rp ra t) (d n : Nat) (l : Option Nat) (x : Expr)
    (h : (Evidence.ofPlan P A).application d n = some (l, x)) :
    ∃ e ∈ t.application_of.entries.val, e.key.1.val = d ∧ e.key.2.1.val = n := by
  have hA := hT.2.2.2.2.1.2 d n 0
  cases hk : keyGet t.application_of d n 0 with
  | some k =>
    rw [keyGet_eq] at hk
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hk
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [keyIs, Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨e, hm, hp.1.1, hp.1.2⟩
  | none =>
    rw [hk] at hA
    exfalso
    obtain ⟨⟨Dl, hP⟩, -⟩ := Program.application_apply (P := P) (A := A) h
    have h1 := Encode.forall₂_getElem?' hprog.1 d
    cases hD : rp.definitions.val[d]? with
    | none => rw [hD, hP] at h1; simp at h1
    | some D =>
      rw [hD, hP] at h1
      exact noApp_any h1 hP (hA rfl D hD) l x h

/-- The tables of the input of a plan give `AppAgree`, for any annotations. -/
theorem appAgree_of (ctx : eval.context.Ctx) {P : Program} {A : Annotations}
    (hprog : ProgramRep ctx.program P) (hw : WfExprs ctx.program.exprs.nodes.val)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) : AppAgree ctx P A where
  agree d nm := applied_definition_agree_any ctx d nm hprog hT (partsBelow_of_wf hw)
  entry := app_entry_any hprog hT

end Lemma.Link.RoomUnit
