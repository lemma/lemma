module
public import Proofs.Encode.IntakeReach

/-! The applications that the roots of a definition of the Rust reach (`ApplicationFrom`, the
table of `Ctx::application`) against the Lean `Program.ApplicationAt`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- A node that is an application with a name stands for an application with that name. -/
theorem exprRep_named {nodes : List ir.program.Node} {j : Nat} {x : Expr} {nm : Nat}
    (h : ExprRep nodes j x) {f n' : Usize} {args : alloc.vec.Vec ir.program.Argument}
    (hn : nodes[j]? = some (.Apply f n' args)) (hnm : n'.val = nm) :
    ∃ f args, x = .apply f nm args := by
  cases h with
  | apply hn' hd hn2 ha =>
    rw [hn'] at hn
    cases hn
    obtain ⟨hv, _⟩ := hn2
    exact ⟨_, _, by rw [← hnm, hv]⟩
  | _ =>
    rename_i hn'
    rw [hn'] at hn; cases hn

theorem exprRep_apply_named {nodes : List ir.program.Node} {j : Nat} {f nm : Nat}
    {args : List (Nat × Expr)} (h : ExprRep nodes j (.apply f nm args)) :
    ∃ (f' n' : Usize) (args' : alloc.vec.Vec ir.program.Argument),
      nodes[j]? = some (.Apply f' n' args') ∧ n'.val = nm := by
  cases h with
  | apply hn hd hnn ha => exact ⟨_, _, _, hn, hnn.1⟩

/-- A root of the Rust definition stands for a root of the Lean definition with its label. -/
theorem defRoots_rep {nodes : List ir.program.Node} {d : Nat} {A : Annotations}
    {D : ir.program.Definition} {Dl : Definition} (hD : DefRep nodes D Dl)
    {r : Option Usize × Usize} (hr : r ∈ defRoots D) :
    ∃ rl ∈ Dl.rootsOf A d, ExprRep nodes r.2.val rl.2.1 ∧ r.1.map (·.val) = rl.1 := by
  simp only [defRoots, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
  · obtain ⟨dm, hdm, hmr⟩ := List.Forall₂.exists_of_mem_left' hD.1 hm
    obtain ⟨hlab, _, _, hex⟩ := hmr
    refine ⟨(some dm.label, dm.expr, A.member d dm.label), ?_, hex, by simp [hlab.1]⟩
    simp only [Definition.rootsOf, List.mem_append, List.mem_map]
    exact Or.inl ⟨dm, hdm, rfl⟩
  · obtain ⟨tl, htl, htr⟩ := List.Forall₂.exists_of_mem_left' hD.2.2 ht
    obtain ⟨rl, hrl, hrr⟩ := List.Forall₂.exists_of_mem_left' htr.2 hrow
    obtain ⟨_, hex⟩ := hrr
    refine ⟨(none, rl.size, A.size d tl.measure rl.name), ?_, hex, rfl⟩
    simp only [Definition.rootsOf, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨tl, htl, rl, hrl, rfl⟩

/-- A root of the Lean definition is that of a root of the Rust definition with its label. -/
theorem rootsOf_rep {nodes : List ir.program.Node} {d : Nat} {A : Annotations}
    {D : ir.program.Definition} {Dl : Definition} (hD : DefRep nodes D Dl)
    {rl : Option Nat × Expr × Ann} (hr : rl ∈ Dl.rootsOf A d) :
    ∃ r ∈ defRoots D, ExprRep nodes r.2.val rl.2.1 := by
  simp only [Definition.rootsOf, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨dm, hdm, rfl⟩ | ⟨tl, htl, rl', hrl', rfl⟩
  · obtain ⟨m, hmm, hmr⟩ := List.Forall₂.exists_of_mem_right' hD.1 hdm
    obtain ⟨_, _, _, hex⟩ := hmr
    refine ⟨(some m.label, m.expr), ?_, hex⟩
    simp only [defRoots, List.mem_append, List.mem_map]
    exact Or.inl ⟨m, hmm, rfl⟩
  · obtain ⟨t, htt, htr⟩ := List.Forall₂.exists_of_mem_right' hD.2.2 htl
    obtain ⟨row, hrow, hrr⟩ := List.Forall₂.exists_of_mem_right' htr.2 hrl'
    obtain ⟨_, hex⟩ := hrr
    refine ⟨(none, row.size), ?_, hex⟩
    simp only [defRoots, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨t, htt, row, hrow, rfl⟩

/-- An application that a root of the Rust reaches is an application of the Lean, with the label
of the root. -/
theorem appFound_lean {nodes : List ir.program.Node} {nm d : Nat} {P : Program}
    {A : Annotations} {D : ir.program.Definition} {Dl : Definition}
    {r : Option Usize × Usize} {e : Nat} (hD : DefRep nodes D Dl)
    (hDl : P.definitions[d]? = some Dl) (hfit : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1)
    (hr : r ∈ defRoots D) (h : ApplicationFrom nodes nm r.2.val e) :
    ∃ (l : Option Nat) (x : Expr), ExprRep nodes e x ∧ P.ApplicationAt A d nm l x ∧
      r.1.map (·.val) = l := by
  obtain ⟨rl, hrl, hex, hlab⟩ := defRoots_rep (A := A) (d := d) hD hr
  obtain ⟨hreach, f, n', args, hn, hnm⟩ := h
  obtain ⟨x, hx, hox⟩ := nodeReach_outreach hex hreach
  obtain ⟨f', args', rfl⟩ := exprRep_named hx hn hnm
  refine ⟨rl.1, _, hx, ⟨Dl, hDl, rl, hrl, rfl, ?_⟩, hlab⟩
  have hf := hfit rl.2 (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
  obtain ⟨o', ho', h1, h2⟩ := (occ_outreach (F := 0) hf _).mpr hox
  exact ⟨o', ho', h1, h2, f', args', rfl⟩

/-- When no root of the Rust reaches an application with the name, the Lean has none. -/
theorem noApp_lean {nodes : List ir.program.Node} {nm d : Nat} {P : Program}
    {A : Annotations} {D : ir.program.Definition} {Dl : Definition}
    (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl)
    (hfit : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1)
    (hno : ∀ r ∈ defRoots D, ∀ e, ¬ ApplicationFrom nodes nm r.2.val e)
    (l : Option Nat) (x : Expr) : ¬ P.ApplicationAt A d nm l x := by
  rintro ⟨Dl', hDl', r, hr, hrl, o, ho, hflag, hox, f, args, rfl⟩
  rw [hDl] at hDl'
  obtain rfl := Option.some.inj hDl'
  have hfitr : Ann.Fits r.2.2 r.2.1 := hfit r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hreach : OutReach r.2.1 (.apply f nm args) :=
    (occ_outreach (F := 0) hfitr _).mp ⟨o, ho, hflag, hox⟩
  obtain ⟨r', hr', hex⟩ := rootsOf_rep hD hr
  obtain ⟨j, hj, hreach'⟩ := outreach_nodeReach hreach hex
  obtain ⟨f', n', args', hn, hnm⟩ := exprRep_apply_named hj
  exact hno r' hr' j ⟨hreach', f', n', args', hn, hnm⟩

theorem outReach_sub {e x : Expr} (h : OutReach e x) : x.Sub e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | part hn hp _ ih => exact Relation.ReflTransGen.tail ih hp
  | operand hb _ ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rw [Expr.bodyOp_parts hb]; simp

theorem root_hasExpr {P : Program} {A : Annotations} {d : Nat} {Dl : Definition}
    (hD : P.definitions[d]? = some Dl) {r : Option Nat × Expr × Ann} (hr : r ∈ Dl.rootsOf A d)
    {x : Expr} (hx : x.Sub r.2.1) : P.HasExpr x := by
  have hDm : Dl ∈ P.definitions := List.mem_of_getElem? hD
  refine ⟨Dl, hDm, ?_⟩
  simp only [Definition.rootsOf, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨m, hm, rfl⟩ | ⟨t, ht, row, hrow, rfl⟩
  · exact Or.inl ⟨m, hm, hx⟩
  · exact Or.inr ⟨t, ht, row, hrow, Or.inl hx⟩

/-- A node that a root of a definition of the Rust reaches stands for an expression of the Lean
program. -/
theorem reached_hasExpr {rp : ir.program.Program} {P : Program} (A : Annotations)
    (h : ProgramRep rp P)
    {D : ir.program.Definition} (hD : D ∈ rp.definitions.val) {r : Option Usize × Usize}
    (hr : r ∈ defRoots D) {k : Nat} (hk : ReachesOutside rp.exprs.nodes.val r.2.val k) :
    ∃ x, ExprRep rp.exprs.nodes.val k x ∧ P.HasExpr x := by
  obtain ⟨Dl, hDl, h1⟩ := List.Forall₂.exists_of_mem_left' h.1 hD
  obtain ⟨d, hP⟩ := List.mem_iff_getElem?.mp hDl
  obtain ⟨rl, hrl, hex, -⟩ := defRoots_rep (A := A) (d := d) h1 hr
  obtain ⟨x, hx, hox⟩ := nodeReach_outreach hex hk
  exact ⟨x, hx, root_hasExpr hP hrl (outReach_sub hox)⟩

end Lemma.Link.Encode
