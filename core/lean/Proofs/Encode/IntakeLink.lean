module
public import Proofs.Encode.IntakeReach

/-! The application with a name of the Rust (`application`) against the Lean
`Program.ApplicationAt`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- A node that is an application with a name stands for an application with that name. -/
theorem exprRep_named {nodes : List ir.program.Node} {j : Nat} {x : Expr} {nm : Nat}
    (h : ExprRep nodes j x) {n : ir.program.Node} (hn : nodes[j]? = some n)
    (hnm : NamedNode nm n) : ∃ f args, x = .apply f nm args := by
  cases h with
  | apply hn' hd hn2 ha =>
    rw [hn'] at hn
    cases hn
    obtain ⟨hv, _⟩ := hn2
    exact ⟨_, _, by simp only [NamedNode] at hnm; rw [← hnm, hv]⟩
  | _ =>
    rename_i hn'
    rw [hn'] at hn; cases hn; simp [NamedNode] at hnm

theorem exprRep_apply_named {nodes : List ir.program.Node} {j : Nat} {f nm : Nat}
    {args : List (Nat × Expr)} (h : ExprRep nodes j (.apply f nm args)) :
    ∃ n, nodes[j]? = some n ∧ NamedNode nm n := by
  cases h with
  | apply hn hd hnn ha => exact ⟨_, hn, by simpa [NamedNode] using hnn.1⟩

/-- The result of the Rust corresponds to an application of the Lean. -/
theorem appFound_lean {nodes : List ir.program.Node} {nm d : Nat} {P : Program}
    {A : Annotations} {D : ir.program.Definition} {Dl : Definition} {o : Option Usize}
    {e : Usize} (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl)
    (hfit : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1) (h : AppFound nodes nm D o e) :
    ∃ (l : Option Nat) (x : Expr), ExprRep nodes e.val x ∧ P.ApplicationAt A d nm l x ∧
      o.map (·.val) = l := by
  rcases h with ⟨m, hm, rfl, hr, n, hn, hnamed⟩ | ⟨rfl, t, ht, row, hrow, hr, n, hn, hnamed⟩
  · obtain ⟨dm, hdm, hmr⟩ := List.Forall₂.exists_of_mem_left' hD.1 hm
    obtain ⟨hlab, _, _, hex⟩ := hmr
    obtain ⟨x, hx, hox⟩ := nodeReach_outreach hex hr
    obtain ⟨f, args, rfl⟩ := exprRep_named hx hn hnamed
    refine ⟨some dm.label, _, hx, ⟨Dl, hDl, (some dm.label, dm.expr, A.member d dm.label),
      ?_, rfl, ?_⟩, ?_⟩
    · simp only [Definition.rootsOf, List.mem_append, List.mem_map]
      exact Or.inl ⟨dm, hdm, rfl⟩
    · have hf := hfit (dm.expr, A.member d dm.label) (List.mem_map.mpr
        ⟨(some dm.label, dm.expr, A.member d dm.label), by
          simp only [Definition.rootsOf, List.mem_append, List.mem_map]
          exact Or.inl ⟨dm, hdm, rfl⟩, rfl⟩)
      obtain ⟨o', ho', h1, h2⟩ := (occ_outreach (F := 0) hf _).mpr hox
      exact ⟨o', ho', h1, h2, f, args, rfl⟩
    · simp [hlab.1]
  · obtain ⟨tl, htl, htr⟩ := List.Forall₂.exists_of_mem_left' hD.2.2 ht
    obtain ⟨rl, hrl, hrr⟩ := List.Forall₂.exists_of_mem_left' htr.2 hrow
    obtain ⟨hnr, hex⟩ := hrr
    obtain ⟨x, hx, hox⟩ := nodeReach_outreach hex hr
    obtain ⟨f, args, rfl⟩ := exprRep_named hx hn hnamed
    refine ⟨none, _, hx, ⟨Dl, hDl, (none, rl.size, A.size d tl.measure rl.name),
      ?_, rfl, ?_⟩, rfl⟩
    · simp only [Definition.rootsOf, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨tl, htl, rl, hrl, rfl⟩
    · have hf := hfit (rl.size, A.size d tl.measure rl.name) (List.mem_map.mpr
        ⟨(none, rl.size, A.size d tl.measure rl.name), by
          simp only [Definition.rootsOf, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨tl, htl, rl, hrl, rfl⟩, rfl⟩)
      obtain ⟨o', ho', h1, h2⟩ := (occ_outreach (F := 0) hf _).mpr hox
      exact ⟨o', ho', h1, h2, f, args, rfl⟩

/-- When no node of the Rust reaches an application with the name, the Lean has none. -/
theorem noApp_lean {nodes : List ir.program.Node} {nm d : Nat} {P : Program}
    {A : Annotations} {D : ir.program.Definition} {Dl : Definition}
    (hD : DefRep nodes D Dl) (hDl : P.definitions[d]? = some Dl)
    (hfit : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1)
    (hm : ∀ m ∈ D.members.val, NoneIn nodes nm m.expr.val)
    (ht : ∀ t ∈ D.tables.val, ∀ row ∈ t.rows.val, NoneIn nodes nm row.size.val)
    (l : Option Nat) (x : Expr) : ¬ P.ApplicationAt A d nm l x := by
  rintro ⟨Dl', hDl', r, hr, hrl, o, ho, hflag, hox, f, args, rfl⟩
  rw [hDl] at hDl'
  obtain rfl := Option.some.inj hDl'
  have hfitr : Ann.Fits r.2.2 r.2.1 := hfit r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hreach : OutReach r.2.1 (.apply f nm args) :=
    (occ_outreach (F := 0) hfitr _).mp ⟨o, ho, hflag, hox⟩
  simp only [Definition.rootsOf, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨dm, hdm, rfl⟩ | ⟨tl, htl, rl, hrl', rfl⟩
  · obtain ⟨m, hmm, hmr⟩ := List.Forall₂.exists_of_mem_right' hD.1 hdm
    obtain ⟨_, _, _, hex⟩ := hmr
    obtain ⟨j, hj, hreach'⟩ := outreach_nodeReach hreach hex
    obtain ⟨n, hn, hnamed⟩ := exprRep_apply_named hj
    exact hm m hmm j n hreach' hn hnamed
  · obtain ⟨t, htt, htr⟩ := List.Forall₂.exists_of_mem_right' hD.2.2 htl
    obtain ⟨row, hrow, hrr⟩ := List.Forall₂.exists_of_mem_right' htr.2 hrl'
    obtain ⟨_, hex⟩ := hrr
    obtain ⟨j, hj, hreach'⟩ := outreach_nodeReach hreach hex
    obtain ⟨n, hn, hnamed⟩ := exprRep_apply_named hj
    exact ht t htt row hrow j n hreach' hn hnamed

end Lemma.Link.Encode
