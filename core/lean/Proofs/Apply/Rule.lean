module
public import Proofs.Apply.Cells
public import Proofs.Apply.Depth
public import Proofs.F1.Kit

/-! Package R4: the rule of `apply` (`StepRefines.apply`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists Lemma.Machine

/-- The counts of a program that a place of it has: what `Program.Counted` says of an expression. -/
theorem counted_expr {c : Ctx} (hR : c.Representable) {e : Expr} (h : c.prog.HasExpr e) :
    e.Counted := hR.1.2.2.1.2.2.2.2.2.2.1 e h

theorem counted_es {c : Ctx} (hR : c.Representable) :
    ∃ es : List Expr, (∀ e, c.prog.HasExpr e → e ∈ es) ∧ es.length < nameLimit := by
  obtain ⟨es, h1, h2, -⟩ := hR.1.2.2.1.2.2.2.2.2.2.2.2
  exact ⟨es, h1, h2⟩

theorem rule_apply {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {fl nl : Nat} {ars : List (Nat × Expr)} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.apply fl nl ars))
    (hhas : c.prog.HasExpr (.apply fl nl ars))
    (hE : ∃ E : List Entry, IsAnswer c E ∧
      (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
      HasEntry E ⟨Φ, .apply fl nl ars⟩) :
    S1Body ctx heap c memo es place ⟨Φ, .apply fl nl ars⟩ := by
  obtain ⟨E, hEa, hEall, hent⟩ := hE
  have hwe : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1
  have hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val := henv.2.1.2.2.1
  have hI := gvInternAt_of hwe
  have hroomE := henv.2.2.2.2.2.2.2.1
  unfold HeapRoom at hroomE
  have hR := henv.2.2.1
  -- the sizes: arguments and positions
  have hcnt := counted_expr hR hhas
  have harsl : ars.length < nameLimit := by
    have := hcnt.1
    simpa [Expr.parts] using this
  have hpos : Φ.positions.length < nameLimit := by
    obtain ⟨d', Γ', a', ns', hF, hO, -⟩ := framed_place henv.2.2.2.2.1 hEa hEall hent
      (by intro m u h; cases h)
    cases hF with
    | mk hw hi hd hl hn hb =>
      have h1 := occ_binders_lt hO (counted_es hR)
      have : Φ.positions.length = Φ.binders.length := by
        simp [Frame.positions, Frame.binders]
      rw [this, hl]
      exact h1
  cases hex with
  | @apply i d n args _ _ _ hn hd hnn ha =>
    have hal : args.val.length = ars.length := by
      have := argsRep_forall₂ ha
      exact this.length_eq
    have hlen : heap.cells.val.length + (alloc.vec.Vec.deref args).val.length +
        Φ.positions.length + 4 < Usize.max := by
      rw [s1_deref_val]
      unfold nameLimit at harsl hpos
      omega
    obtain ⟨⟨s, heap1⟩, hrun, hgrew, rs, o, hs, hdone⟩ := s1_spec_exists
      (step_apply_char hI heap place d n (alloc.vec.Vec.deref args) fl nl ars Φ hwf hwe
        (by simpa using hlen) hfr hd hnn (by simpa [s1_deref_val] using ha))
    simp only at hgrew hs hdone
    subst hs
    have hexec : eval.steps.step ctx heap memo place = ok (.Done rs o, heap1) := by
      unfold eval.steps.step
      rw [f1_node_index ctx place _ hn]
      simp only [bind_ok]
      exact hrun
    have hgl : heap1.cells.val.length ≤ heap.cells.val.length + (3 + ars.length +
        Φ.positions.length) := by
      have := hgrew.2.2.1
      rw [s1_deref_val, hal] at this
      exact this
    refine ⟨?_, ?_⟩
    · intro s' heap' h
      rw [hexec] at h
      have h' := s1_ok_inj h
      injection h' with h1 h2
      subst h1 h2
      refine ⟨hgrew.1, hgrew.2.1, hgrew.2.2.2 (s1_env_small henv), ⟨_, _, hdone⟩, ?_⟩
      intro rs'' o'' hd
      have e1 := Lists.placesFun hd.1 hdone.1
      have e2 := Lists.outcomeFun hd.2 hdone.2
      subst e1 e2
      refine ⟨Step.apply, ?_⟩
      simp only [shapeCost]
      omega
    · intro M' rs' o' _ hs _
      cases hs with
      | apply => exact ⟨fun _ => ⟨rs, o, heap1, hexec, hdone⟩, fun hn => absurd (by simp) hn⟩

end Lemma.Link.Apply

namespace Lemma.Link

open Lemma.Ir

theorem stepRefines_apply_proof : StepRefines.apply := by
  refine (s1_stepAt_iff Fam.apply).mpr ?_
  intro ctx heap c L memo es place π henv hπ hfam hnum hhas hE
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | apply f n args =>
    have hh : c.prog.HasExpr (.apply f n args) := by
      rcases hhas with h | ⟨m, u, h⟩
      · exact h
      · cases h
    exact Apply.rule_apply henv hfr hex hh hE
  | _ => exact absurd hfam (by simp [Fam.apply])

end Lemma.Link
