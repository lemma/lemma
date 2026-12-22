module
public import Proofs.Steps.StepPhase
public import Proofs.Steps.StepLeaf
public import Proofs.Steps.ListsMemo

/-! The rule of `violate` (`StepRefines.violate`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_places_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes heap frame.val Φ) {l : List Usize} {es : List Expr}
    (h : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep nodes x.val e) l es) :
    List.Forall₂ (PlaceRep nodes heap)
      (l.map fun e => ({ frame := frame, expr := e } : eval.outcome.Place))
      (es.map fun e => (⟨Φ, e⟩ : Place)) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons ⟨hfr, hx⟩ ih

theorem s1_violate_node (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (g : Usize) (v : alloc.vec.Vec Usize) (t : ir.syntax.Ty)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Violate g v t)) :
    eval.steps.step ctx heap memo place 0#usize =
      eval.steps.step_violate ctx heap memo place g (alloc.vec.Vec.deref v) := by
  unfold eval.steps.step eval.steps.step_with_reads
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]

def statedFinish (ctx : eval.context.Ctx) (frame g : Usize)
    (heap : eval.heap.Heap) (vs : alloc.vec.Vec Usize) :
    Result (Option eval.outcome.Outcome × eval.heap.Heap) := do
  let (o, h1) ← eval.outcomes.raise ctx heap frame (eval.heap.Requirement.Stated g vs)
  ok (some o, h1)

theorem stated_phase {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {place : eval.outcome.Place} {g : Usize} {es : Slice Usize} {reads : alloc.vec.Vec eval.outcome.Place}
    (hreads : eval.reads.places_of place.frame es = ok reads) :
    eval.steps.step_violate ctx heap memo place g es =
      S1Phase memo reads heap (statedFinish ctx place.frame g) := by
  unfold eval.steps.step_violate S1Phase
  rw [hreads]
  simp only [bind_ok, statedFinish]
  simp
  congr 1
  funext g'
  cases g' with
  | Got os =>
    dsimp only
    congr 1
    funext s2
    obtain ⟨s2, h0⟩ := s2
    cases s2 with
    | Values vs =>
      show (do
          let (o, heap2) ← eval.outcomes.raise ctx h0 place.frame
            (eval.heap.Requirement.Stated g vs)
          ok (eval.outcome.Stepped.Done reads o, heap2)) = _
      congr 1
      funext x
      obtain ⟨o1, h1⟩ := x
      simp
    | Violation o => rfl
  | Need p => rfl

/-- The rule of `violate`. -/
theorem s1_stepAt_violate {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {gl : Nat} {xs : List Expr} {ty : Ty} (henv : StepEnv ctx heap c memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.violate gl xs ty))
    (hHas : c.prog.HasExpr (.violate gl xs ty)) :
    S1Body ctx heap c memo es place ⟨Φ, .violate gl xs ty⟩ := by
  have hpr := partRoom_eq
  have hxs : xs.length ≤ partRoom := by
    simpa [Expr.parts] using henv.2.2.1.2.2.2.2.1 _ hHas
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hT : TablesRep ctx.program ctx.annotations ctx.tables := henv.2.1.2.2.2.2
  have hroom : heap.cells.val.length + 4 ≤ Usize.max := by
    have := henv.2.2.2.2.2.2.2.1; have := this.slack; omega
  cases hex with
  | @violate _ g v t _ _ _ hn hg he ht =>
    obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (Lemma.Link.Lists.places_of_spec place.frame (alloc.vec.Vec.deref v))
    have hps := s1_places_rep hfr (l := v.val) (es := xs) (by
      simpa [ids, s1_forall₂_map_left] using he)
    rw [Lemma.Proofs.deref_val] at hrl
    refine s1_stepAt_phase henv reads (ps' := xs.map fun e => (⟨Φ, e⟩ : Place)) (by rw [hrl]; exact hps)
      (fun vs => some (c.raise Φ (.stated gl vs))) (statedFinish ctx place.frame g) ?_ ?_ ?_ ?_
    · rw [s1_violate_node ctx heap memo place g v t hn]
      exact stated_phase hreads
    · intro vs xs' hvs hxl
      have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
          (eval.heap.Requirement.Stated g vs) (.stated gl xs') := ⟨hg, hvs⟩
      have hrs : HeapSpec.ReqSmall (.stated gl xs') := by
        simp only [List.length_map] at hxl
        simp only [HeapSpec.ReqSmall, HeapSpec.reqValueLens, List.mem_singleton, forall_eq]
        have hmax : 4294967295 ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨o, heap', hr, hpost⟩ := s1_spec_exists_pair
        (s1_raise hp hT rfl hwf hwe hroom (Lemma.Link.StepEnv.cellsSmall henv) hfr hreq hrs)
      refine ⟨?_, ?_⟩
      · intro o2 heap2 h2
        simp only [statedFinish] at h2
        rw [hr] at h2
        simp only [bind_ok] at h2
        have h2' := s1_ok_inj h2
        injection h2' with h3 h4
        cases Option.some.inj h3
        subst h4
        obtain ⟨he1, he2, he3, he4, he5⟩ := hpost
        exact ⟨he1, he2, by omega, he4, _, rfl, he5⟩
      · intro o' ho'
        cases Option.some.inj ho'
        refine ⟨o, heap', ?_, hpost.2.2.2.2⟩
        simp [statedFinish, hr]
    · intro M os o hgets ho
      exact Step.violate hgets ho
    · intro M rs' o' hs
      cases hs with
      | violate hgets ho => exact ⟨_, rfl, hgets, ho⟩

theorem StepRefines.violate_proof : StepRefines.violate :=
  fun ctx heap c memo es place π henv hπ hfam _ hHas _ => by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | violate g es ty =>
    exact s1_stepAt_violate henv hfr hex (hHas.resolve_right (by rintro ⟨_, _, h⟩; cases h))
  | _ => exact absurd hfam (by simp [Fam.violate])

end Lemma.Link
