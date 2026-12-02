module
public import Proofs.F1.Phase
public import Proofs.F1.Kit
public import Proofs.F1.PrimOut
public import Proofs.Steps.StepRaise
public import Proofs.F1.Answer

/-! Package F1: the rule of `prim` (`StepRefines.prim`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

theorem f1_mapM_value_mem : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → ∀ x ∈ xs, Outcome.val x ∈ os
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | o :: os, xs, h => by
    cases o with
    | val v =>
      cases hh : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, hh] at h
      | some ys =>
        have h' : v :: ys = xs := by simpa [List.mapM_cons, Outcome.value?, hh] using h
        subst h'
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (f1_mapM_value_mem hh x hx)
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

theorem f1_mapM_value_all {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : os.all Outcome.IsVal = true := f1_mapM_all h

/-- What the answer that has a place says of the operands of a `prim` in the memo of another
answer: they are bounded, and so is what the primitive gives of them. -/
theorem f1_prim_side {c : Ctx} {L : Limits} {es E : List Entry} {Φ : Frame} {op : Op}
    {xs : List Expr} (hS : Setup c c.ann L) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    (hent : HasEntry E ⟨Φ, .prim op xs⟩) :
    ∀ (os' : List Outcome) (vals : List Value),
      Gets (Memo.ofEntries es) (xs.map fun e => (⟨Φ, e⟩ : Place)) os' →
      os'.mapM Outcome.value? = some vals →
      (∀ x ∈ vals, x.DimBounded) ∧ ∀ o', primOut c Φ op vals = some o' → o'.DimBounded := by
  intro os' vals hg hvals
  obtain ⟨e, he, hpl⟩ := hent
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hstep := hE.2 i E[i] (List.getElem?_eq_getElem hi)
  rw [hpl] at hstep
  generalize hr : E[i].reads = rs at hstep
  generalize ho : E[i].outcome = ou at hstep
  cases hstep with
  | prim hgets hstrict =>
    rename_i os
    have heq := F1.gets_agree (Lemma.Ir.determinism c) hA hE hg hgets
    subst heq
    have hb := F1.f1_dimBounded_answer hS hE hall
    have hbo := F1.gets_bounded (i := i) hb hgets
    refine ⟨fun x hx => ?_, fun o' ho' => ?_⟩
    · exact hbo _ (f1_mapM_value_mem hvals x hx)
    · have hs : strict os' (primOut c Φ op) = primOut c Φ op vals := by
        unfold strict
        simp [f1_mapM_value_all hvals, hvals]
      rw [hs] at hstrict
      rw [hstrict] at ho'
      cases ho'
      have := hb _ (List.getElem_mem hi)
      rw [ho] at this
      exact this

theorem f1_prim_exec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (o : ir.syntax.Op) (v : alloc.vec.Vec Usize)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Prim o v))
    (reads : alloc.vec.Vec eval.outcome.Place)
    (hreads : eval.reads.places_of place.frame (alloc.vec.Vec.deref v) = ok reads) :
    eval.steps.step ctx heap memo place = F1Phase memo reads heap
      (fun vs => eval.outcomes.prim_out ctx heap place.frame o (alloc.vec.Vec.deref vs)) := by
  unfold eval.steps.step
  rw [f1_node_index ctx place _ hn]
  simp only [bind_ok]
  unfold eval.steps.step_prim F1Phase
  rw [hreads]
  simp only [bind_ok]
  congr 1

/-- The rule of `prim`. -/
theorem f1_stepAt_prim {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {op : Op} {xs : List Expr} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.prim op xs))
    (hE : ∃ E : List Entry, IsAnswer c E ∧
      (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
      HasEntry E ⟨Φ, .prim op xs⟩) :
    F1Body ctx heap c memo es place ⟨Φ, .prim op xs⟩ (fun _ _ => 16) 16 := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hroomE := henv.2.2.2.2.2.2.2.1
  have hroom : heap.cells.val.length + 16 < Usize.max := by unfold HeapRoom at hroomE; omega
  have h2 : 2 * nameLimit < Usize.max := by unfold HeapRoom at hroomE; unfold nameLimit; omega
  obtain ⟨E, hEa, hEall, hent⟩ := hE
  cases hex with
  | @prim _ o v es' hn he =>
    obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (f1_places_of place.frame (alloc.vec.Vec.deref v))
    have hps := f1_places_rep hfr (l := v.val) (es := xs) (by
      simpa [ids, s1_forall₂_map_left] using he)
    rw [s1_deref_val] at hrl
    refine f1_stepAt_phase henv reads (ps' := xs.map fun e => (⟨Φ, e⟩ : Place))
      (by rw [hrl]; exact hps)
      (fun vals => (∀ x ∈ vals, x.DimBounded) ∧
        ∀ o', primOut c Φ (opIr o) vals = some o' → o'.DimBounded)
      (primOut c Φ (opIr o)) ?_
      (fun vs => eval.outcomes.prim_out ctx heap place.frame o (alloc.vec.Vec.deref vs)) ?_ ?_ ?_ ?_
    · intro os' vals hg hvals
      exact f1_prim_side henv.2.2.2.2.1 henv.2.2.2.2.2.2.1 hEa hEall hent os' vals hg hvals
    · exact f1_prim_exec ctx heap memo place o v hn reads hreads
    · intro vs xs' hvs hside
      have hvs' := f1_vals_of hvs
      obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
        (prim_out_spec hp henv.2.1.1 hwf henv.2.2.2.1 (f1_env_small henv) (by omega) h2 hfr o
          (alloc.vec.Vec.deref vs) xs' hvs' hside.1 (fun v hv => hside.2 _ hv))
      refine ⟨?_, ?_⟩
      · intro o2 heap2 h2e
        rw [hr] at h2e
        have h2' := f1_ok_inj h2e
        injection h2' with h3 h4
        subst h3 h4
        simp only at hrep hg
        cases hf : primOut c Φ (opIr o) xs' with
        | none => rw [hf] at hrep; exact absurd hrep (by simp [OptOutcomeRep])
        | some o' =>
          rw [hf] at hrep
          exact ⟨hg.1, hg.2.1, by have := hg.2.2.1; omega, hg.2.2.2 (f1_env_small henv), o', rfl, hrep⟩
      · intro o' ho'
        simp only at hrep
        rw [ho'] at hrep
        cases r with
        | none => exact absurd hrep (by simp [OptOutcomeRep])
        | some o2 => exact ⟨o2, heap', hr, hrep⟩
    · intro M os o' hgets ho
      exact Step.prim hgets ho
    · intro M rs' o' hs
      cases hs with
      | prim hgets ho => exact ⟨_, rfl, hgets, ho⟩

theorem StepRefines.prim_proof : StepRefines.prim := by
  apply f1_stepAt_of_body Fam.prim (fun e he => by cases e <;> simp_all [Fam.prim])
  intro ctx heap c L memo es place π henv hπ hfam hnum hE
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | prim op xs => exact f1_stepAt_prim henv hfr hex hE
  | _ => exact absurd hfam (by simp [Fam.prim])

end Lemma.Link
