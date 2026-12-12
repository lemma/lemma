module
public import Proofs.F1.StepPrim
public import Proofs.Steps.GrowPrim

/-! sl-run-15: the cells of a rule that reads places, gathers their outcomes, applies a strict
operator and finishes (`F1Phase`), relative to the objects of its outcome (`stepObjs`); and the
rule of `prim` (`StepRefinesGrow.prim`).

`gather` takes the heap unchanged. `strict` interns the violation of the sources of the operands
when one is no value (`s1_strict_grow`), which is the outcome of the rule; otherwise the finish
interns what it interns, which is the objects of the outcome of the operator (`prim_out_grow`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)

/-- The objects of an optional outcome of an operator are those of the rule whose outcome it is. -/
theorem optObjs_sub_stepObjs {c : Ctx} {M : Memo} {π : Place} {ps' : List Place}
    {os' : List Outcome} {f : List Value → Option Outcome} {xs : List Value}
    (hrule : ∀ o, strict os' f = some o → Step c M π ps' o) (hs : strict os' f = f xs) :
    ∀ x ∈ optObjs c π.frame (f xs), x ∈ stepObjs c M π := by
  intro x hx
  cases hf : f xs with
  | none => rw [hf] at hx; simp [optObjs] at hx
  | some o =>
    rw [hf] at hx
    rw [stepObjs_of_step (hrule o (by rw [hs, hf]))]
    exact hx

/-- **A phase rule adds no cell besides the objects of its outcome**, when its finish adds none
besides the objects of the outcome of the operator. -/
theorem f1_phase_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (henv : StepEnv ctx heap c L memo es)
    (reads : alloc.vec.Vec eval.outcome.Place) {ps' : List Place}
    (hps : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val ps')
    (Side : List Value → Prop) (f : List Value → Option Outcome)
    (hside : ∀ (os' : List Outcome) (xs : List Value), Gets (Memo.ofEntries es) ps' os' →
      os'.mapM Outcome.value? = some xs → Side xs)
    (finish : eval.heap.Heap → alloc.vec.Vec Usize →
      Result (Option eval.outcome.Outcome × eval.heap.Heap))
    (hexec : eval.steps.step ctx heap memo place 0#usize = F1Phase memo reads heap finish)
    (hfinG : ∀ (vs : alloc.vec.Vec Usize) (xs : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs → Side xs →
      ∀ r heap', finish heap vs = ok (r, heap') → ∀ S : List SObj,
        (∀ x ∈ optObjs c π.frame (f xs), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap heap')
    (hrule : ∀ M os o, Gets M ps' os → strict os f = some o → Step c M π ps' o) :
    ∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      ∀ S : List SObj, (∀ x ∈ stepObjs c (Memo.ofEntries es) π, x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hgat := helper_gather ctx heap c L memo es (alloc.vec.Vec.deref reads) ps' henv.core
    (by simpa [s1_deref_val] using hps)
  obtain ⟨hg1, -, -, ⟨r, hr⟩, -⟩ := hgat
  intro s heap' h S hS
  rw [hexec] at h
  cases r with
  | Need q =>
    have hex : F1Phase memo reads heap finish = ok (.Need q 0#usize, heap) := by
      unfold F1Phase; rw [hr]; simp only [bind_ok]
    rw [hex] at h
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj h)).symm
  | Got os =>
    obtain ⟨os', hosrep, hgets⟩ := hg1 os hr
    have penv : PureEnv ctx heap c :=
      ⟨henv.1.1, henv.2.1.1, hwf, henv.2.2.2.1, henv.2.2.2.2.2.2.2.1, f1_env_small henv,
        henv.2.1.2.2.2.2⟩
    obtain ⟨r2, heapS, hr2, -, hr2p⟩ := s1_spec_exists_pair
      (s1_strict hwf (s1_pure_room penv) (alloc.vec.Vec.deref os)
        (by rw [s1_deref_val]; exact hosrep))
    obtain ⟨r2', heapS', hr2', hgrow⟩ := s1_spec_exists_pair
      (s1_strict_grow hwf (s1_pure_room penv) (alloc.vec.Vec.deref os)
        (by rw [s1_deref_val]; exact hosrep))
    rw [hr2] at hr2'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hr2')
    subst e1 e2
    cases r2 with
    | Values vs =>
      have hSeq := s1_strict_values_heap hr2
      obtain ⟨xs, hmap, hvs⟩ := hr2p
      rw [hSeq] at hr2 hvs
      have hall := f1_mapM_all hmap
      have hstrict : strict os' f = f xs := by
        unfold strict; simp [hall, hmap]
      have hex : F1Phase memo reads heap finish = (do
          let (out, heap1) ← finish heap vs
          match out with
          | none => fail Error.panic
          | some o => ok (.Done reads o, heap1)) := by
        unfold F1Phase; rw [hr]; simp only [bind_ok, hr2]; rfl
      rw [hex] at h
      obtain ⟨⟨out, heap1⟩, hfv, hrest⟩ := f1_bind_ok_inv h
      cases out with
      | none => exact absurd hrest (by simp)
      | some o =>
        have h' := f1_ok_inj hrest
        injection h' with h1 h2
        subst h2
        exact hfinG vs xs hvs (hside os' xs hgets hmap) _ _ hfv S fun x hx =>
          hS x (optObjs_sub_stepObjs (fun o ho => hrule _ os' o hgets ho) hstrict x hx)
    | Violation o1 =>
      obtain ⟨hnall, -⟩ := hr2p
      have hex : F1Phase memo reads heap finish = ok (.Done reads o1, heapS) := by
        unfold F1Phase; rw [hr]; simp only [bind_ok, hr2]; rfl
      rw [hex] at h
      have h' := f1_ok_inj h
      injection h' with h1 h2
      subst h2
      refine hgrow S fun x hx => hS x ?_
      cases hh : Outcome.combined os' with
      | none => rw [hh] at hx; simp [srcsOf] at hx
      | some oo =>
        rw [hh] at hx
        have hstrict : strict os' f = some oo := by
          unfold strict; simp [hnall, hh]
        rw [stepObjs_of_step (hrule _ os' oo hgets hstrict)]
        exact srcsOf_sub_outObjs c π.frame oo x hx

/-- **`StepRefinesGrow.prim`**: the rule of `prim` adds no cell besides the objects of its
outcome. -/
theorem stepGrow_prim : StepRefinesGrow.prim := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hfr, hex⟩ hfam - - hE s heap' hstep S hS
  cases e with
  | prim op xs =>
    obtain ⟨hwf, -, -⟩ := s1_step_env_parts henv.core
    have hp : ProgramRep ctx.program c.prog := henv.1.1
    have hroomE := henv.2.2.2.2.2.2.2.1
    have h2 : 2 * nameLimit < Usize.max := by unfold HeapRoom at hroomE; unfold nameLimit; omega
    cases hex with
    | @prim _ o v es' hn he =>
      obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (f1_places_of place.frame (alloc.vec.Vec.deref v))
      have hps := f1_places_rep hfr (l := v.val) (es := xs) (by
        simpa [ids, s1_forall₂_map_left] using he)
      rw [s1_deref_val] at hrl
      refine f1_phase_grow henv reads (ps' := xs.map fun e => (⟨Φ, e⟩ : Place))
        (by rw [hrl]; exact hps)
        (fun vals => (∀ x ∈ vals, x.DimBounded) ∧
          ∀ o', primOut c Φ (opIr o) vals = some o' → o'.DimBounded)
        (primOut c Φ (opIr o)) ?_
        (fun h vs => eval.outcomes.prim_out ctx h place.frame o (alloc.vec.Vec.deref vs))
        (f1_prim_exec ctx heap memo place o v hn reads hreads) ?_ ?_ s heap' hstep S hS
      · intro os' vals hg hvals
        exact hE.prim _ _ rfl os' vals hg hvals
      · intro vs xs' hvs hside r heap2 hr S' hS'
        have hvs' := f1_vals_of hvs
        obtain ⟨⟨r1, heap1⟩, hr1, hg⟩ := s1_spec_exists
          (prim_out_grow hp henv.2.1.2.2.2.2 henv.2.1.1 hwf henv.2.2.2.1 (f1_env_small henv)
            (by unfold HeapRoom at hroomE; omega) h2 hfr o (alloc.vec.Vec.deref vs) xs' hvs'
            hside.1 (fun v hv => hside.2 _ hv))
        rw [hr1] at hr
        obtain ⟨-, rfl⟩ := Prod.mk.inj (s1_ok_inj hr)
        exact hg S' hS'
      · intro M os o' hgets ho
        exact Step.prim hgets ho
  | _ => exact absurd hfam (by simp [Fam.prim])

end Lemma.Link
