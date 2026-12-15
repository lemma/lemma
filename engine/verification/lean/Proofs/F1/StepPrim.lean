module
public import Proofs.F1.Phase
public import Proofs.F1.Kit
public import Proofs.F1.PrimOut
public import Proofs.Steps.StepRaise
public import Proofs.Steps.PureLoops
public import Proofs.F1.Answer
public import Proofs.Steps.StepProject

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
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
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

open Lemma.Link.HeapSpec in
theorem gather_two (memo : eval.outcome.Memo) (ps : Slice eval.outcome.Place)
    (p q : eval.outcome.Place) (hp : ps.val = [p,q]) :
    eval.reads.gather memo ps = (do
      let a ← eval.reads.get memo p
      match a with
      | none => ok (.Need p)
      | some x =>
        let b ← eval.reads.get memo q
        match b with
        | none => ok (.Need q)
        | some y =>
          let os ← alloc.vec.Vec.push (alloc.vec.Vec.new eval.outcome.Outcome) x
          let os ← alloc.vec.Vec.push os y
          ok (.Got os)) := by
  have hlen : Slice.len ps = 2#usize := by apply usize_ext; simp [hp]
  have h0 := slice_index_ok (v := ps) (u := 0#usize) (x := p) (by simp [hp])
  have h1 := slice_index_ok (v := ps) (u := 1#usize) (x := q) (by simp [hp])
  unfold eval.reads.gather eval.reads.gather_loop
  rw [loop.eq_1]
  have ha : (0#usize : Usize) < 2#usize := by scalar_tac
  have hb : (1#usize : Usize) < 2#usize := by scalar_tac
  have hi : (0#usize : Usize) + 1#usize = ok (1#usize : Usize) := by
    obtain ⟨z, hz, hv⟩ := usize_add_ok (x := 0#usize) (y := 1#usize) (by scalar_tac)
    rw [hz, usize_ext (a := z) (b := 1#usize) (by scalar_tac)]
  have hj : (1#usize : Usize) + 1#usize = ok (2#usize : Usize) := by
    obtain ⟨z, hz, hv⟩ := usize_add_ok (x := 1#usize) (y := 1#usize) (by scalar_tac)
    rw [hz, usize_ext (a := z) (b := 2#usize) (by scalar_tac)]
  simp only [eval.reads.gather_loop.body, hlen, ha, ↓reduceIte, h0, hi, bind_ok, Std.bind_assoc]
  congr 1; funext o
  cases o with
  | none => simp only [bind_ok]
  | some x =>
    obtain ⟨os, hos, hval⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
      (alloc.vec.Vec.new eval.outcome.Outcome) x (by simp [alloc.vec.Vec.new]; scalar_tac))
    simp only [hos, bind_ok]
    rw [loop.eq_1]
    simp only [hb, ↓reduceIte, h1, hj, bind_ok, Std.bind_assoc]
    congr 1; funext o'
    cases o' with
    | none => simp only [bind_ok]
    | some y =>
      obtain ⟨os', hos', -⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os y
        (by simp [hval, alloc.vec.Vec.new]; scalar_tac))
      simp only [hos', bind_ok]
      rw [loop.eq_1]
      simp

theorem strict_pair_values (heap : eval.heap.Heap) (a b : Usize)
    (os : Slice eval.outcome.Outcome) (hos : os.val = [.Val a, .Val b]) :
    ∃ vs : alloc.vec.Vec Usize,
      eval.outcomes.strict heap os = ok (.Values vs, heap) ∧
      vs.deref = Array.to_slice (Array.make 2#usize [a,b]) := by
  have hall : ∀ o ∈ os.val, S1IsVal o = true := by simp [hos, S1IsVal]
  obtain ⟨r, hr, h⟩ := spec_imp_exists (s1_all_val os)
  obtain ⟨vs, hv, hvs⟩ := spec_imp_exists (s1_strict_loop os (alloc.vec.Vec.new Usize) 0#usize
    (by simp) (by simp [alloc.vec.Vec.new]) (by simpa using hall))
  refine ⟨vs, by simp only [eval.outcomes.strict, hr, h.mpr hall, bind_ok, ↓reduceIte, hv], ?_⟩
  apply Slice.ext
  simpa [alloc.vec.Vec.deref, Array.make, Array.to_slice, hos, alloc.vec.Vec.new, S1ValOf] using hvs

open Lemma.Link.HeapSpec in
/-- The two direct reads and the stack pair give the strict phase in order,
including repeated operands, the first miss and combined violations. -/
theorem prim_inputs_eq (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (place : eval.outcome.Place) (op : ir.syntax.Op) (es : Slice Usize)
    (reads : alloc.vec.Vec eval.outcome.Place)
    (hreads : eval.reads.places_of place.frame es = ok reads) :
    eval.steps.step_prim ctx heap memo place op es = F1Phase memo reads heap
      (fun h vs => eval.outcomes.prim_out ctx h place.frame op vs.deref) := by
  unfold eval.steps.step_prim eval.steps.prim_inputs F1Phase
  by_cases h : Slice.len es = 2#usize
  · have hlen : es.val.length = 2 := by
      have := congrArg UScalar.val h
      simpa using this
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hlen
    let p : eval.outcome.Place := ⟨place.frame, x⟩
    let q : eval.outcome.Place := ⟨place.frame, y⟩
    have hr : reads.val = [p,q] := by
      obtain ⟨rs, hrs, hv⟩ := spec_imp_exists (f1_places_of place.frame es)
      rw [hreads] at hrs
      rw [Result.ok_injective hrs]
      rw [hv, hxy]
      rfl
    have hpair : eval.copies.two_places p q = ok reads := by
      obtain ⟨rs, hrs, hv⟩ := spec_imp_exists (s1_two_places p q)
      rw [hrs, alloc.vec.Vec.ext rs reads (hv.trans hr.symm)]
    have hx := slice_index_ok (v := es) (u := 0#usize) (x := x) (by simp [hxy])
    have hy := slice_index_ok (v := es) (u := 1#usize) (x := y) (by simp [hxy])
    rw [gather_two memo _ p q (by simpa [s1_deref_val] using hr)]
    simp only [h, ↓reduceIte, hx, hy, bind_ok, Std.bind_assoc]
    congr 1; funext a
    cases a with
    | none => simp only [bind_ok, p]
    | some a =>
      simp only [Std.bind_assoc]
      congr 1; funext b
      cases b with
      | none => simp only [bind_ok, q]
      | some b =>
        dsimp [p, q] at hpair
        obtain ⟨os, ho, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
          (alloc.vec.Vec.new eval.outcome.Outcome) a (by simp [alloc.vec.Vec.new]; scalar_tac))
        obtain ⟨os', ho', hv'⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os b
          (by simp [hv, alloc.vec.Vec.new]; scalar_tac))
        have hv2 : os'.deref.val = [a,b] := by simp [hv', hv, alloc.vec.Vec.new]
        have hs : Array.to_slice (Array.make 2#usize [a,b]) = os'.deref :=
          Slice.ext _ _ hv2.symm
        simp only [hpair, ho, ho', bind_ok, uncurry_apply_pair]
        cases a with
        | Val x =>
          cases b with
          | Val y =>
            obtain ⟨vs, hvv, heq⟩ := strict_pair_values heap x y _ hv2
            simp only [hvv, bind_ok, uncurry_apply_pair, heq, lift, Std.bind_assoc]
            congr 1; funext z; rcases z with ⟨r,h⟩; cases r <;> simp only [uncurry_apply_pair, bind_ok]
          | Violation y =>
            simp only [lift, bind_ok, hs, eval.steps.strict_prim, Std.bind_assoc]
            congr 1; funext z; rcases z with ⟨r,h⟩; cases r <;> simp only [uncurry_apply_pair, bind_ok]
            congr 1; funext w; rcases w with ⟨out,h2⟩; cases out <;> simp only [uncurry_apply_pair, bind_ok]
        | Violation x =>
          simp only [lift, bind_ok, hs, eval.steps.strict_prim, Std.bind_assoc]
          congr 1; funext z; rcases z with ⟨r,h⟩; cases r <;> simp only [uncurry_apply_pair, bind_ok]
          congr 1; funext w; rcases w with ⟨out,h2⟩; cases out <;> simp only [uncurry_apply_pair, bind_ok]
  · simp only [h, ↓reduceIte, hreads, bind_ok, Std.bind_assoc]
    congr 1; funext g
    cases g with
    | Need p => simp only [bind_ok]
    | Got os =>
      simp only [bind_ok, uncurry_apply_pair, eval.steps.strict_prim, Std.bind_assoc]
      congr 1; funext z; rcases z with ⟨r,h⟩; cases r <;> simp only [uncurry_apply_pair, bind_ok]
      congr 1; funext w; rcases w with ⟨out,h2⟩; cases out <;> simp only [uncurry_apply_pair, bind_ok]

theorem f1_prim_exec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (o : ir.syntax.Op) (v : alloc.vec.Vec Usize)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Prim o v))
    (reads : alloc.vec.Vec eval.outcome.Place)
    (hreads : eval.reads.places_of place.frame (alloc.vec.Vec.deref v) = ok reads) :
    eval.steps.step ctx heap memo place 0#usize = F1Phase memo reads heap
      (fun h vs => eval.outcomes.prim_out ctx h place.frame o (alloc.vec.Vec.deref vs)) := by
  unfold eval.steps.step
  rw [f1_node_index ctx place _ hn]
  simp only [bind_ok]
  exact prim_inputs_eq ctx heap memo place o _ reads hreads

/-- The rule of `prim`. -/
theorem f1_stepAt_prim {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {op : Op} {xs : List Expr} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.prim op xs))
    (hE : StepSide c (Memo.ofEntries es) ⟨Φ, .prim op xs⟩) :
    F1Body ctx heap c memo es place ⟨Φ, .prim op xs⟩ (fun _ _ => 16) 16 := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hroomE := henv.2.2.2.2.2.2.2.1
  have hroom : heap.cells.val.length + 16 < Usize.max := by unfold HeapRoom at hroomE; omega
  have h2 : 2 * nameLimit < Usize.max := by unfold HeapRoom at hroomE; unfold nameLimit; omega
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
      (fun h vs => eval.outcomes.prim_out ctx h place.frame o (alloc.vec.Vec.deref vs)) ?_ ?_ ?_ ?_
    · intro os' vals hg hvals
      exact hE.prim _ _ rfl os' vals hg hvals
    · exact f1_prim_exec ctx heap memo place o v hn reads hreads
    · intro vs xs' hvs hside
      have hvs' := f1_vals_of hvs
      obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
        (prim_out_spec hp henv.2.1.2.2.2.2 henv.2.1.1 hwf henv.2.2.2.1 (f1_env_small henv) (by omega) h2 hfr o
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
