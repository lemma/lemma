module
public import Proofs.Steps.GrowStrict
public import Proofs.Steps.StepJunction
public import Proofs.Steps.PureJunctionMain

/-! The cells of `and` and `or` (`StepRefinesGrow.junction`), relative to the objects
of their outcome: `junction_reads` takes the heap unchanged, and `junction` interns the boolean
(`value_bool`) or the violation of the operands (`combined`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)

/-- **`junction` interns the objects of its outcome and nothing else.** -/
theorem junction_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (Φ : Frame)
    (b : Bool) (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : PureEnv ctx heap c)
    (hroom : S1Room heap)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os') :
    ∀ o heap', eval.outcomes.junction heap b os = .ok (o, heap') → ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (Ir.junction b os'), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  obtain ⟨_, hwe, hwf, _, _, hsm, -⟩ := henv
  have hroom' : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.slack; omega
  obtain ⟨P, hP⟩ := s1_pred_of_rep (R := OutcomeRep ctx.program.exprs.nodes.val heap)
    (fun a x y hx hy => Lists.outcomeFun hx hy) (fun x => x.IsBool b)
  have hPall : ∀ o ∈ os.val, eval.outcomes.is_bool heap b o = ok (P o) := by
    intro o ho
    obtain ⟨x, hx⟩ := s1_forall₂_mem h ho
    rw [s1_is_bool heap hx, hP o x hx]
  obtain ⟨absorbed, hab, habs⟩ := s1_spec_exists
    (s1_junction_loop heap os b P hPall false 0#usize (by simp))
  have hany : (os.val.any P) = os'.any (Outcome.IsBool b) :=
    s1_forall₂_any hP h
  intro o heap' hrun S hS
  unfold eval.outcomes.junction at hrun
  rw [hab] at hrun
  simp only [bind_ok] at hrun
  by_cases hA : absorbed = true
  · have hex : os'.any (Outcome.IsBool b) = true := by
      rw [← hany]
      obtain ⟨o, ho, hpo⟩ := (by simpa using habs.mp hA : ∃ o ∈ os.val, P o = true)
      exact List.any_eq_true.mpr ⟨o, ho, hpo⟩
    obtain ⟨v, heap1, hv, hint, hrep⟩ := s1_value_bool hwf hroom' b
    simp only [hA, ↓reduceIte, hv, bind_ok] at hrun
    have e := congrArg Prod.snd (s1_ok_inj hrun)
    simp only at e
    subst e
    exact grow_of_interned hint (o := .val (.bool b)) hrep
      (hS _ (by simp [Ir.junction, hex, optObjs, outObjs, operandObjs]))
  · have hnot : os'.any (Outcome.IsBool b) = false := by
      rw [← hany]
      by_contra hcon
      apply hA
      apply habs.mpr
      have : os.val.any P = true := by simpa using hcon
      obtain ⟨o, ho, hpo⟩ := List.any_eq_true.mp this
      exact Or.inr ⟨o, by simpa using ho, hpo⟩
    obtain ⟨bv, hbk, hb⟩ := s1_spec_exists (s1_all_val os)
    simp only [hA, Bool.false_eq_true, ↓reduceIte, hbk, bind_ok] at hrun
    by_cases hbb : bv = true
    · have hall : os'.all Outcome.IsVal = true := (s1_isval_rep h).mp (hb.mp hbb)
      obtain ⟨v, heap1, hv, hint, hrep⟩ := s1_value_bool hwf hroom' (decide (¬ b = true))
      simp only [hbb, ↓reduceIte, hv, bind_ok] at hrun
      have e := congrArg Prod.snd (s1_ok_inj hrun)
      simp only at e
      subst e
      have hj : Ir.junction b os' = some (.val (.bool (decide (¬ b = true)))) := by
        have : (!b) = decide (¬ b = true) := by cases b <;> rfl
        rw [← this]
        simp [Ir.junction, hnot, hall]
      exact grow_of_interned hint (o := .val (.bool (decide (¬ b = true)))) hrep
        (hS _ (by rw [hj]; simp [optObjs, outObjs, operandObjs]))
    · have hnotall : ¬ os'.all Outcome.IsVal = true :=
        fun h' => hbb (hb.mpr ((s1_isval_rep h).mpr h'))
      obtain ⟨r, heap1, hr, hg⟩ := s1_spec_exists_pair (s1_combined_grow hwf hroom' os h)
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hrun
      rw [hr, bind_ok] at hrun
      cases r with
      | none => simp at hrun
      | some o1 =>
        have e := congrArg Prod.snd (s1_ok_inj hrun)
        simp only at e
        subst e
        refine hg S fun x hx => hS x ?_
        have hj : Ir.junction b os' = Outcome.combined os' := by
          simp only [Ir.junction, hnot, Bool.false_eq_true, ↓reduceIte, hnotall]
        rw [hj]
        cases hh : Outcome.combined os' with
        | none => rw [hh] at hx; simp [srcsOf] at hx
        | some oo =>
          rw [hh] at hx
          exact srcsOf_sub_outObjs c Φ oo x hx

/-- The rules of `and` and `or`. -/
theorem junction_rule_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (b : Bool) (v : alloc.vec.Vec Usize) (xs : List Expr)
    (hexp : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep ctx.program.exprs.nodes.val x.val e)
      v.val xs)
    {π : Place} (hπ : π.frame = Φ)
    (hnode : eval.steps.step ctx heap memo place 0#usize =
      eval.steps.junction_at heap memo place b (alloc.vec.Vec.deref v) 0#usize)
    (hrule : ∀ M rs os o, GetJunction M b (xs.map fun e => (⟨Φ, e⟩ : Place)) rs os →
      junction b os = some o → Step c M π rs o) :
    ∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      ∀ S : List SObj, (∀ x ∈ stepObjs c (Memo.ofEntries es) π, x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have penv := s1_penv henv
  obtain ⟨places, hplaces, hpl⟩ := s1_spec_exists (s1_places_of place.frame (alloc.vec.Vec.deref v))
  rw [s1_deref_val] at hpl
  have hps : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) places.val
      (xs.map fun e => (⟨Φ, e⟩ : Place)) := by rw [hpl]; exact s1_places_rep hfr hexp
  set ps' := xs.map fun e => (⟨Φ, e⟩ : Place) with hps'
  obtain ⟨r, hr, hrel⟩ := s1_spec_exists (s1_junction_loop_reads hwf hwe hm
    (alloc.vec.Vec.deref places) (by simpa [s1_deref_val] using hps) b)
  have scan := junction_scan hwf hwe hm place.frame b v.deref (ps := ps')
    (by rw [s1_deref_val]; exact s1_places_rep hfr hexp) 0#usize (by simp)
  change JunctionScan _ _ _ _ _ _ _ (JS (Memo.ofEntries es) b ps').2.2 at scan
  have hexec : ∀ r0, eval.steps.junction_reads heap memo (alloc.vec.Vec.deref places) b = ok r0 →
      eval.steps.step_junction heap memo place b v.deref = (do
        match r0 with
        | .Ok p =>
          let (reads, os) := p
          let (o, heap1) ← eval.outcomes.junction heap b (alloc.vec.Vec.deref os)
          ok (.Done reads o, heap1)
        | .Err p => ok (.Need p 0#usize, heap)) := by
    intro r0 h0
    unfold eval.steps.step_junction
    rw [hplaces]
    simp only [bind_ok]
    rw [h0]
    simp only [bind_ok]
    cases r0 with
    | Ok p => obtain ⟨reads, os⟩ := p; simp
    | Err p => rfl
  intro s heap' hstep S hS
  cases r with
  | Ok p =>
    obtain ⟨reads, os⟩ := p
    obtain ⟨rs, os', hJ0⟩ : ∃ rs os', JFl (Memo.ofEntries es) b ps' [] [] false 0 = .ok rs os' := by
      cases hh : JFl (Memo.ofEntries es) b ps' [] [] false 0 <;> simp_all [JRel]
    rw [hJ0] at hrel
    obtain ⟨-, hr2⟩ := hrel
    have hgj := s1_js_ok _ b ps' rs os' (s1_jfl_ok hJ0)
    obtain ⟨o, heap1, hj, -⟩ := pure_junction_room ctx heap c b
      (alloc.vec.Vec.deref os) os' penv penv.2.2.2.2.1 (by rw [s1_deref_val]; exact hr2)
    have hex : eval.steps.step ctx heap memo place 0#usize = ok (.Done reads o, heap1) := by
      rw [s1_jfl_ok hJ0] at scan
      change eval.steps.junction_missing heap memo place.frame b v.deref 0#usize = ok none at scan
      rw [hnode]
      simp only [eval.steps.junction_at, scan, bind_ok, hexec _ hr, hj, uncurry_apply_pair]
    rw [hex] at hstep
    have e := congrArg Prod.snd (s1_ok_inj hstep)
    simp only at e
    subst e
    refine junction_grow ctx heap c Φ b (alloc.vec.Vec.deref os) os' penv penv.2.2.2.2.1
      (by rw [s1_deref_val]; exact hr2) o _ hj S fun x hx => hS x ?_
    cases hjo : junction b os' with
    | none => rw [hjo] at hx; simp [optObjs] at hx
    | some o' =>
      rw [hjo] at hx
      rw [stepObjs_of_step (hrule _ _ os' o' hgj hjo), hπ]
      exact hx
  | Err p =>
    obtain ⟨π, hJ0⟩ : ∃ π, JFl (Memo.ofEntries es) b ps' [] [] false 0 = .err π := by
      cases hh : JFl (Memo.ofEntries es) b ps' [] [] false 0 <;> simp_all [JRel]
    obtain ⟨rs0, os0, hjs⟩ := s1_jfl_err hJ0
    rw [hjs] at scan
    obtain ⟨pending, k, hscan, hpending, _⟩ := scan
    have hex : eval.steps.step ctx heap memo place 0#usize = ok (.Need pending k, heap) := by
      simp only [hnode, eval.steps.junction_at, hscan, bind_ok, uncurry_apply_pair]
    rw [hex] at hstep
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj hstep)).symm

/-- **`StepRefinesGrow.junction`**: `and` and `or` add no cell besides the objects of their
outcome. -/
theorem stepGrow_junction : StepRefinesGrow.junction := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hfr, hex⟩ hfam - - - s heap' hstep S hS
  cases e with
  | and xs =>
    cases hex with
    | @and _ v _ hn he =>
      refine junction_rule_grow henv hfr false v xs (by simpa [ids, s1_forall₂_map_left] using he)
        rfl ?_ (fun M rs os o hg ho => Step.and hg ho) s heap' hstep S hS
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
  | or xs =>
    cases hex with
    | @or _ v _ hn he =>
      refine junction_rule_grow henv hfr true v xs (by simpa [ids, s1_forall₂_map_left] using he)
        rfl ?_ (fun M rs os o hg ho => Step.or hg ho) s heap' hstep S hS
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
  | _ => exact absurd hfam (by simp [Fam.junction])

end Lemma.Link
