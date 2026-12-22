module
public import Proofs.Steps.ListsCStep

/-! The rule of `find` (`step_find`) refines `StepAt`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- What the rule of `find` reads and gives, as a function of the memo: the list operand, then the
conditions of its elements. -/
noncomputable def findStepScan (M : Memo) (c : Ctx) (Φ : Frame) (le ce : Expr) : Scan :=
  match M ⟨Φ, le⟩ with
  | none => .need ⟨Φ, le⟩
  | some (.violation ss hs) => .done [⟨Φ, le⟩] (.violation ss hs)
  | some (.val x) =>
    match x.asList? with
    | none => .stuck
    | some ts => (findScan M c (.find le ce) Φ ce 1 ts).prepend ⟨Φ, le⟩

theorem findStepScan_sound {M : Memo} {c : Ctx} {Φ : Frame} {le ce : Expr} {rs : List Place}
    {o : Outcome} (h : findStepScan M c Φ le ce = .done rs o) :
    Step c M ⟨Φ, .find le ce⟩ rs o := by
  unfold findStepScan at h
  cases hm : M ⟨Φ, le⟩ with
  | none => simp [hm] at h
  | some o0 =>
    cases o0 with
    | violation ss hs =>
      simp only [hm, Scan.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.findNone hm (by intro v hv; cases hv)
    | val x =>
      cases ha : x.asList? with
      | none => simp [hm, ha] at h
      | some ts =>
        cases hr : findScan M c (.find le ce) Φ ce 1 ts with
        | need q => simp [hm, ha, hr, Scan.prepend] at h
        | stuck => simp [hm, ha, hr, Scan.prepend] at h
        | done rs1 o1 =>
          simp only [hm, ha, hr, Scan.prepend, Scan.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Step.find hm ha (findScan_finds ts 1 rs1 o1 hr)

theorem findStepScan_complete {c : Ctx} {M M' : Memo} {Φ : Frame} {le ce : Expr}
    {rs' : List Place} {o' : Outcome}
    (hext : ∀ x v, M x = some v → M' x = some v) (h : Step c M' ⟨Φ, .find le ce⟩ rs' o') :
    findStepScan M c Φ le ce = .done rs' o' ∨
      ∃ q pre post, findStepScan M c Φ le ce = .need q ∧ rs' = pre ++ q :: post ∧ M q = none ∧
        ∀ r ∈ pre, M r ≠ none := by
  cases h with
  | @find _ _ _ ts rs _ v hl hv hf =>
    cases hm : M ⟨Φ, le⟩ with
    | none =>
      right
      exact ⟨_, [], _, by simp [findStepScan, hm], rfl, hm, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm
      rw [hl] at h1
      cases h1
      rcases findScan_complete hext ts 1 rs o' hf with h2 | ⟨q, pre, post, h2, h3, h4, h5⟩
      · left
        simp [findStepScan, hm, hv, h2, Scan.prepend]
      · right
        refine ⟨q, ⟨Φ, le⟩ :: pre, post, ?_, by simp [h3], h4, ?_⟩
        · simp [findStepScan, hm, hv, h2, Scan.prepend]
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · rw [hm]; simp
          · exact h5 r hr
  | @findNone _ _ _ o hl hn =>
    cases hm : M ⟨Φ, le⟩ with
    | none =>
      right
      exact ⟨_, [], [], by simp [findStepScan, hm], rfl, hm, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm
      rw [hl] at h1
      cases h1
      cases o' with
      | val v => exact absurd rfl (hn v)
      | violation ss hs => left; simp [findStepScan, hm]

/-- What `step_find` does is `findStepScan`. -/
theorem step_find_corr {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (place : eval.outcome.Place) (l cond : Usize) (Φ : Frame) (le ce : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le)
    (hc : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val (.find le ce)) :
    (findStepScan (Memo.ofEntries es) c Φ le ce = .stuck ∧
      ∃ e, eval.steps_lists.step_find ctx heap memo place l cond 0#usize = .fail e) ∨
    eval.steps_lists.step_find ctx heap memo place l cond 0#usize ⦃ r =>
      ScanPost ctx.program.exprs.nodes.val heap [] (findStepScan (Memo.ofEntries es) c Φ le ce)
        r ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hroom := listRoom_of_env hE
  have hlo := list_operand_spec heap memo es place.frame l Φ le hmemo hwf hprog hΦ hl hroom
  unfold eval.steps_lists.step_find eval.steps_lists.try_step_find
  rcases hlo with ⟨v, hv, hn, e, he⟩ | hlo
  · left
    exact ⟨by simp [findStepScan, hv, hn], e, by simp [he]⟩
  · obtain ⟨⟨lr, heap1⟩, hr, hr2, hmatch⟩ := spec_imp_exists hlo
    simp only at hr2
    subst heap1
    simp only [hr, Std.bind_ok, uncurry]
    cases lr with
    | Need p =>
      right
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none =>
        rw [hm] at hmatch
        simp only [Std.bind_ok,uncurry]
        refine (spec_ok _).mpr ?_
        show ScanPost _ heap [] _ (eval.outcome.Stepped.Need p 0#usize, heap)
        simp only [findStepScan, hm]
        exact ⟨(Grew.refl hwf).mono (by omega), hmatch⟩
      | some om => rw [hm] at hmatch; cases om <;> exact hmatch.elim
    | Pass p o =>
      right
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | val x => rw [hm] at hmatch; exact hmatch.elim
        | violation ss hs =>
          rw [hm] at hmatch
          obtain ⟨rv, hrv, hrv'⟩ := direct_one_read p
          simp only [hrv, Std.bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
          refine (spec_ok _).mpr ?_
          show ScanPost _ heap [] _ (eval.outcome.Stepped.Done rv o, heap)
          simp only [findStepScan, hm]
          refine ⟨(Grew.refl hwf).mono (by omega), ?_, hmatch.2⟩
          rw [hrv']
          exact .cons hmatch.1 .nil
    | Elements p v n =>
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
        | val x =>
          rw [hm] at hmatch
          obtain ⟨hpp, hx, ts, hts, hn, h30⟩ := hmatch
          have hloop := find_loop hE place.frame place.expr cond v n p Φ (.find le ce) le ce x ts hΦ
            hop hc hx hts hn h30 hpp ts.length 0#usize (by simp) (by simp)
            (fun j _ hj => absurd hj (by simp))
          have hsc : findStepScan (Memo.ofEntries es) c Φ le ce =
              (findScan (Memo.ofEntries es) c (.find le ce) Φ ce (0 + 1) (ts.drop 0)).prepend
                ⟨Φ, le⟩ := by
            simp [findStepScan, hm, hts]
          rcases hloop with ⟨hst, e, he⟩ | hloop
          · left
            refine ⟨?_, e, by simp [he]⟩
            have h0 : (0#usize).val = 0 := rfl
            rw [h0] at hst
            rw [hsc, hst]
            rfl
          · right
            rw [hsc]
            obtain ⟨⟨step,out,⟨⟩⟩,call,post⟩ := spec_imp_exists hloop
            cases step with
            | Err _ => exact False.elim post
            | Ok st =>
              simp only [call,uncurry,bind_ok,spec_ok]
              apply scanPost_prepend (π := ⟨Φ, le⟩) (pre := [])
              simpa [FindPost] using post

/-- The rule of `find`. -/
theorem stepAt_find : StepRefines.find := by
  rintro ctx heap c memo es place π hE hpl hfam - - -
  obtain ⟨Φ, e⟩ := π
  cases e <;> simp only [Fam.find] at hfam
  rename_i le ce
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  have hop' := hop
  cases hop
  rename_i a b hn hle hce
  rw [step_eq_find hn]
  exact lc_body_of_scan hE ⟨Φ, .find le ce⟩ _ (findStepScan (Memo.ofEntries es) c Φ le ce)
    (step_find_corr hE place a b Φ le ce hΦ hle hce hop')
    (fun rs o h => findStepScan_sound h)
    (fun M' rs' o' hext hstep => findStepScan_complete hext hstep)

end Lemma.Link.Lists
