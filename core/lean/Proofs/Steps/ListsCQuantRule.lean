module
public import Proofs.Steps.ListsCFindRule

/-! Package S3 (part C): the rule of `any` and `all` (`step_quantifier`) refines `StepAt`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- The operator of the rule: `any` (absorbing `true`) or `all` (absorbing `false`). -/
def QOp (b : Bool) (op le ce : Expr) : Prop :=
  (b = true ∧ op = .any le ce) ∨ (b = false ∧ op = .all le ce)

/-- What the rule of `any` and `all` reads and gives, as a function of the memo: the list operand,
then the conditions of its elements up to the first that decides, and the junction of them. -/
noncomputable def quantStepScan (M : Memo) (b : Bool) (op : Expr) (Φ : Frame) (le ce : Expr) :
    Scan :=
  match M ⟨Φ, le⟩ with
  | none => .need ⟨Φ, le⟩
  | some (.violation ss hs) => .done [⟨Φ, le⟩] (.violation ss hs)
  | some (.val x) =>
    match x.asList? with
    | none => .stuck
    | some ts =>
      match quantScan M b op Φ ce 1 ts with
      | .need q => .need q
      | .done rs os =>
        match junction b os with
        | some o => .done (⟨Φ, le⟩ :: rs) o
        | none => .stuck

theorem quant_step_mk {c : Ctx} {M : Memo} {b : Bool} {op : Expr} {Φ : Frame} {le ce : Expr}
    (hq : QOp b op le ce) {v : Value} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    {o : Outcome} (hl : M ⟨Φ, le⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hg : GetJunction M b (elemPlaces op Φ ce 1 ts) rs os) (ho : junction b os = some o) :
    Step c M ⟨Φ, op⟩ (⟨Φ, le⟩ :: rs) o := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← elementPlaces_eq] at hg
    exact Step.any hl hv hg ho
  · rw [← elementPlaces_eq] at hg
    exact Step.all hl hv hg ho

theorem quant_step_none {c : Ctx} {M : Memo} {b : Bool} {op : Expr} {Φ : Frame} {le ce : Expr}
    (hq : QOp b op le ce) {o : Outcome} (hl : M ⟨Φ, le⟩ = some o) (hn : o.NoValue) :
    Step c M ⟨Φ, op⟩ [⟨Φ, le⟩] o := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Step.anyNone hl hn
  · exact Step.allNone hl hn

theorem quant_step_inv {c : Ctx} {M' : Memo} {b : Bool} {op : Expr} {Φ : Frame} {le ce : Expr}
    (hq : QOp b op le ce) {rs' : List Place} {o' : Outcome} (h : Step c M' ⟨Φ, op⟩ rs' o') :
    (∃ v ts rs os, M' ⟨Φ, le⟩ = some (.val v) ∧ v.asList? = some ts ∧
      GetJunction M' b (elemPlaces op Φ ce 1 ts) rs os ∧ junction b os = some o' ∧
      rs' = ⟨Φ, le⟩ :: rs) ∨
    (M' ⟨Φ, le⟩ = some o' ∧ o'.NoValue ∧ rs' = [⟨Φ, le⟩]) := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases h with
    | any hl hv hg ho =>
      rw [elementPlaces_eq] at hg
      exact Or.inl ⟨_, _, _, _, hl, hv, hg, ho, rfl⟩
    | anyNone hl hn => exact Or.inr ⟨hl, hn, rfl⟩
  · cases h with
    | all hl hv hg ho =>
      rw [elementPlaces_eq] at hg
      exact Or.inl ⟨_, _, _, _, hl, hv, hg, ho, rfl⟩
    | allNone hl hn => exact Or.inr ⟨hl, hn, rfl⟩

theorem quantStepScan_sound {M : Memo} {c : Ctx} {b : Bool} {op : Expr} {Φ : Frame}
    {le ce : Expr} (hq : QOp b op le ce) {rs : List Place} {o : Outcome}
    (h : quantStepScan M b op Φ le ce = .done rs o) : Step c M ⟨Φ, op⟩ rs o := by
  unfold quantStepScan at h
  cases hm : M ⟨Φ, le⟩ with
  | none => simp [hm] at h
  | some o0 =>
    cases o0 with
    | violation ss hs =>
      simp only [hm, Scan.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact quant_step_none hq hm (by intro v hv; cases hv)
    | val x =>
      cases ha : x.asList? with
      | none => simp [hm, ha] at h
      | some ts =>
        cases hr : quantScan M b op Φ ce 1 ts with
        | need q => simp [hm, ha, hr] at h
        | done rs1 os1 =>
          cases hj : junction b os1 with
          | none => simp [hm, ha, hr, hj] at h
          | some o1 =>
            simp only [hm, ha, hr, hj, Scan.done.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact quant_step_mk hq hm ha (quantScan_gets ts 1 rs1 os1 hr) hj

theorem quantStepScan_complete {c : Ctx} {M M' : Memo} {b : Bool} {op : Expr} {Φ : Frame}
    {le ce : Expr} (hq : QOp b op le ce) {rs' : List Place} {o' : Outcome}
    (hext : ∀ x v, M x = some v → M' x = some v) (h : Step c M' ⟨Φ, op⟩ rs' o') :
    quantStepScan M b op Φ le ce = .done rs' o' ∨
      ∃ q pre post, quantStepScan M b op Φ le ce = .need q ∧ rs' = pre ++ q :: post ∧
        M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  rcases quant_step_inv hq h with ⟨v, ts, rs, os, hl, hv, hg, ho, rfl⟩ | ⟨hl, hn, rfl⟩
  · cases hm : M ⟨Φ, le⟩ with
    | none =>
      right
      exact ⟨_, [], _, by simp [quantStepScan, hm], rfl, hm, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm
      rw [hl] at h1
      cases h1
      rcases quantScan_complete ts 1 rs os hext hg with h2 | ⟨q, pre, post, h2, h3, h4, h5⟩
      · left
        simp [quantStepScan, hm, hv, h2, ho]
      · right
        refine ⟨q, ⟨Φ, le⟩ :: pre, post, ?_, by simp [h3], h4, ?_⟩
        · simp [quantStepScan, hm, hv, h2]
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · rw [hm]; simp
          · exact h5 r hr
  · cases hm : M ⟨Φ, le⟩ with
    | none =>
      right
      exact ⟨_, [], [], by simp [quantStepScan, hm], rfl, hm, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm
      rw [hl] at h1
      cases h1
      cases o' with
      | val v => exact absurd rfl (hn v)
      | violation ss hs => left; simp [quantStepScan, hm]

theorem lc_pureEnv {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    PureEnv ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2,
    hE.2.1.2.2.2.2⟩

/-- What `step_quantifier` does is `quantStepScan`. -/
theorem step_quantifier_corr {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {L : Limits} {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (l cond : Usize) (b : Bool) (Φ : Frame) (op le ce : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le)
    (hc : ExprRep ctx.program.exprs.nodes.val cond.val ce)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op) :
    (quantStepScan (Memo.ofEntries es) b op Φ le ce = .stuck ∧
      ∃ e, eval.steps_lists.step_quantifier heap memo place { l, expr := cond } b 0#usize = .fail e) ∨
    eval.steps_lists.step_quantifier heap memo place { l, expr := cond } b 0#usize ⦃ r =>
      ScanPost ctx.program.exprs.nodes.val heap []
        (quantStepScan (Memo.ofEntries es) b op Φ le ce) r ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := lc_parts hE
  have hroom := listRoom_of_env hE
  have hlo := list_operand_spec heap memo es place.frame l Φ le hmemo hwf hprog hΦ hl hroom
  unfold eval.steps_lists.step_quantifier
  rcases hlo with ⟨v, hv, hn, e, he⟩ | hlo
  · left
    exact ⟨by simp [quantStepScan, hv, hn], e, by simp [he]⟩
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
        refine (spec_ok _).mpr ?_
        show ScanPost _ heap [] _ (eval.outcome.Stepped.Need p 0#usize, heap)
        simp only [quantStepScan, hm]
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
          obtain ⟨rv, hrv, hrv'⟩ := spec_imp_exists (lc_one_read_spec p)
          simp only [hrv, Std.bind_ok]
          refine (spec_ok _).mpr ?_
          show ScanPost _ heap [] _ (eval.outcome.Stepped.Done rv o, heap)
          simp only [quantStepScan, hm]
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
          have hloop := quant_loop hE place { v, n } { l, expr := cond } b Φ op ce x ts hΦ hop hc
            hx hts hn h30 ts.length 0#usize (by simp) (by simp)
          obtain ⟨⟨r, heap2⟩, hrj, hjp⟩ := spec_imp_exists hloop
          simp only [hrj, Std.bind_ok, uncurry]
          have h0 : (0#usize).val = 0 := rfl
          simp only [h0, List.drop_zero, Nat.zero_add] at hjp
          right
          cases r with
          | Err qk =>
            obtain ⟨q, k⟩ := qk
            simp only []
            cases hsc : quantScan (Memo.ofEntries es) b op Φ ce 1 ts with
            | done rs os => rw [hsc] at hjp; exact hjp.elim
            | need q0 =>
              rw [hsc] at hjp
              obtain ⟨hg, hrep, -⟩ := hjp
              refine (spec_ok _).mpr ?_
              show ScanPost _ heap [] _ (eval.outcome.Stepped.Need q k, heap2)
              simp only [quantStepScan, hm, hts, hsc]
              exact ⟨hg, hrep⟩
          | Ok stop =>
            simp only []
            cases hsc : quantScan (Memo.ofEntries es) b op Φ ce 1 ts with
            | need q0 => rw [hsc] at hjp; exact hjp.elim
            | done rs os =>
              rw [hsc] at hjp
              obtain ⟨hh, hstop⟩ := hjp
              simp only at hh hstop
              subst heap2
              obtain ⟨hrs, hgets⟩ := quantScan_done_places ts 1 rs os hsc
              rw [← elementPlaces_eq] at hrs
              have hlen := quantScan_len ts 1 rs os hsc
              have hall : ∀ j (hj : j < ts.length), j < stop.val →
                  Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
                intro j hj hjs
                apply s1_gets_mem hgets
                rw [hrs]
                have hjl : j < ((elementPlaces op Φ ts ce).take rs.length).length := by
                  rw [List.length_take, lb_elementPlaces_length]; omega
                have := List.getElem_mem hjl
                rw [List.getElem_take] at this
                have hg := lb_elementPlaces_get op Φ ts ce j hj
                rw [List.getElem?_eq_getElem (by rw [lb_elementPlaces_length]; exact hj)] at hg
                rw [Option.some.inj hg] at this
                exact this
              obtain ⟨⟨⟨tsr, rds, ods⟩, heap3⟩, hre, hpost⟩ := spec_imp_exists
                (lb_element_reads_spec heap memo es place v stop cond Φ op ce x ts hmemo hwf hprog
                  hroom hΦ hop hc hx hts (by omega) h30 hall)
              obtain ⟨hh3, -, hrds, os', hods, hgets'⟩ := hpost
              subst heap3
              have hrs' : (elementPlaces op Φ ts ce).take stop.val = rs := by
                rw [hstop, Nat.zero_add]; exact hrs.symm
              rw [hrs'] at hrds hgets'
              have hos : os' = os := s1_gets_fun hgets' hgets
              subst os'
              simp only [hre, Std.bind_ok, uncurry]
              obtain ⟨rv, hrv, hrv'⟩ := spec_imp_exists (lc_one_read_spec p)
              simp only [hrv, Std.bind_ok]
              have hreadsP : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
                  rv.val [(⟨Φ, le⟩ : Place)] := by
                rw [hrv']; exact .cons hpp .nil
              have hcap : rv.val.length + rds.val.length ≤ Usize.max := by
                have h1 := hroom.1
                have h2 := hrds.length_eq
                have h3 := quantScan_len ts 1 rs os hsc
                have h4 := hreadsP.length_eq
                simp only [List.length_singleton] at h2 h4
                omega
              have hloop2 : eval.steps_lists.step_quantifier_loop rds rv 0#usize ⦃ r =>
                  r.val = rv.val ++ rds.val ⦄ := by
                unfold eval.steps_lists.step_quantifier_loop
                exact lcPushBody_loop_spec rds rv.val rv 0#usize (by simp) hcap (by simp)
              obtain ⟨reads1, hl1, hr1'⟩ := spec_imp_exists hloop2
              obtain ⟨o, heap3, hj, hext, hwf3, hlen3, hsm3, hrep⟩ := pure_junction_room ctx heap c b
                (alloc.vec.Vec.deref ods) ([] ++ os) (lc_pureEnv hE) hE.2.2.2.2.2.2.2.1
                (by rw [deref_val]; exact hods)
              simp only [hl1, hj, Std.bind_ok]
              refine (spec_ok _).mpr ?_
              cases hjn : Ir.junction b ([] ++ os) with
              | none => rw [hjn] at hrep; exact hrep.elim
              | some o1 =>
                rw [hjn] at hrep
                have hjn' : junction b os = some o1 := by simpa using hjn
                show ScanPost _ heap [] _ (eval.outcome.Stepped.Done reads1 o, heap3)
                simp only [quantStepScan, hm, hts, hsc, hjn']
                refine ⟨⟨hext, hwf3, ?_, fun _ => hsm3⟩, ?_, hrep⟩
                · show heap3.cells.val.length ≤ heap.cells.val.length + 3
                  omega
                rw [hr1']
                have := placesMono hext (List.rel_append hreadsP hrds)
                simpa using this

/-- The rule of `any` and `all`. -/
theorem stepAt_anyAll : StepRefines.anyAll := by
  rintro ctx heap c L memo es place π hE hpl hfam - - -
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  cases e <;> simp only [Fam.anyAll] at hfam
  case any le ce =>
    have hop' := hop
    cases hop
    rename_i a b hn hle hce
    rw [step_eq_any hn]
    exact lc_body_of_scan hE ⟨Φ, .any le ce⟩ _
      (quantStepScan (Memo.ofEntries es) true (.any le ce) Φ le ce)
      (step_quantifier_corr hE place a b true Φ (.any le ce) le ce hΦ hle hce hop')
      (fun rs o h => quantStepScan_sound (Or.inl ⟨rfl, rfl⟩) h)
      (fun M' rs' o' hext hstep => quantStepScan_complete (Or.inl ⟨rfl, rfl⟩) hext hstep)
  case all le ce =>
    have hop' := hop
    cases hop
    rename_i a b hn hle hce
    rw [step_eq_all hn]
    exact lc_body_of_scan hE ⟨Φ, .all le ce⟩ _
      (quantStepScan (Memo.ofEntries es) false (.all le ce) Φ le ce)
      (step_quantifier_corr hE place a b false Φ (.all le ce) le ce hΦ hle hce hop')
      (fun rs o h => quantStepScan_sound (Or.inr ⟨rfl, rfl⟩) h)
      (fun M' rs' o' hext hstep => quantStepScan_complete (Or.inr ⟨rfl, rfl⟩) hext hstep)

end Lemma.Link.Lists
