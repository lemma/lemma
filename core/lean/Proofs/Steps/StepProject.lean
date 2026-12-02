module
public import Proofs.Steps.StepName

/-! Package S1: the rule of `project` (`StepRefines.project`): the member of the instance that the
operand is, or the operand that is no value. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_two_places (p q : eval.outcome.Place) :
    eval.copies.two_places p q ⦃ r => r.val = [p, q] ⦄ := by
  unfold eval.copies.two_places
  step*

theorem s1_project_node (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (ej u : Usize) (ds : alloc.vec.Vec Usize) (t : ir.syntax.Ty)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Project ej u ds t)) :
    eval.steps.step ctx heap memo place = eval.steps.step_project ctx heap memo place ej u := by
  unfold eval.steps.step
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]

theorem s1_prefix_ext {nodes : List ir.program.Node} {heap heap1 : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hext : HeapExtends heap heap1)
    (hm : MemoRep nodes heap.cells.val memo es) : MemoRep nodes heap1.cells.val memo es :=
  HeapSpec.memoRep_mono (HeapSpec.NodesMono.of_prefix (List.prefix_refl _))
    (HeapSpec.CellsMono.of_prefix hext) hm

/-- The rule of `project`, for a heap with room. -/
theorem s1_stepAt_project {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} (henv : StepEnv ctx heap c L memo es)
    (hroom : S1Room heap)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.project e l ds ty)) :
    S1Body ctx heap c memo es place ⟨Φ, .project e l ds ty⟩ := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ hroom
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  cases hex with
  | @project _ ej u dsv tv _ _ _ _ hn he hl hs ht =>
    have hnode := s1_project_node ctx heap memo place ej u dsv tv hn
    have hopl : PlaceRep ctx.program.exprs.nodes.val heap.cells.val
        ({ place with expr := ej } : eval.outcome.Place) ⟨Φ, e⟩ := ⟨hfr, he⟩
    obtain ⟨r, hr, hrr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hopl)
    have hlu : u.val = l := hl.1
    cases r with
    | none =>
      have hM : Memo.ofEntries es ⟨Φ, e⟩ = none := by
        cases hh : Memo.ofEntries es ⟨Φ, e⟩ <;> simp_all [OptOutcomeRep]
      have hexec : eval.steps.step ctx heap memo place =
          ok (.Need { place with expr := ej }, heap) := by
        rw [hnode]; unfold eval.steps.step_project; rw [hr]; simp only [bind_ok]
      refine ⟨?_, ?_⟩
      · intro s' heap' h
        rw [hexec] at h
        have h' := s1_ok_inj h
        injection h' with h1 h2
        subst h1 h2
        exact ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, hopl⟩, by omega⟩
      · intro M' rs'' o'' hext hs' _
        cases hs' with
        | project he' hD hmm h' =>
          refine ⟨fun hc => absurd hM (hc ⟨Φ, e⟩ (by simp)), fun _ => ?_⟩
          exact ⟨_, heap, ⟨Φ, e⟩, hexec, hopl, [], _, rfl, hM, by simp⟩
        | projectNone he' hn' =>
          refine ⟨fun hc => absurd hM (hc ⟨Φ, e⟩ (by simp)), fun _ => ?_⟩
          exact ⟨_, heap, ⟨Φ, e⟩, hexec, hopl, [], [], rfl, hM, by simp⟩
    | some o1 =>
      obtain ⟨o_l, hMo, hor⟩ : ∃ o_l, Memo.ofEntries es ⟨Φ, e⟩ = some o_l ∧
          OutcomeRep ctx.program.exprs.nodes.val heap.cells.val o1 o_l := by
        cases hh : Memo.ofEntries es ⟨Φ, e⟩ <;> simp_all [OptOutcomeRep]
      cases hor with
      | @violation srcs ss hne hss =>
        obtain ⟨v1, hv1, hv1l⟩ := s1_spec_exists (s1_one_place { place with expr := ej })
        obtain ⟨cp, hcp, hcpl⟩ := s1_spec_exists (s1_copy_ids (alloc.vec.Vec.deref srcs))
        have hcpl' : cp.val = srcs.val := by rw [hcpl, s1_deref_val]
        have hexec : eval.steps.step ctx heap memo place = ok (.Done v1 (.Violation cp), heap) := by
          rw [hnode]; unfold eval.steps.step_project; rw [hr]
          simp only [bind_ok, hv1, hcp]
        have hdone : DoneRep ctx.program.exprs.nodes.val heap.cells.val v1 (.Violation cp)
            [⟨Φ, e⟩] (.violation ss hne) :=
          ⟨by rw [hv1l]; exact .cons hopl .nil, .violation hne (by simpa [ids, hcpl'] using hss)⟩
        refine ⟨?_, ?_⟩
        · intro s' heap' h
          rw [hexec] at h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          refine ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, _, hdone⟩, ?_⟩
          intro rs'' o'' hd
          have e1 := Lists.placesFun hd.1 hdone.1
          have e2 := Lists.outcomeFun hd.2 hdone.2
          subst e1 e2
          exact ⟨Step.projectNone hMo (by intro v hv; cases hv), by omega⟩
        · intro M' rs'' o'' hext hs' _
          have hM'o := hext _ _ hMo
          cases hs' with
          | project he' hD hmm h' => rw [hM'o] at he'; cases he'
          | projectNone he' hn' =>
            rw [hM'o] at he'
            cases he'
            refine ⟨fun _ => ⟨v1, _, heap, hexec, hdone⟩, fun hc => absurd ?_ hc⟩
            intro r hr'
            simp only [List.mem_singleton] at hr'
            subst hr'
            simp [hMo]
      | @val v x hvr =>
        by_cases hinst : ∃ I, x = .inst I
        · obtain ⟨I, rfl⟩ := hinst
          cases hvr with
          | @inst _ j' _ hc hj =>
            have hio := given_instance_of_value heap v j' hc
            obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hj
            obtain ⟨r', hr', hrr'⟩ := s1_spec_exists (given_member hp d u)
            have hdv : d.val = I.definition := hd.1
            by_cases hmem : ∃ D md, c.prog.definitions[I.definition]? = some D ∧
                D.member l = some md
            · obtain ⟨D, md, hD, hmd⟩ := hmem
              rw [hdv, hD] at hrr'
              simp only [hlu, hmd] at hrr'
              obtain ⟨m, hrm, hmr⟩ := hrr'
              subst hrm
              obtain ⟨f, heap1, hmf, hint, hfrep⟩ := s1_make_frame hwf hwe hroom' j' I hj
                (some u) (some l) hl
              have hwf1 := hint.2.1
              have hgrow : heap1.cells.val.length ≤ heap.cells.val.length + 16 := by
                have := hint.2.2.2.1; omega
              have hsmall := s1_small_of_interned (s1_env_small henv) hint
                (by simp [S1CellSmall, alloc.vec.Vec.new])
              have hext := hint.1
              have hm1 := s1_prefix_ext hext hm
              have hprep : PlaceRep ctx.program.exprs.nodes.val heap1.cells.val
                  ({ frame := f, expr := m.expr } : eval.outcome.Place)
                  ⟨I.frame l, md.expr⟩ := ⟨hfrep, hmr.2.2.2⟩
              have hopl1 := Lists.placeMono hext hopl
              obtain ⟨r4, hr4, hrr4⟩ := s1_spec_exists (s1_get_spec hwf1 hwe hm1 hprep)
              cases r4 with
              | none =>
                have hM4 : Memo.ofEntries es ⟨I.frame l, md.expr⟩ = none := by
                  cases hh : Memo.ofEntries es ⟨I.frame l, md.expr⟩ <;> simp_all [OptOutcomeRep]
                have hexec : eval.steps.step ctx heap memo place =
                    ok (.Need { frame := f, expr := m.expr }, heap1) := by
                  rw [hnode]; unfold eval.steps.step_project; rw [hr]
                  simp only [bind_ok, hio, hdef, hr']
                  unfold eval.cells.member_place
                  simp [hmf, hr4]
                refine ⟨?_, ?_⟩
                · intro s' heap' h
                  rw [hexec] at h
                  have h' := s1_ok_inj h
                  injection h' with h1 h2
                  subst h1 h2
                  exact ⟨hext, hwf1, hsmall, ⟨_, hprep⟩, hgrow⟩
                · intro M' rs'' o'' hext' hs' _
                  cases hs' with
                  | project he' hD' hmm h' =>
                    have hM'o := hext' _ _ hMo
                    rw [hM'o] at he'
                    have hji := Option.some.inj he'
                    injection hji with hji
                    injection hji with hji
                    subst hji
                    rw [hD] at hD'
                    cases hD'
                    rw [hmd] at hmm
                    cases hmm
                    refine ⟨fun hc => absurd hM4 (hc _ (by simp)), fun _ => ?_⟩
                    exact ⟨_, heap1, _, hexec, hprep, [⟨Φ, e⟩], [], rfl, hM4, by simp [hMo]⟩
                  | projectNone he' hn' =>
                    have hM'o := hext' _ _ hMo
                    rw [hM'o] at he'
                    cases he'
                    exact absurd rfl (hn' _)
              | some o5 =>
                obtain ⟨o', hM4, hor4⟩ : ∃ o', Memo.ofEntries es ⟨I.frame l, md.expr⟩ = some o' ∧
                    OutcomeRep ctx.program.exprs.nodes.val heap1.cells.val o5 o' := by
                  cases hh : Memo.ofEntries es ⟨I.frame l, md.expr⟩ <;> simp_all [OptOutcomeRep]
                obtain ⟨v2, hv2, hv2l⟩ := s1_spec_exists (s1_two_places { place with expr := ej }
                  { frame := f, expr := m.expr })
                obtain ⟨o6, ho6, rfl⟩ := s1_spec_exists (s1_copy_outcome o5)
                have hexec : eval.steps.step ctx heap memo place = ok (.Done v2 o6, heap1) := by
                  rw [hnode]; unfold eval.steps.step_project; rw [hr]
                  simp only [bind_ok, hio, hdef, hr']
                  unfold eval.cells.member_place
                  simp [hmf, hr4, hv2, ho6]
                have hdone : DoneRep ctx.program.exprs.nodes.val heap1.cells.val v2 o6
                    [⟨Φ, e⟩, ⟨I.frame l, md.expr⟩] o' :=
                  ⟨by rw [hv2l]; exact .cons hopl1 (.cons hprep .nil), hor4⟩
                refine ⟨?_, ?_⟩
                · intro s' heap' h
                  rw [hexec] at h
                  have h' := s1_ok_inj h
                  injection h' with h1 h2
                  subst h1 h2
                  refine ⟨hext, hwf1, hsmall, ⟨_, _, hdone⟩, ?_⟩
                  intro rs'' o'' hd'
                  have e1 := Lists.placesFun hd'.1 hdone.1
                  have e2 := Lists.outcomeFun hd'.2 hdone.2
                  subst e1 e2
                  exact ⟨Step.project hMo hD hmd hM4, by omega⟩
                · intro M' rs'' o'' hext' hs' _
                  cases hs' with
                  | project he' hD' hmm h' =>
                    have hM'o := hext' _ _ hMo
                    rw [hM'o] at he'
                    have hji := Option.some.inj he'
                    injection hji with hji
                    injection hji with hji
                    subst hji
                    rw [hD] at hD'
                    cases hD'
                    rw [hmd] at hmm
                    cases hmm
                    have := hext' _ _ hM4
                    rw [h'] at this
                    have ho := Option.some.inj this
                    subst ho
                    refine ⟨fun _ => ⟨v2, o6, heap1, hexec, hdone⟩, fun hc => absurd ?_ hc⟩
                    intro r hr'
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
                    rcases hr' with rfl | rfl
                    · simp [hMo]
                    · simp [hM4]
                  | projectNone he' hn' =>
                    have hM'o := hext' _ _ hMo
                    rw [hM'o] at he'
                    cases he'
                    exact absurd rfl (hn' _)
            · -- the member is not found: no rule applies, and the rule panics
              have hnone : r' = none := by
                rw [hdv] at hrr'
                cases hD : c.prog.definitions[I.definition]? with
                | none => rw [hD] at hrr'; exact hrr'
                | some D =>
                  cases hmd : D.member l with
                  | none => simp only [hD, hlu, hmd] at hrr'; exact hrr'
                  | some md => exact absurd ⟨D, md, hD, hmd⟩ hmem
              subst hnone
              refine ⟨?_, ?_⟩
              · intro s' heap' h
                rw [hnode] at h
                unfold eval.steps.step_project at h
                rw [hr] at h
                simp only [bind_ok, hio, hdef, hr'] at h
                exact absurd h (by simp)
              · intro M' rs'' o'' hext' hs' _
                have hM'o := hext' _ _ hMo
                cases hs' with
                | project he' hD' hmm h' =>
                  rw [hM'o] at he'
                  have hji := Option.some.inj he'
                  injection hji with hji
                  injection hji with hji
                  subst hji
                  exact absurd ⟨_, _, hD', hmm⟩ hmem
                | projectNone he' hn' =>
                  rw [hM'o] at he'
                  cases he'
                  exact absurd rfl (hn' _)
        · -- the operand is no instance: no rule applies, and the rule panics
          have hnot : ∀ j, ¬ (heap.cells.val[v.val]? = some (.Inst j)) := by
            intro j hcj
            cases hvr with
            | inst hc hj => exact hinst ⟨_, rfl⟩
            | _ => rename_i hcc; rw [hcc] at hcj; cases hcj
          have hio : eval.cells.instance_of_value heap v = ok none := by
            obtain ⟨c0, hc0⟩ : ∃ c0, heap.cells.val[v.val]? = some c0 := by
              have := Lists.value_lt hvr
              exact ⟨_, List.getElem?_eq_getElem this⟩
            exact given_instance_of_value_other heap v c0 hc0 (fun i hh => hnot i (by rw [hc0, hh]))
          refine ⟨?_, ?_⟩
          · intro s' heap' h
            rw [hnode] at h
            unfold eval.steps.step_project at h
            rw [hr] at h
            simp only [bind_ok, hio] at h
            exact absurd h (by simp)
          · intro M' rs'' o'' hext' hs' _
            have hM'o := hext' _ _ hMo
            cases hs' with
            | project he' hD' hmm h' =>
              rw [hM'o] at he'
              have hji := Option.some.inj he'
              injection hji with hji
              exact absurd ⟨_, hji⟩ hinst
            | projectNone he' hn' =>
              rw [hM'o] at he'
              cases he'
              exact absurd rfl (hn' _)

/-- The rule of `project`, for a heap with room. -/
theorem stepAt_project_room : S1StepAt Fam.project := by
  rintro ctx heap c L memo es place π henv hroom hπ hfam - -
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | project e l ds ty => exact s1_stepAt_project henv hroom hfr hex
  | _ => exact absurd hfam (by simp [Fam.project])

end Lemma.Link
