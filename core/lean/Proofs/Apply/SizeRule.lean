module
public import Proofs.Apply.Size
public import Proofs.Steps.StepName

/-! Package R4: the rule of `sizeOf` (`StepRefines.unitSize`, the size half). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists Lemma.Link.F1

theorem size_exec_prefix (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (m u j d : Usize)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.SizeOf m u))
    (hb : eval.units.is_size_frame heap place.frame = ok true)
    (hfi : eval.cells.frame_instance heap place.frame = ok j)
    (hdef : eval.cells.instance_definition heap j = ok d) :
    eval.steps.step ctx heap memo place =
      (do
        let o ← eval.context.Ctx.size_row ctx d m u
        match o with
        | none => fail Error.panic
        | some e =>
          let o1 ← eval.reads.get memo { place with expr := e }
          match o1 with
          | none => ok (eval.outcome.Stepped.Need { place with expr := e }, heap)
          | some oe =>
            let oe1 ← eval.copies.copy_outcome oe
            let (out, heap1) ← eval.units.size_out ctx heap place.frame m u oe1
            match out with
            | none => fail Error.panic
            | some o2 =>
              let v ← eval.copies.one_place { place with expr := e }
              ok (eval.outcome.Stepped.Done v o2, heap1)) := by
  unfold eval.steps.step
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]
  unfold eval.steps.step_size_of
  rw [hb]
  simp only [bind_ok, massert, ite_true, hfi, hdef]
  rfl


theorem rule_sizeOf {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {ml ul : Nat} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.sizeOf ml ul)) :
    S1Body ctx heap c memo es place ⟨Φ, .sizeOf ml ul⟩ := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hW : WfProgram ctx.program := henv.2.1.1
  have hroomE := henv.2.2.2.2.2.2.2.1
  unfold HeapRoom at hroomE
  have hsm := s1_env_small henv
  cases hex with
  | @sizeOf i m u ml' ul' hn hm' hu' =>
    obtain ⟨b, hb, hbs⟩ := s1_spec_exists (is_size_frame_spec hfr)
    obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hfr
    obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
    obtain ⟨r, hr, hr1, hr2⟩ := s1_spec_exists (size_row_char hp d m u)
    have hfail : ∀ (x : Result (eval.outcome.Stepped × eval.heap.Heap)) (e : Error),
        x = fail e → ∀ s heap', x ≠ ok (s, heap') := by
      intro x e hx s heap' h
      rw [hx] at h
      exact absurd h (by simp)
    by_cases hbt : b = true
    · subst hbt
      have hΦ0 : Φ = Φ.instance.sizeFrame := hbs.mp rfl
      have hpre := size_exec_prefix ctx heap memo place m u j d hn hb hfi hdef
      cases r with
      | none =>
        have hexec : eval.steps.step ctx heap memo place = fail Error.panic := by
          rw [hpre, hr]
          simp only [bind_ok]
        refine ⟨fun s heap' h => absurd h (hfail _ _ hexec s heap'), ?_⟩
        intro M' rs' o' _ hs _
        cases hs with
        | @sizeOf _ _ _ D0 e0 _ _ hΦ hD0 he0 h0 ho0 =>
          have hDd : c.prog.definitions[d.val]? = some D0 := by rw [hd.1]; exact hD0
          obtain ⟨i, hi⟩ := hr2 D0 e0 hDd (by rw [hm'.1, hu'.1]; exact he0)
          exact absurd hi (by simp)
      | some e' =>
        obtain ⟨D, e, hD, he, hee⟩ := hr1 e' rfl
        have hDd : c.prog.definitions[Φ.instance.definition]? = some D := by rw [← hd.1]; exact hD
        have he' : D.size ml ul = some e := by rw [← hm'.1, ← hu'.1]; exact he
        have hdet : ∀ D0 e0, c.prog.definitions[Φ.instance.definition]? = some D0 →
            D0.size ml ul = some e0 → D0 = D ∧ e0 = e := by
          intro D0 e0 hD0 he0
          have hDD : D0 = D := Option.some.inj (hD0.symm.trans hDd)
          subst hDD
          exact ⟨rfl, Option.some.inj (he0.symm.trans he')⟩
        have hplace : PlaceRep ctx.program.exprs.nodes.val heap.cells.val
            ({ frame := place.frame, expr := e' } : eval.outcome.Place) ⟨Φ, e⟩ := ⟨hfr, hee⟩
        obtain ⟨r2, hr2g, hr2r⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hplace)
        cases r2 with
        | none =>
          have hM : Memo.ofEntries es ⟨Φ, e⟩ = none := by
            cases hh : Memo.ofEntries es ⟨Φ, e⟩ with
            | none => rfl
            | some oo => rw [hh] at hr2r; exact absurd hr2r (by simp [OptOutcomeRep])
          have hexec : eval.steps.step ctx heap memo place =
              ok (.Need { place with expr := e' }, heap) := by
            rw [hpre, hr]
            simp only [bind_ok]
            rw [hr2g]
            simp only [bind_ok]
          refine ⟨?_, ?_⟩
          · intro s' heap' h
            rw [hexec] at h
            have h' := s1_ok_inj h
            injection h' with h1 h2
            subst h1 h2
            exact ⟨List.prefix_refl _, hwf, hsm, ⟨_, hplace⟩, by omega⟩
          · intro M' rs' o' _ hs _
            cases hs with
            | sizeOf hΦ hD0 he0 h0 ho0 =>
              obtain ⟨rfl, rfl⟩ := hdet _ _ hD0 he0
              refine ⟨fun hc => absurd hM (hc _ (by simp)), fun _ => ?_⟩
              exact ⟨_, heap, _, hexec, hplace, [], [], rfl, hM, by simp⟩
        | some o1 =>
          obtain ⟨oe, hM, hor⟩ : ∃ oe, Memo.ofEntries es ⟨Φ, e⟩ = some oe ∧
              OutcomeRep ctx.program.exprs.nodes.val heap.cells.val o1 oe := by
            cases hh : Memo.ofEntries es ⟨Φ, e⟩ with
            | none => rw [hh] at hr2r; exact absurd hr2r (by simp [OptOutcomeRep])
            | some oo => rw [hh] at hr2r; exact ⟨oo, rfl, hr2r⟩
          obtain ⟨⟨out, heap1⟩, hsr, hg, hrep⟩ := s1_spec_exists
            (size_out_spec hp hW hwf hsm (by omega) hfr hm' hu' hor)
          have hexecG : eval.steps.step ctx heap memo place =
              (do
                let (out, heap1) ← eval.units.size_out ctx heap place.frame m u o1
                match out with
                | none => fail Error.panic
                | some o2 =>
                  let v ← eval.copies.one_place { place with expr := e' }
                  ok (eval.outcome.Stepped.Done v o2, heap1)) := by
            rw [hpre, hr]
            simp only [bind_ok]
            rw [hr2g]
            simp only [bind_ok]
            obtain ⟨o1', ho1', rfl⟩ := s1_spec_exists (s1_copy_outcome o1)
            rw [ho1']
            simp only [bind_ok]
          rw [hsr] at hexecG
          simp only [bind_ok] at hexecG
          cases out with
          | none =>
            have hexec : eval.steps.step ctx heap memo place = fail Error.panic := hexecG
            refine ⟨fun s heap' h => absurd h (hfail _ _ hexec s heap'), ?_⟩
            intro M' rs' o' hext hs _
            cases hs with
            | sizeOf hΦ hD0 he0 h0 ho0 =>
              obtain ⟨rfl, rfl⟩ := hdet _ _ hD0 he0
              have := hext _ _ hM
              rw [h0] at this
              cases Option.some.inj this
              have hn : sizeOut c Φ ml ul oe = none := by
                cases hh : sizeOut c Φ ml ul oe with
                | none => rfl
                | some _ => simp [hh, OptOutcomeRep] at hrep
              rw [hn] at ho0
              exact absurd ho0 (by simp)
          | some o2 =>
            simp only at hg
            obtain ⟨o', hso, hor2⟩ : ∃ o', sizeOut c Φ ml ul oe = some o' ∧
                OutcomeRep ctx.program.exprs.nodes.val heap1.cells.val o2 o' := by
              simp only at hrep
              cases hh : sizeOut c Φ ml ul oe with
              | none => rw [hh] at hrep; exact absurd hrep (by simp [OptOutcomeRep])
              | some oo => rw [hh] at hrep; exact ⟨oo, rfl, hrep⟩
            obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_place { place with expr := e' })
            have hexec : eval.steps.step ctx heap memo place =
                ok (.Done v o2, heap1) := by
              rw [hexecG]
              rw [hv]
              simp only [bind_ok]
              rfl
            have hplace1 : PlaceRep ctx.program.exprs.nodes.val heap1.cells.val
                ({ frame := place.frame, expr := e' } : eval.outcome.Place) ⟨Φ, e⟩ :=
              Lists.placeMono hg.1 hplace
            have hdone : DoneRep ctx.program.exprs.nodes.val heap1.cells.val v o2 [⟨Φ, e⟩] o' :=
              ⟨by rw [hvl]; exact .cons hplace1 .nil, hor2⟩
            refine ⟨?_, ?_⟩
            · intro s' heap' h
              rw [hexec] at h
              have h' := s1_ok_inj h
              injection h' with h1 h2
              subst h1 h2
              refine ⟨hg.1, hg.2.1, hg.2.2.2 hsm, ⟨_, _, hdone⟩, ?_⟩
              intro rs'' o'' hd'
              have e1 := Lists.placesFun hd'.1 hdone.1
              have e2 := Lists.outcomeFun hd'.2 hdone.2
              subst e1 e2
              refine ⟨Step.sizeOf hΦ0 hDd he' hM hso, ?_⟩
              have := hg.2.2.1
              simp only [shapeCost]
              omega
            · intro M' rs' o'' hext hs _
              cases hs with
              | sizeOf hΦ hD0 he0 h0 ho0 =>
                obtain ⟨rfl, rfl⟩ := hdet _ _ hD0 he0
                have := hext _ _ hM
                rw [h0] at this
                cases Option.some.inj this
                rw [hso] at ho0
                cases Option.some.inj ho0
                exact ⟨fun _ => ⟨v, o2, heap1, hexec, hdone⟩, fun hn' => absurd (by simp [hM]) hn'⟩
    · have hbf : b = false := by simpa using hbt
      subst hbf
      have hexec : eval.steps.step ctx heap memo place = fail Error.assertionFailure := by
        unfold eval.steps.step
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        unfold eval.steps.step_size_of
        rw [hb]
        simp [massert]
      refine ⟨fun s heap' h => absurd h (hfail _ _ hexec s heap'), ?_⟩
      intro M' rs' o' _ hs _
      cases hs with
      | sizeOf hΦ => exact absurd (hbs.mpr hΦ) (by simp)

end Lemma.Link.Apply
