module
public import Proofs.Steps.GrowLists
public import Proofs.Steps.ListsStepEnd
public import Proofs.Steps.PureProofs

/-! sl-run-16: the cells of `first` and `last` (`StepRefinesGrow.firstLast`), relative to the
objects they intern: the element they take (`element`), and the raise of `listNotEmpty` of an empty
list. Forcing the thunk of the element takes the heap unchanged. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- **`StepRefinesGrow.firstLast`**: `first` and `last` add no cell besides the element they take
and the objects of their outcome. -/
theorem stepGrow_firstLast : StepRefinesGrow.firstLast := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hΦ, hop⟩ hfam - - - s heap' hstep S hS
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts henv
  simp only at hΦ hop
  obtain ⟨first, x, hex⟩ : ∃ first x, e = endExpr first x := by
    cases e <;> simp only [Fam.firstLast] at hfam
    · exact ⟨true, _, rfl⟩
    · exact ⟨false, _, rfl⟩
  subst hex
  have hSo : ∀ y ∈ GrowObjs.elems (GrowObjs.listOf (Memo.ofEntries es) Φ x) ++
      stepObjs c (Memo.ofEntries es) ⟨Φ, endExpr first x⟩, y ∈ S := by
    intro y hy
    apply hS y
    cases first <;> simpa [GrowObjs.firstLast, endExpr] using hy
  obtain ⟨a, hle, hRe⟩ : ∃ a, ExprRep ctx.program.exprs.nodes.val a.val x ∧
      eval.steps.step ctx heap memo place 0#usize =
        eval.steps_lists.step_end ctx heap memo place a first := by
    cases first
    · simp only [endExpr, Bool.false_eq_true, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, step_eq_last hn⟩
    · simp only [endExpr, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, step_eq_first hn⟩
  rw [hRe] at hstep
  have hroom := listRoom_of_env henv
  have hlo := list_operand_spec heap memo es place.frame a Φ x hmemo hwf hprog hΦ hle hroom
  rcases hlo with ⟨v, hv, hnone, e', he⟩ | hlo
  · unfold eval.steps_lists.step_end at hstep
    rw [he] at hstep
    exact absurd hstep (by simp)
  refine spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2) ?_ hstep
  unfold eval.steps_lists.step_end
  obtain ⟨⟨lr, heap1⟩, hr, hh1, hmatch⟩ := spec_imp_exists hlo
  have hh1' : heap1 = heap := hh1
  subst hh1'
  simp only [hr, Std.bind_ok]
  cases lr with
  | Need p => exact (spec_ok _).mpr (grow_refl _ _ _)
  | Pass p o =>
    step with one_read_spec p as ⟨v, hv⟩
    exact grow_refl _ _ _
  | Elements p v n =>
    cases hm : Memo.ofEntries es ⟨Φ, x⟩ with
    | none => rw [hm] at hmatch; exact hmatch.elim
    | some om =>
      cases om with
      | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
      | val xv =>
        rw [hm] at hmatch
        obtain ⟨hpp, hvx, ts', hx', hn, hlts⟩ := hmatch
        have hlist : GrowObjs.listOf (Memo.ofEntries es) Φ x = ts' := by
          rw [listOf_of hm, asTs_of hx']
        have hSe : ∀ y ∈ GrowObjs.elems ts', y ∈ S := fun y hy =>
          hSo y (List.mem_append_left _ (by rw [hlist]; exact hy))
        step with one_read_spec p as ⟨reads, hreads⟩
        have hreads' : reads.val = [p] := hreads
        have hlen2 : heap1.cells.val.length + 4 < Usize.max := by have := hroom.1; omega
        have hcap : ∀ rt : alloc.vec.Vec eval.outcome.Place, rt.val.length ≤ 1 →
            [p].length + rt.val.length ≤ Usize.max := by
          intro rt h; simp only [List.length_singleton]; have := hroom.1; omega
        by_cases hn0 : n = 0#usize
        · have hts' : ts' = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [← hn, hn0]; rfl
          subst hts'
          simp only [hn0, ↓reduceIte]
          have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap1
              eval.heap.Requirement.ListNotEmpty .listNotEmpty := trivial
          step with s1_raise_grow (c := c) henv.1.1 henv.2.1.2.2.2.2 rfl hwf hprog (by omega) hΦ hreq
            as ⟨o2, heap2, hg⟩
          refine hg S fun y hy => hSo y (List.mem_append_right _ ?_)
          rw [stepObjs_of_step (end_step_empty first hm hx'), outObjs_raise]
          exact hy
        · have hne : ts' ≠ [] := by
            intro h
            apply hn0
            apply UScalar.eq_of_val_eq
            rw [hn, h]; rfl
          have hlpos : 0 < ts'.length := List.length_pos_of_ne_nil hne
          simp only [hn0, ↓reduceIte]
          cases first
          · simp only [Bool.false_eq_true, ↓reduceIte]
            step as ⟨i, hi⟩
            step with element_grow heap1 v i xv ts' hwf (by omega) hvx hx' (by omega) hSe as
              ⟨t, heap2, hg2, hT, hgr2⟩
            have hE2 := gv_stepEnv_ext henv.core hg2.1 hg2.2.1
            have hEF := end_force_char Helper.force_proof hE2 t _ hT reads p ⟨Φ, x⟩ hreads'
              (placeMono hg2.1 hpp) eval.steps_lists.step_end_loop1
              (fun rd rt hrd hrt => step_end_loop1_spec rd rt [p] (hcap rt hrt) hrd)
            refine spec_mono hEF ?_
            intro r hr2
            rw [hr2.1]
            exact hgr2
          · simp only [↓reduceIte]
            step with element_grow heap1 v 0#usize xv ts' hwf (by omega) hvx hx'
              (by simpa using hlpos) hSe as ⟨t, heap2, hg2, hT, hgr2⟩
            have hE2 := gv_stepEnv_ext henv.core hg2.1 hg2.2.1
            have hEF := end_force_char Helper.force_proof hE2 t _ hT reads p ⟨Φ, x⟩ hreads'
              (placeMono hg2.1 hpp) eval.steps_lists.step_end_loop0
              (fun rd rt hrd hrt => step_end_loop0_spec rd rt [p] (hcap rt hrt) hrd)
            refine spec_mono hEF ?_
            intro r hr2
            rw [hr2.1]
            exact hgr2

end Lemma.Link
