module
public import Proofs.Steps.ListsStepGather
public import Proofs.Machine.CostList

/-! Package S3: `StepRefines.listAppend`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical


theorem stepAt_of_body_prem {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      (∃ E : List Entry, IsAnswer c E ∧
        (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
        HasEntry E π) →
      StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place) heap) :
    StepAt fam := fun ctx heap c L memo es place π hE hpl hfam _ _ hP =>
  h ctx heap c L memo es place π hE hpl hfam hP

theorem stepAt_of_body {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
      StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place) heap) :
    StepAt fam :=
  stepAt_of_body_prem fun ctx heap c L memo es place π hE hpl hfam _ =>
    h ctx heap c L memo es place π hE hpl hfam

theorem gets_det_ext {M M' : Memo} (hA : M.Agree M') {ps : List Place} {os os' : List Outcome}
    (h : Gets M ps os) (h' : Gets M' ps os') : os = os' := Gets.det hA h h'

theorem gets_defd {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ r ∈ ps, M r ≠ none := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hm hr ih =>
    rename_i π ps o os
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · rw [hm]; simp
    · exact ih r hr'

theorem gets_of_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {ps : List Place}
    {os : List Outcome} (h : Gets M' ps os) (hall : ∀ r ∈ ps, M r ≠ none) : Gets M ps os := by
  induction h with
  | nil => exact .nil
  | cons hm hr ih =>
    rename_i π ps o os
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall π (by simp))
    have h1 := hext π v hv
    rw [hm] at h1
    have := Option.some.inj h1
    subst this
    exact .cons hv (ih (fun r hr' => hall r (by simp [hr'])))

theorem stepAt_listAppend (hG : Helper.gather) (hS : Pure.strict) :
    StepRefines.listAppend := by
  apply stepAt_of_body_prem
  intro ctx heap c L memo es place π hE hpl hfam hP
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hlenok : ∀ (rs' : List Place) (o' : Outcome), Step c (Memo.ofEntries es) π rs' o' →
      o'.listLen ≤ 2 ^ 30 := by
    obtain ⟨E, hEa, hall, hent⟩ := hP
    exact fun rs' o' hst => Lemma.Machine.listLen_of_step hE.2.2.2.2.1 hE.2.2.2.2.2.2.1 hEa hall hent hst
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  cases e <;> simp only [Fam.listAppend] at hfam
  case list xs ty =>
    cases hop
    rename_i es' t hn hes ht
    rw [step_eq_list hn]
    have hroomE := listRoom_of_env hE
    have hlen_es : es'.val.length ≤ 2 ^ 30 := by
      have h1 := hlenok _ _
        (Step.list (c := c) (M := Memo.ofEntries es) (Φ := Φ) (es := xs) (ty := ty))
      have h2 := hes.length_eq
      simp only [ids, List.length_map] at h2
      simp only [Outcome.listLen, List.length_map] at h1
      omega
    have hch := step_list_char heap place (alloc.vec.Vec.deref es') xs Φ hwf hprog
      (by have := hroomE.1; omega) (by rw [deref_val]; exact hlen_es) hΦ
      (by rw [deref_val]; exact hes)
    obtain ⟨⟨s0, h0⟩, hr0, hg, rs1, o1, hs, hd⟩ := spec_imp_exists hch
    have hs : s0 = .Done rs1 o1 := hs
    subst hs
    apply stepBody_of_char
    · intro s heap' hok
      have hrr : (eval.outcome.Stepped.Done rs1 o1, h0) = (s, heap') := by
        rw [hr0] at hok; simpa using hok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrr
      have hlt := hes.length_eq
      simp only [ids, List.length_map] at hlt
      have h0 : h0.cells.val.length ≤ heap.cells.val.length +
          ((alloc.vec.Vec.deref es').val.length + 1) := hg.2.2.1
      rw [deref_val] at h0
      exact ⟨hg.1, hg.2.1, hg.2.2.2 hE.2.2.2.2.2.2.2.2, _, _, hd, Step.list, by
        simp [Outcome.listLen]; omega⟩
    · intro _
      exact ⟨rs1, o1, h0, hr0⟩
    · intro _
      exact ⟨_, h0, hr0⟩
  case append xa xb =>
    cases hop
    rename_i a b hn ha hb
    rw [step_eq_append hn]
    by_cases hdef : ∀ os', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' →
        strict os' appendOut ≠ none
    · have hch := step_append_char hG hS hE place a b Φ xa xb hΦ ha hb hdef
        (fun os' o' hg hs => hlenok _ _
          (Step.append hg hs))
      apply stepBody_of_char
      · intro s heap' hok
        obtain ⟨⟨s0, h0⟩, hr0, hg, hpost⟩ := spec_imp_exists hch
        have hrr : (s0, h0) = (s, heap') := by rw [hr0] at hok; simpa using hok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrr
        obtain ⟨hcs, hpost⟩ := hpost
        refine ⟨hg.1, hg.2, hcs, ?_⟩
        cases s0 with
        | Done rs o =>
          obtain ⟨os', o', hgets, hstr, hd, hgl⟩ := hpost
          have hgl' : h0.cells.val.length ≤ heap.cells.val.length + 1 + 2 * o'.listLen := hgl
          have hdd : ([(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩]).dedup.length ≤ 2 := by
            have := (List.dedup_sublist [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩]).length_le
            simpa using this
          exact ⟨_, _, hd, Step.append hgets hstr, by omega⟩
        | Need q =>
          obtain ⟨hex, hl0, hn'⟩ := hpost
          have hl0' : h0.cells.val.length ≤ heap.cells.val.length := hl0
          refine ⟨hex, Nat.le_add_right_of_le hl0', fun πq hπq M' rs' o' hext hstep => ?_⟩
          cases hstep
          exact hn' πq hπq
      · rintro ⟨rs, o, hstep⟩
        cases hstep with
        | append hgets hstr =>
          obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
          cases s0 with
          | Done rs1 o1 => exact ⟨rs1, o1, h0, hr0⟩
          | Need q =>
            obtain ⟨hex, hl0, hn'⟩ := hpost
            obtain ⟨πq, hπq⟩ := hex
            obtain ⟨pre, post, h1, h2, h3⟩ := hn' πq hπq
            exfalso
            have : πq ∈ [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by rw [h1]; simp
            exact gets_defd hgets πq this h2
      · rintro ⟨M', rs', o', hext, hstep⟩
        obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
        exact ⟨s0, h0, hr0⟩
    · have hdef' : ∃ os', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' ∧
          strict os' appendOut = none := by
        by_contra hcon
        exact hdef (fun os' hg hs => hcon ⟨os', hg, by simpa using hs⟩)
      obtain ⟨os', hgets, hnone⟩ := hdef'
      obtain ⟨e', hfail⟩ := step_append_fail hG hS hE place a b Φ xa xb hΦ ha hb os' hgets hnone
      apply stepBody_of_char
      · intro s heap' hok
        rw [hfail] at hok; simp at hok
      · rintro ⟨rs, o, hstep⟩
        cases hstep with
        | append hgets' hstr =>
          have := gets_det_ext (Memo.agree_self _) hgets hgets'
          subst this
          rw [hnone] at hstr; cases hstr
      · rintro ⟨M', rs', o', hext, hstep⟩
        exfalso
        cases hstep with
        | append hgets' hstr =>
          have h1 := gets_of_ext hext hgets' (gets_defd hgets)
          have h2 := gets_det_ext (Memo.agree_self _) hgets h1
          subst h2
          rw [hnone] at hstr; cases hstr


end Lemma.Link.Lists
