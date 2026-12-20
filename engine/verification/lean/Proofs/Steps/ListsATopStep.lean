module
public import Proofs.Steps.ListsATop

/-! `StepRefines.top`, the rule of `top`: both operands are read (`gather`), then
`top_out`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

theorem step_top_char (hG : Helper.gather) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (place : eval.outcome.Place) (a b : Usize) (Φ : Frame) (xa xb : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (ha : ExprRep ctx.program.exprs.nodes.val a.val xa)
    (hb : ExprRep ctx.program.exprs.nodes.val b.val xb)
    (hdef : ∀ os', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' → strict os' (topOut c Φ) ≠ none) :
    eval.steps_lists.step_top ctx heap memo place a b ⦃ r =>
      ExtWf ctx.program.exprs.nodes.val heap r.2 ∧ CellsSmall r.2 ∧
      match r.1 with
      | .Need q _ => (∃ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq) ∧
          r.2.cells.val.length ≤ heap.cells.val.length ∧
          ∀ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq →
            ∃ pre post, [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] = pre ++ πq :: post ∧
              Memo.ofEntries es πq = none ∧ ∀ r ∈ pre, Memo.ofEntries es r ≠ none
      | .Done rs o => ∃ os' o', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' ∧
          strict os' (topOut c Φ) = some o' ∧
          DoneRep ctx.program.exprs.nodes.val r.2 rs o [⟨Φ, xa⟩, ⟨Φ, xb⟩] o' ∧
          r.2.cells.val.length ≤ heap.cells.val.length + 3 + 2 * o'.listLen ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  unfold eval.steps_lists.step_top
  step with Lemma.Link.s1_two_ids a b as ⟨v, hv⟩
  have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
      ((alloc.vec.Vec.deref v).val.map (·.val)) [xa, xb] := by
    rw [deref_val, hv]; exact .cons ha (.cons hb .nil)
  have hpr := places_of_rep place.frame Φ (alloc.vec.Vec.deref v) [xa, xb] hΦ hx
  step with hpr as ⟨reads, hreads⟩
  have hreads2 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      reads.val [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by simpa using hreads
  have hreads' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref reads).val [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by
    rw [deref_val]; exact hreads2
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ := hG ctx heap c memo es (alloc.vec.Vec.deref reads) _ hE.core hreads'
  have hg0 : ExtWf ctx.program.exprs.nodes.val heap heap := (Grew.refl hwf).toExt
  rw [hgr]
  cases g with
  | Need q =>
    simp only [Std.bind_ok]
    refine (spec_ok _).mpr ⟨hg0, hsm, hgn q hgr, le_refl _, ?_⟩
    intro πq hπq
    exact hneed q hgr πq hπq
  | Got os =>
    simp only [Std.bind_ok]
    obtain ⟨os', hos, hgets⟩ := hgot os hgr
    have hP := pureEnv_self' hE
    obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
      (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
    rw [hsr]
    simp only [Std.bind_ok, uncurry]
    cases sr with
    | Values vs =>
      have hS : heap = heapS := (s1_strict_values_heap hsr).symm
      subst hS
      obtain ⟨xs, hxs, hvs⟩ := hspec
      have hval : strict os' (topOut c Φ) = topOut c Φ xs := strict_values hxs _
      have hvr : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) xs := by
        rw [ValuesRep, deref_val]; exact hvs
      obtain ⟨⟨r, heap'⟩, hr, hext, hw, hrep, hfacts⟩ := spec_imp_exists
        (top_out_char ctx heap c place.frame Φ (alloc.vec.Vec.deref vs) xs hP hΦ hvr)
      dsimp only
      rw [hr]
      simp only [Std.bind_ok]
      have hdf := hdef os' hgets
      rw [hval] at hdf
      cases r with
      | none =>
        cases hap : topOut c Φ xs with
        | none => exact absurd hap hdf
        | some _ => rw [hap] at hrep; exact hrep.elim
      | some o =>
        cases hap : topOut c Φ xs with
        | none => rw [hap] at hrep; exact hrep.elim
        | some o'' =>
          rw [hap] at hrep
          obtain ⟨hgl, hcs⟩ := hfacts o'' hap
          refine (spec_ok _).mpr ⟨⟨hext, hw⟩, hcs, os', o'', hgets, by rw [hval, hap], ?_, hgl⟩
          exact ⟨placesMono hext hreads2, hrep⟩
    | Violation o =>
      obtain ⟨hnall, hor⟩ := hspec
      have hval : strict os' (topOut c Φ) = Outcome.combined os' := strict_needed hnall _
      dsimp only
      refine (spec_ok _).mpr ⟨hgS.toExt, hgS.2.2.2 hsm, ?_⟩
      cases hnd : Outcome.combined os' with
      | none => rw [hnd] at hor; exact hor.elim
      | some o'' =>
        rw [hnd] at hor
        exact ⟨os', o'', hgets, by rw [hval, hnd], ⟨placesMono hgS.1 hreads2, hor⟩,
          by
            show heapS.cells.val.length ≤ heap.cells.val.length + 3 + 2 * o''.listLen
            have := hgS.2.2.1
            omega⟩

theorem step_top_fail (hG : Helper.gather) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (place : eval.outcome.Place) (a b : Usize) (Φ : Frame) (xa xb : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (ha : ExprRep ctx.program.exprs.nodes.val a.val xa)
    (hb : ExprRep ctx.program.exprs.nodes.val b.val xb) (os' : List Outcome)
    (hgets : Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os')
    (hnone : strict os' (topOut c Φ) = none) :
    ∃ e, eval.steps_lists.step_top ctx heap memo place a b = .fail e := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  unfold eval.steps_lists.step_top
  obtain ⟨v, hvr, hv⟩ := spec_imp_exists (Lemma.Link.s1_two_ids a b)
  rw [hvr]
  simp only [Std.bind_ok]
  have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
      ((alloc.vec.Vec.deref v).val.map (·.val)) [xa, xb] := by
    rw [deref_val, hv]; exact .cons ha (.cons hb .nil)
  have hpr := places_of_rep place.frame Φ (alloc.vec.Vec.deref v) [xa, xb] hΦ hx
  obtain ⟨reads, hreadsr, hreads⟩ := spec_imp_exists hpr
  rw [hreadsr]
  simp only [Std.bind_ok]
  have hreads2 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      reads.val [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by simpa using hreads
  have hreads' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref reads).val [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by
    rw [deref_val]; exact hreads2
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ := hG ctx heap c memo es (alloc.vec.Vec.deref reads) _ hE.core hreads'
  obtain ⟨os, hgr, hos⟩ := hcomp os' hgets
  rw [hgr]
  simp only [Std.bind_ok]
  have hP := pureEnv_self' hE
  obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
    (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
  rw [hsr]
  simp only [Std.bind_ok, uncurry]
  cases sr with
  | Values vs =>
    have hS : heap = heapS := (s1_strict_values_heap hsr).symm
    subst hS
    obtain ⟨xs, hxs, hvs⟩ := hspec
    have hval : strict os' (topOut c Φ) = topOut c Φ xs := strict_values hxs _
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) xs := by
      rw [ValuesRep, deref_val]; exact hvs
    obtain ⟨⟨r, heap'⟩, hr, hext, hw, hrep, -⟩ := spec_imp_exists
      (top_out_char ctx heap c place.frame Φ (alloc.vec.Vec.deref vs) xs hP hΦ hvr)
    dsimp only
    rw [hr]
    simp only [Std.bind_ok]
    cases r with
    | none => exact ⟨.panic, rfl⟩
    | some o =>
      cases hap : topOut c Φ xs with
      | none => rw [hap] at hrep; exact hrep.elim
      | some o'' => rw [hval, hap] at hnone; cases hnone
  | Violation o =>
    obtain ⟨hnall, hor⟩ := hspec
    have hval : strict os' (topOut c Φ) = Outcome.combined os' := strict_needed hnall _
    rw [hval] at hnone
    rw [hnone] at hor
    exact hor.elim


theorem stepAt_top (hG : Helper.gather) : StepRefines.top := by
  apply stepAt_of_body
  intro ctx heap c memo es place π hE hpl hfam
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  cases e <;> simp only [Fam.top] at hfam
  rename_i xa xb
  cases hop
  rename_i a b hn ha hb
  rw [step_eq_top hn]
  by_cases hdef : ∀ os', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' →
      strict os' (topOut c Φ) ≠ none
  · have hch := step_top_char hG hE place a b Φ xa xb hΦ ha hb hdef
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
        have hgl' : h0.cells.val.length ≤ heap.cells.val.length + 3 + 2 * o'.listLen := hgl
        have hdd : ([(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩]).dedup.length ≤ 2 := by
          have := (List.dedup_sublist [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩]).length_le
          simpa using this
        exact ⟨_, _, hd, Step.top hgets hstr, by omega⟩
      | Need q k =>
        obtain ⟨hex, hl0, hn'⟩ := hpost
        have hl0' : h0.cells.val.length ≤ heap.cells.val.length := hl0
        refine ⟨hex, Nat.le_add_right_of_le hl0', fun πq hπq M' rs' o' hext hstep => ?_⟩
        cases hstep
        exact hn' πq hπq
    · rintro ⟨rs, o, hstep⟩
      cases hstep with
      | top hgets hstr =>
        obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
        cases s0 with
        | Done rs1 o1 => exact ⟨rs1, o1, h0, hr0⟩
        | Need q k =>
          obtain ⟨hex, hl0, hn'⟩ := hpost
          obtain ⟨πq, hπq⟩ := hex
          obtain ⟨pre, post, h1, h2, h3⟩ := hn' πq hπq
          exfalso
          have : πq ∈ [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by rw [h1]; simp
          exact Lemma.Ir.Gets.in_memo hgets πq this h2
    · rintro ⟨M', rs', o', hext, hstep⟩
      obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
      exact ⟨s0, h0, hr0⟩
  · have hdef' : ∃ os', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' ∧
        strict os' (topOut c Φ) = none := by
      by_contra hcon
      exact hdef (fun os' hg hs => hcon ⟨os', hg, by simpa using hs⟩)
    obtain ⟨os', hgets, hnone⟩ := hdef'
    obtain ⟨e', hfail⟩ := step_top_fail hG hE place a b Φ xa xb hΦ ha hb os' hgets hnone
    apply stepBody_of_char
    · intro s heap' hok
      rw [hfail] at hok; simp at hok
    · rintro ⟨rs, o, hstep⟩
      cases hstep with
      | top hgets' hstr =>
        have := Lemma.Ir.Gets.det (Lemma.Ir.Memo.Agree.refl' _) hgets hgets'
        subst this
        rw [hnone] at hstr; cases hstr
    · rintro ⟨M', rs', o', hext, hstep⟩
      exfalso
      cases hstep with
      | top hgets' hstr =>
        have h1 := lb_gets_of_ext hext hgets' (Lemma.Ir.Gets.in_memo hgets)
        have h2 := Lemma.Ir.Gets.det (Lemma.Ir.Memo.Agree.refl' _) hgets h1
        subst h2
        rw [hnone] at hstr; cases hstr


end Lemma.Link.Lists
