module
public import Proofs.Steps.ListsStepGen
public import Proofs.Steps.ListsStepMap
public import Proofs.Steps.ListsStepList
public import Proofs.Steps.ListsAAppend

/-! Package S3: what the rules of the list operators take from the helpers of the simple rules
(`gather`, `force`, `strict`), and the rule of `append`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


/-- The heap extends and is well formed. -/
def ExtWf (nodes : List ir.program.Node) (h h' : eval.heap.Heap) : Prop :=
  HeapExtends h h' ∧ WfHeap nodes h'

theorem Grew.toExt {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k : Nat}
    (g : Grew nodes h h' k) : ExtWf nodes h h' := ⟨g.1, g.2.1⟩

theorem two_ids_spec (a b : Usize) : eval.copies.two_ids a b ⦃ r => r.val = [a, b] ⦄ := by
  unfold eval.copies.two_ids alloc.vec.Vec.with_capacity
  step*

theorem mapM_value_all {os : List Outcome} {xs : List Value} (h : os.mapM Outcome.value? = some xs) :
    os.all Outcome.IsVal = true := by
  induction os generalizing xs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      cases h' : os.mapM Outcome.value? with
      | none => simp [h'] at h
      | some ys => simp [List.all_cons, Outcome.IsVal, ih h']
    | violation ss hs => simp [List.mapM_cons, Outcome.value?] at h

/-- The Lean `strict` of outcomes whose values are known. -/
theorem strict_values {os : List Outcome} {xs : List Value} (h : os.mapM Outcome.value? = some xs)
    (f : List Value → Option Outcome) : strict os f = f xs := by
  unfold strict
  simp only [mapM_value_all h, ↓reduceIte, h]
  rfl

theorem strict_needed {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true)
    (f : List Value → Option Outcome) : strict os f = Outcome.combined os := by
  unfold strict
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `PureEnv` of the environment of a rule, for a heap that extends and is well formed. -/
theorem pureEnv_of {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    {heap' : eval.heap.Heap} (hw : WfHeap ctx.program.exprs.nodes.val heap')
    (hr : HeapRoom heap') (hs : CellsSmall heap') : PureEnv ctx heap' c :=
  ⟨hE.1.1, hE.2.1.1, hw, hE.2.2.2.1, hr, hs, hE.2.1.2.2.2.2⟩

theorem pureEnv_self {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    PureEnv ctx heap c :=
  pureEnv_of hE hE.2.1.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2

theorem step_append_char (hG : Helper.gather) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (a b : Usize) (Φ : Frame) (xa xb : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (ha : ExprRep ctx.program.exprs.nodes.val a.val xa)
    (hb : ExprRep ctx.program.exprs.nodes.val b.val xb)
    (hdef : ∀ os', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' → strict os' appendOut ≠ none)
    (hfit : ∀ os' o', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' →
      strict os' appendOut = some o' → o'.listLen ≤ 2 ^ 30) :
    eval.steps_lists.step_append heap memo place a b ⦃ r =>
      ExtWf ctx.program.exprs.nodes.val heap r.2 ∧ CellsSmall r.2 ∧
      match r.1 with
      | .Need q _ => (∃ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq) ∧
          r.2.cells.val.length ≤ heap.cells.val.length ∧
          ∀ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq →
            ∃ pre post, [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] = pre ++ πq :: post ∧
              Memo.ofEntries es πq = none ∧ ∀ r ∈ pre, Memo.ofEntries es r ≠ none
      | .Done rs o => ∃ os' o', Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os' ∧
          strict os' appendOut = some o' ∧
          DoneRep ctx.program.exprs.nodes.val r.2 rs o [⟨Φ, xa⟩, ⟨Φ, xb⟩] o' ∧
          r.2.cells.val.length ≤ heap.cells.val.length + 1 + 2 * o'.listLen ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  unfold eval.steps_lists.step_append
  step with two_ids_spec a b as ⟨v, hv⟩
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
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ := hG ctx heap c L memo es (alloc.vec.Vec.deref reads) _ hE.core hreads'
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
    have hP := pureEnv_self hE
    obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
      (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
    rw [hsr]
    simp only [Std.bind_ok, uncurry]
    cases sr with
    | Values vs =>
      have hS : heap = heapS := (s1_strict_values_heap hsr).symm
      subst hS
      obtain ⟨xs, hxs, hvs⟩ := hspec
      have hval : strict os' appendOut = appendOut xs := strict_values hxs _
      have hvr : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) xs := by
        rw [ValuesRep, deref_val]; exact hvs
      obtain ⟨⟨r, heap'⟩, hr, hext, hw, hrep, hfacts⟩ :=
        spec_imp_exists (append_out_char ctx heap c (alloc.vec.Vec.deref vs) xs hP hvr)
      dsimp only
      rw [hr]
      simp only [Std.bind_ok]
      have hdf := hdef os' hgets
      rw [hval] at hdf
      cases r with
      | none =>
        cases hap : appendOut xs with
        | none => exact absurd hap hdf
        | some _ => rw [hap] at hrep; exact hrep.elim
      | some o =>
        cases hap : appendOut xs with
        | none => rw [hap] at hrep; exact hrep.elim
        | some o'' =>
          rw [hap] at hrep
          obtain ⟨hgl, hcs⟩ := hfacts o'' hap
          have hfit' := hfit os' o'' hgets (by rw [hval, hap])
          refine (spec_ok _).mpr ⟨⟨hext, hw⟩, hcs hfit', os', o'', hgets, by rw [hval, hap], ?_, hgl⟩
          exact ⟨placesMono hext hreads2, hrep⟩
    | Violation o =>
      obtain ⟨hnall, hor⟩ := hspec
      have hval : strict os' appendOut = Outcome.combined os' := strict_needed hnall _
      dsimp only
      refine (spec_ok _).mpr ⟨hgS.toExt, hgS.2.2.2 hsm, ?_⟩
      cases hnd : Outcome.combined os' with
      | none => rw [hnd] at hor; exact hor.elim
      | some o'' =>
        rw [hnd] at hor
        exact ⟨os', o'', hgets, by rw [hval, hnd], ⟨placesMono hgS.1 hreads2, hor⟩,
          by
            show heapS.cells.val.length ≤ heap.cells.val.length + 1 + 2 * o''.listLen
            have := hgS.2.2.1
            omega⟩

theorem step_append_fail (hG : Helper.gather) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (a b : Usize) (Φ : Frame) (xa xb : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (ha : ExprRep ctx.program.exprs.nodes.val a.val xa)
    (hb : ExprRep ctx.program.exprs.nodes.val b.val xb) (os' : List Outcome)
    (hgets : Gets (Memo.ofEntries es) [⟨Φ, xa⟩, ⟨Φ, xb⟩] os')
    (hnone : strict os' appendOut = none) :
    ∃ e, eval.steps_lists.step_append heap memo place a b = .fail e := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  unfold eval.steps_lists.step_append
  obtain ⟨v, hvr, hv⟩ := spec_imp_exists (two_ids_spec a b)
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
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ := hG ctx heap c L memo es (alloc.vec.Vec.deref reads) _ hE.core hreads'
  obtain ⟨os, hgr, hos⟩ := hcomp os' hgets
  rw [hgr]
  simp only [Std.bind_ok]
  have hP := pureEnv_self hE
  obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
    (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
  rw [hsr]
  simp only [Std.bind_ok, uncurry]
  cases sr with
  | Values vs =>
    have hS : heap = heapS := (s1_strict_values_heap hsr).symm
    subst hS
    obtain ⟨xs, hxs, hvs⟩ := hspec
    have hval : strict os' appendOut = appendOut xs := strict_values hxs _
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) xs := by
      rw [ValuesRep, deref_val]; exact hvs
    obtain ⟨⟨r, heap'⟩, hr, hext, hw, hrep, -⟩ :=
      spec_imp_exists (append_out_char ctx heap c (alloc.vec.Vec.deref vs) xs hP hvr)
    dsimp only
    rw [hr]
    simp only [Std.bind_ok]
    cases r with
    | none => exact ⟨.panic, rfl⟩
    | some o =>
      cases hap : appendOut xs with
      | none => rw [hap] at hrep; exact hrep.elim
      | some o'' => rw [hval, hap] at hnone; cases hnone
  | Violation o =>
    obtain ⟨hnall, hor⟩ := hspec
    have hval : strict os' appendOut = Outcome.combined os' := strict_needed hnall _
    rw [hval] at hnone
    rw [hnone] at hor
    exact hor.elim


end Lemma.Link.Lists
