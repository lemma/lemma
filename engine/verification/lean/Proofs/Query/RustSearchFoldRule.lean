module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustSearchMakers
public import Proofs.Query.RustSearchMiss
public import Proofs.Query.RustLists1BodySpec

/-! **`strict_fold`** of `astep.rs` at a folded maker (`strict_fold_rule_spec`): the rep is exact for
the closure of the outcomes of the abstract step, the reads are its reads; the error is the first
operand with no set given, read by a step of the maker after outcomes of the world
(`fold_errRead`), so below the place.

Its search runs only when every operand is given and none is `Top` (`foldSearchAt`, the mode
`Values`), so it needs no place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Lemma.Ir.RecordJoin Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.WorldEnsure Lemma.Link.QueryLists
open Classical

variable {w : Late.World} {A : Annotations} {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps}
  {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place}
  {π : Place} {πs : List Place}

/-- **The search of a folded maker**: the mode `Values`, nothing fixed, no operand `Top`. -/
theorem foldSearchAt (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    (hfo : foldOperands w.ctx π = some πs)
    (htop : (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    SearchAt w A ⟨ctx, rr⟩ heap gv R place π .Values [] [] where
  toRepsAt := P
  toPlaceAt := Q
  fam := Or.inr (Or.inl (folded_of_operands hfo))
  step := searchStep_values
  keyed := fun _ h => by
    have := folded_of_operands hfo
    rcases h with h | h <;> rw [h] at this <;> exact this.elim
  fix := fixOk_nil _ _ _ _
  fixRep := .nil
  fixLen := Nat.zero_le _
  known := fun l' fb rv h => by
    have := folded_of_operands hfo
    rw [h] at this
    exact this.elim
  values := fun _ M rs o _ hs ρ hρ _ _ q hq => by
    have hmem : ρ ∈ πs := step_reads_fold hfo hs ▸ hρ
    have : (πs.map fun ρ => (R ρ).rep).any ARep.isTop = true :=
      List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hmem, by rw [hq]; rfl⟩
    rw [htop] at this
    cases this

theorem fold_answer (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    (hfo : foldOperands w.ctx π = some πs) {ops : List eval.outcome.Place}
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) ops πs)
    (more : alloc.vec.Vec eval.outcome.Place) {r heap1}
    (post : FoldPost ctx.program.exprs.nodes.val w gv R π πs ops heap (r,heap1)) :
    QueryLists.BodyPost ctx.program.exprs.nodes.val w A heap gv π more (r,heap1,more) := by
  obtain ⟨hk,_,_,hR,hS,_⟩ := foldFacts_of P.env.fam Q.good (fun m u h => (Q.size m u h).1) hfo
  obtain ⟨hK,hneed,hstop,hok⟩ := post
  dsimp only at hK hneed hstop hok
  refine ⟨hK, fun e he => ?_, fun res hres => ⟨rfl, ?_⟩⟩
  · dsimp only at he ⊢
    subst he
    cases e with
    | Stop s => exact hstop s rfl
    | Need q =>
      obtain ⟨k, hq, hm, hne⟩ := hneed q rfl
      obtain ⟨σ, hσ, hr⟩ := fold_errRead hk hR hS P.recs hm hne
      obtain ⟨σ', hσ', hqr⟩ := Lemma.Ir.forall₂_getElem? ho hq
      rw [hσ] at hσ'
      cases hσ'
      obtain ⟨σ', hσ', hno⟩ := hm.1
      rw [hσ] at hσ'
      cases hσ'
      exact askErr_one (Lemma.Link.HeapSpec.heapExtends_place hK.1 hqr) ⟨hno, wanted_of_errRead P.env.fam Q.good P.goods hr⟩
  · obtain ⟨a, rds, h1, h2, h3, h4, h5⟩ := hok res hres
    exact ⟨a, rds, h1, h3, h4, h2, h5⟩

/-- **`strict_fold`** at a folded maker. -/
theorem strict_fold_rule_spec (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    (hfo : foldOperands w.ctx π = some πs) {fold : eval.query.astep.Fold}
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr) (more : alloc.vec.Vec eval.outcome.Place) :
    (do
      let (r, heap1) ← Lemma.Link.QueryLists.directFold ctx heap rr place fold
      ok (r, heap1, more)) ⦃ r =>
      QueryLists.BodyPost ctx.program.exprs.nodes.val w A heap gv π more r ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hF := foldFacts_of P.env.fam Q.good (fun m u h => (Q.size m u h).1) hfo
  rw [← hvio] at hF
  obtain ⟨hk, op, f, hR, hS, hf, hrig, hvi⟩ := hF
  refine spec_bind (strict_fold_spec hn hw hcs P.reps ho hk hR hS hf hrig hvi P.recs
    (fun _ hall htop => ?_) fun hall => ?_) ?_
  · have Sr := foldSearchAt P Q hfo htop
    refine spec_mono (Sr.search _ rfl _ (by simp)) ?_
    rintro ⟨res, heap1, more1⟩ hpost
    cases res with
    | Err e =>
      cases e with
      | Stop s =>
        exact ⟨hpost.1, fun q hq => (by cases hq), fun s' hs => by cases hs; exact hpost.2,
          fun g hg => (by cases hg)⟩
      | Need q =>
        obtain ⟨-, σ, ms, tl, -, -, hiff, -⟩ := hpost
        obtain ⟨hσ, M, rs, o, k, -, hs, hk', -⟩ :=
          Sr.miss_step ((hiff σ).mp List.mem_cons_self)
        exact absurd (hall σ (step_reads_fold hfo hs ▸ List.mem_of_getElem? hk')) (by simpa using hσ)
    | Ok g =>
      obtain ⟨hK, -, hok, -⟩ := Sr.ok hpost
      exact ⟨hK, fun q hq => (by cases hq), fun s hs => (by cases hs),
        fun g' hg => by cases hg; exact searchOkF_nil.mp hok⟩
  · have h1 := ((List.nodup_dedup πs).subperm fun ρ hρ => hall ρ (List.mem_dedup.mp hρ)).length_le
    have h2 := P.psLen
    omega
  · rintro ⟨r, heap1⟩ post
    simp only [Std.uncurry_apply_pair, spec_ok]
    exact fold_answer P Q hfo ho more post

end Lemma.Link.QuerySearch
