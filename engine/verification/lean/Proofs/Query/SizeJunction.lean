module

public import Proofs.Query.SizeJoin

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size
open eval.query.astep

theorem eval_query_astep_Gathered_try_join_rep (g : Gathered) (r : eval.query.table.Rep) :
    Post (Gathered.try_join_rep directIds g r ()) fun x => x.1 = .Ok () ∧ x.2.1.reads = g.reads := by
  unfold Gathered.try_join_rep
  refine written (direct_join_writes _ _) ?_
  intro a
  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,post_ok]

abbrev directBoolean := plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
abbrev directPlaceSlot := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place

theorem eval_query_astep_lists_junction_boolean (h : eval.heap.Heap) (g : Gathered) (a b : Bool) :
    Post (lists.junction_boolean directBoolean directIds h g a b ()) fun r =>
      r.1 = .Ok () ∧ Grew h (if a then 1 else 0) r.2.1 ∧ r.2.2.1.reads = g.reads := by
  cases a
  · exact post_ok.mpr ⟨rfl,Grew.refl _,rfl⟩
  simp only [lists.junction_boolean,↓reduceIte,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (eval_cells_value_bool h b) ?_
  rintro ⟨v,h1⟩ gr
  refine post_bind (eval_query_astep_Gathered_try_join_rep g (.Single v)) ?_
  rintro ⟨r,g1,⟨⟩⟩ ⟨eq,read⟩
  change r = _ at eq
  subst r
  simp only [uncurry,bind_ok,post_ok]
  exact ⟨trivial,gr,read⟩

theorem eval_query_astep_lists_junction_results (h : eval.heap.Heap) (ps : Slice eval.outcome.Place)
    (rs : Slice eval.query.table.Rep) (m : Usize) (b : Bool) (g : Gathered) :
    Post (lists.junction_results directBoolean directIds directPlaceSlot h ps rs m b g ()) fun r =>
      r.1 = .Ok () ∧ Grew h (ps.val.length + 1) r.2.1 ∧
        r.2.2.1.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold lists.junction_results lists.junction_results_loop
  refine post_loop (fun x => x.2.2.1.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.2.1.val ∧
    (x.2.2.2.1 = true → 0 < x.2.2.1.val)) ⟨by simp, by simp, by simp⟩ ?_
  rintro ⟨g1,⟨⟩,k,hit,e,v,f,t⟩ ⟨hk,hr,hpos⟩
  dsimp only at hk hr hpos ⊢
  unfold lists.junction_results_loop.body
  split
  · refine post_bind (eval_query_astep_lists_junction_boolean h g1 hit b) ?_
    rintro ⟨r,h2,g2,⟨⟩⟩ ⟨eq1,gr1,reads1⟩
    change r = _ at eq1
    subst r
    have grow : Grew h ps.val.length h2 := gr1.mono (by split; exact Nat.le_trans (hpos (by assumption)) hk; exact Nat.zero_le _)
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    split <;> refine post_bind (eval_query_astep_lists_junction_boolean _ _ _ _) ?_ <;>
      rintro ⟨r,h3,g3,⟨⟩⟩ ⟨eq2,gr2,reads2⟩
    all_goals
      change r = _ at eq2
      subst r
      have total : Grew h (ps.val.length + 1) h3 := (grow.trans gr2).mono (by split <;> omega)
      have bound : g3.reads.val.length ≤ g.reads.val.length + ps.val.length := by
        dsimp only at reads1 reads2
        rw [reads2,reads1]; omega
      simp only [uncurry,bind_ok,direct_empty_parts,Std.bind_assoc]
      repeat' first
        | exact post_ok.mpr ⟨rfl,total,bound⟩
        | split
        | (refine post_bind (post_true eval.query.table.Parts.empty) ?_
           intro x hx
           simp only [bind_ok]
           refine post_bind (eval_query_astep_Gathered_try_join_rep _ _) ?_
           rintro ⟨r,g4,⟨⟩⟩ ⟨eq,reads⟩
           change r = _ at eq
           subst r
           simp only [bind_ok,uncurry,post_ok]
           refine ⟨trivial,total,?_⟩
           change g4.reads = _ at reads
           rw [reads]
           exact bound)
  · simp only [direct_read,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (Aeneas_Std_Slice_index_usize ps k) ?_
    intro p hp
    have := (List.getElem?_eq_some_iff.mp hp).1
    refine post_bind (Link_QueryLists_directRead g1 p) ?_
    intro g2 hread
    iterate 6
      refine post_bind (post_true _) ?_
      intro x hx
    size_auto

end Lemma.Size
