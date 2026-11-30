module
public import Proofs.RankFamE1

/-! Rank preservation for the forms that seek in a list (`find`, `any`, `all`, `first`, `last`,
`top`) and for those that fold it (`sum`, `product`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamE

theorem rankFam_seek : RankFam Fam.seek := by
  intro c A L M Φ e rs o hS hfam hπ hM hlow hstep
  refine ⟨reads_framed hM hstep, rankV_iff.mpr ?_⟩
  intro v hv
  cases e <;> try exact hfam.elim
  case find l cond =>
    cases hstep with
    | find hl hva hf =>
      have hκ := hlow _ List.mem_cons_self
      exact finds_val hM hκ hf (RankFamD.valRk_asList (memoVal hM hl) hva)
        (fun r hr => hlow r (List.mem_cons_of_mem _ hr)) v hv
    | findNone hl hn => exact (hn v hv).elim
  case any l cond =>
    cases hstep with
    | any hl hva hg ho =>
      obtain ⟨x, rfl⟩ := junction_val ho v hv
      exact .bool
    | anyNone hl hn => exact (hn v hv).elim
  case all l cond =>
    cases hstep with
    | all hl hva hg ho =>
      obtain ⟨x, rfl⟩ := junction_val ho v hv
      exact .bool
    | allNone hl hn => exact (hn v hv).elim
  case first l =>
    cases hstep with
    | first hl hva hf =>
      exact forces_val hM hf ((RankFamD.valRk_asList (memoVal hM hl) hva) _ List.mem_cons_self)
        (hlow _ List.mem_cons_self) (fun r hr => hlow r (List.mem_cons_of_mem _ hr)) v hv
    | firstEmpty hl hva => simp [Ctx.raise] at hv
    | firstNone hl hn => exact (hn v hv).elim
  case last l =>
    cases hstep with
    | last hl hva ht hf =>
      exact forces_val hM hf ((RankFamD.valRk_asList (memoVal hM hl) hva) _
        (List.mem_of_getLast? ht)) (hlow _ List.mem_cons_self)
        (fun r hr => hlow r (List.mem_cons_of_mem _ hr)) v hv
    | lastEmpty hl hva => simp [Ctx.raise] at hv
    | lastNone hl hn => exact (hn v hv).elim
  case top l n =>
    cases hstep with
    | top hg ho =>
      rename_i os
      cases hg with
      | cons hm1 hr =>
      rename_i o₁ os'
      cases hr with
      | cons hm2 hr2 =>
      rename_i o₂ os''
      cases hr2
      have hκ : c.Lower A ⟨Φ, l⟩ ⟨Φ, .top l n⟩ := hlow _ List.mem_cons_self
      rcases FSeek.strict_cases ho with ⟨S, hS', rfl⟩ | ⟨vs, hvs, hf⟩
      · cases hv
      · cases o₁ with
        | violation _ _ => simp [Outcome.value?] at hvs
        | val v1 =>
          cases o₂ with
          | violation _ _ => simp [Outcome.value?] at hvs
          | val v2 =>
            simp [Outcome.value?] at hvs
            subst hvs
            unfold topOut at hf
            split at hf
            · rename_i va q heq
              simp only [List.cons.injEq, and_true] at heq
              obtain ⟨rfl, -⟩ := heq
              simp only [Option.map_eq_some_iff] at hf
              obtain ⟨ts', hts', hf⟩ := hf
              have hth := RankFamD.valRk_asList (memoVal hM hm1) hts'
              split_ifs at hf
              · subst hf
                simp only [Outcome.val.injEq] at hv
                subst hv
                exact .list fun t ht => thunkRk_lower hκ (hth t (List.mem_of_mem_take ht))
              · subst hf
                simp [Ctx.raise] at hv
            · simp at hf

theorem rankFam_fold : RankFam Fam.fold := by
  intro c A L M Φ e rs o hS hfam hπ hM hlow hstep
  refine ⟨reads_framed hM hstep, rankV_iff.mpr ?_⟩
  intro v hv
  cases e <;> try exact hfam.elim
  case sum l body ty =>
    cases hstep with
    | sum hl hva hg ho =>
      rcases strict_vals hM hg (fun r hr => List.mem_cons_of_mem _ hr) hlow ho with
        ⟨S, hS', rfl⟩ | ⟨vs, hf, hvs⟩
      · cases hv
      · subst hv
        exact valRk_flat _ (sumOut_val hf)
    | sumNone hl hn => exact (hn v hv).elim
  case product l body =>
    cases hstep with
    | product hl hva hg ho =>
      rcases strict_vals hM hg (fun r hr => List.mem_cons_of_mem _ hr) hlow ho with
        ⟨S, hS', rfl⟩ | ⟨vs, hf, hvs⟩
      · cases hv
      · subst hv
        rcases productOut_val hf with ⟨x, hx, rfl⟩ | hfl
        · exact hvs _ hx
        · exact valRk_flat _ hfl
    | productNone hl hn => exact (hn v hv).elim

end RankFamE

end Lemma.Ir
