module
public import Proofs.Steps.GivenShapeAmount

/-! `shape_leaf` decides `Shape` for an element type that is no range. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gs_shape_leaf (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (e : ir.syntax.Elem) (I : Instance) (l : Nat) (E : Elem)
    (hdef : s.definition.val = I.definition) (hlab : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member l = some m)
    (hEl : ElemRep e E) (hnr : ∀ r, E ≠ .range r) (rvR : eval.request.ReqVal) (rv : ReqVal)
    (hrv : ∃ (vals : List eval.request.ReqVal) (i : Nat), ReqValRep vals heap i rv ∧
      vals[i]? = some rvR) (hnamed : rv.Named)
    {known : eval.given.KnownPaths} {F : Prop} {rv0 : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv0)
    (hsub : ∀ k ∈ amountPaths rv, rv0.NamesPath k) :
    ∃ b, F1.DimCall c.prog (fun inst state =>
      eval.given.try_shape_leaf inst ctx known s (leafKind e) rvR state) b (ReqStepRoom rv) ∧
      (b = true ↔ Shape c I.definition l (.elem E) rv) := by
  obtain ⟨vals, i, hrv, hid⟩ := hrv
  have hinv := gs_reqValRep_inv hrv hid
  clear hrv hid
  cases E <;> cases e <;> try (exfalso; exact hEl)
  · -- boolean
    rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
      ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
      ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
    · exact ⟨true, .constant true (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_boolean]⟩
    all_goals exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_boolean]⟩
  · -- number
    rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
      ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
      ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
    · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_number]⟩
    · obtain ⟨b, hb, hiff⟩ := rationals_fits_ok hw
      refine ⟨b, .constant b (by intros; simp [leafKind, eval.given.try_shape_leaf, hb]), ?_⟩
      rw [hiff, hq]
      simp [gs_shape_number]
    all_goals exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_number]⟩
  · -- text
    rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
      ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
      ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
    · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_text]⟩
    · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_text]⟩
    · obtain ⟨b, hb, hiff⟩ := spec_imp_exists (gs_valid_text (alloc.vec.Vec.deref v))
      refine ⟨b, .constant b (by intros; simp [leafKind, eval.given.try_shape_leaf, hb]), ?_⟩
      rw [hiff]
      simp only [gs_shape_text, ReqVal.text.injEq, exists_eq_left', deref_val, ← hp,
        List.length_map, List.forall_mem_map]
      exact ⟨fun h => ⟨gs_vec_len_lt_bits v, h⟩, fun h => h.2⟩
    all_goals exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_text]⟩
  · -- measure
    rename_i m' m
    cases m' <;> cases m <;> try (exfalso; exact hEl)
    · -- ratio
      rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
        ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
        ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_ratio]⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_ratio]⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_ratio]⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_ratio]⟩
      · obtain ⟨b, hb, hiff⟩ := rationals_fits_ok hw
        refine ⟨b, .constant b (by intros; simp [leafKind, eval.given.try_shape_leaf, hb]), ?_⟩
        rw [hiff, hq]
        simp [gs_shape_ratio, hu]
      all_goals exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_ratio]⟩
    · -- dimension
      rename_i dimR dim
      rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
        ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
        ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_amount]⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_amount]⟩
      · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_amount]⟩
      · obtain ⟨b, hb, hiff⟩ := gs_amount_chain hSizeRow hUnitRank hMemberRank hE s
          I.definition l hdef hlab hm r v _ _ hEl fs hw hf
          hK (fun f hf' => hsub _ (List.mem_map_of_mem (f := (·.1)) hf'))
        refine ⟨b, ?_, ?_⟩
        · exact hb.restrict (fun room => room _ .refl)
        · rw [hiff, hq]
          simp [gs_shape_amount]
      all_goals exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_amount]⟩
  · exact absurd rfl (hnr _)
  · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_inst]⟩
  · exact ⟨false, .constant false (by intros; simp [leafKind, eval.given.try_shape_leaf]), by simp [gs_shape_row]⟩

theorem gvShapeLeaf_proof (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) : GvShapeLeaf := by
  intro ctx heap c memo es known F s e id rvR Φ I l Tm E rv hE hm hSup hEl hnr hid hrv hnamed hK
  obtain ⟨-, -, -, hdef, hlab, -⟩ := hSup
  obtain ⟨b,call,result⟩ := gs_shape_leaf hSizeRow hUnitRank hMemberRank hE s e I l E hdef.1 hlab.1 hm hEl
    hnr rvR rv ⟨_, _, hrv, hid⟩ hnamed hK (fun _ hk => namesPath_of_amountPaths hk)
  refine ⟨b,?_,result⟩
  simp [eval.given.shape_leaf,call.direct,eval.given.direct_shape,uncurry]

end Lemma.Link
