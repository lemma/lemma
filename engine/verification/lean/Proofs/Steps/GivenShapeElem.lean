module
public import Proofs.Steps.GivenShapeLeaf
public import Proofs.Steps.GivenCopy
public import Proofs.CommonRust

/-! `shape_elem` decides `Shape` for an element type, a range included. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gs_range_end (r : ir.syntax.RangeOf) (r' : RangeOf) (h : RangeOfRep r r') :
    ∃ en, eval.given.range_end_elem r = ok (leafKind en) ∧ ElemRep en r'.elem := by
  cases r <;> cases r' <;> try (exfalso; exact h)
  · exact ⟨ir.syntax.Elem.Number, by simp [leafKind, eval.given.range_end_elem], trivial⟩
  · rename_i m m'
    refine ⟨ir.syntax.Elem.Measure m, ?_, h⟩
    simp [leafKind, eval.given.range_end_elem]

theorem ReqStepRoom.sub {rv y : ReqVal} (h : ReqStepRoom rv) (hy : ReqVal.Sub y rv) :
    ReqStepRoom y := fun z hz => h z (Relation.ReflTransGen.trans hz hy)

open F1

theorem gs_shape_elem (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (e : ir.syntax.Elem) (I : Instance) (l : Nat) (E : Elem)
    (hdef : s.definition.val = I.definition) (hlab : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member l = some m)
    (hEl : ElemRep e E) (i : Nat) (rvR : eval.request.ReqVal) (rv : ReqVal)
    (hrv : ReqValRep ctx.request.values.val heap i rv)
    (hid : ctx.request.values.val[i]? = some rvR) (hnamed : rv.Named)
    {known : eval.given.KnownPaths} {F : Prop} {rv0 : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv0)
    (hsub : ∀ k ∈ itemPaths rv, rv0.NamesPath k) :
    ∃ b, DimCall c.prog (fun inst state =>
      eval.given.try_shape_elem inst ctx known s e rvR state) b (ReqStepRoom rv) ∧
      (b = true ↔ Shape c I.definition l (.elem E) rv) := by
  by_cases hr : ∃ r, E = .range r
  · obtain ⟨r', rfl⟩ := hr
    cases e <;> try (exfalso; exact hEl)
    rename_i r
    have hinv := gs_reqValRep_inv hrv hid
    obtain ⟨en, hen, hene⟩ := gs_range_end r r' hEl
    have hnrEnd : ∀ r2, r'.elem ≠ .range r2 := by
      intro r2; cases r' <;> simp [RangeOf.elem]
    rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
      ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
      ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
    · exact ⟨false, .constant false (by intros; simp [eval.given.try_shape_elem]), by simp [gs_shape_range]⟩
    · exact ⟨false, .constant false (by intros; simp [eval.given.try_shape_elem]), by simp [gs_shape_range]⟩
    · exact ⟨false, .constant false (by intros; simp [eval.given.try_shape_elem]), by simp [gs_shape_range]⟩
    · exact ⟨false, .constant false (by intros; simp [eval.given.try_shape_elem]), by simp [gs_shape_range]⟩
    · exact ⟨false, .constant false (by intros; simp [eval.given.try_shape_elem]), by simp [gs_shape_range]⟩
    · have hcx : x.Named := by cases hnamed with | range ha _ => exact ha
      have hcy : y.Named := by cases hnamed with | range _ hb => exact hb
      have hKx : ∀ k ∈ amountPaths x, rv0.NamesPath k :=
        fun k hk => hsub k (by simp [itemPaths, hk])
      have hKy : ∀ k ∈ amountPaths y, rv0.NamesPath k :=
        fun k hk => hsub k (by simp [itemPaths, hk])
      obtain ⟨ra, hra⟩ := Lemma.Machine.reqValRep_node hx
      obtain ⟨rb, hrb⟩ := Lemma.Machine.reqValRep_node hy
      obtain ⟨b1, hb1, hi1⟩ := gs_shape_leaf hSizeRow hUnitRank hMemberRank hE s en I l
        r'.elem hdef hlab hm hene hnrEnd ra x ⟨_, _, hx, hra⟩ hcx hK hKx
      obtain ⟨b2, hb2, hi2⟩ := gs_shape_leaf hSizeRow hUnitRank hMemberRank hE s en I l
        r'.elem hdef hlab hm hene hnrEnd rb y ⟨_, _, hy, hrb⟩ hcy hK hKy
      have first := hb1.restrict (guard := ReqStepRoom (.range x y))
        (fun room => room.sub (.single (by simp [ReqVal.parts])))
      have second := hb2.restrict (guard := ReqStepRoom (.range x y))
        (fun room => room.sub (.single (by simp [ReqVal.parts])))
      by_cases h1 : b1 = true
      · refine ⟨b2, ?_, ?_⟩
        · refine first.pair second (DimCall.pure b2) ?_ ?_ ?_
          all_goals
            intros
            simp_all [eval.given.try_shape_elem, HeapSpec.vec_index_ok hra,
              HeapSpec.vec_index_ok hrb, uncurry, bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        · rw [gs_shape_range_pair, hi2]
          exact ⟨fun h => ⟨hi1.mp h1, h⟩, fun h => h.2⟩
      · refine ⟨false, ?_, ?_⟩
        · refine first.thenCall (DimCall.pure false) ?_ ?_
          all_goals
            intros
            simp_all [eval.given.try_shape_elem, HeapSpec.vec_index_ok hra,
              uncurry, bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        · rw [gs_shape_range_pair]
          simp only [Bool.false_eq_true, false_iff, not_and]
          exact fun h => absurd (hi1.mpr h) h1
    all_goals exact ⟨false, .constant false (by intros; simp [eval.given.try_shape_elem]), by simp [gs_shape_range]⟩
  · have hnr : ∀ r, E ≠ .range r := fun r h => hr ⟨r, h⟩
    obtain ⟨b, hb, hiff⟩ := gs_shape_leaf hSizeRow hUnitRank hMemberRank hE s e I l E hdef
      hlab hm hEl hnr rvR rv ⟨_, _, hrv, hid⟩ hnamed hK
      (fun k hk => hsub k (itemPaths_of_amountPaths hk))
    refine ⟨b, ?_, hiff⟩
    refine hb.thenCall (DimCall.pure b) ?_ ?_
    all_goals
      intros
      cases e <;> first | (exfalso; cases E <;> first | exact hEl | exact hr ⟨_, rfl⟩) |
        simp_all [eval.given.try_shape_elem, leaf_type_spec, uncurry, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem gvShapeElem_proof (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) : GvShapeElem := by
  intro ctx heap c memo es known F s e id rvR Φ I l Tm E rv hE hm hSup hEl hid hrv hnamed hK
  obtain ⟨-, -, -, hdef, hlab, -⟩ := hSup
  obtain ⟨b,call,result⟩ := gs_shape_elem hSizeRow hUnitRank hMemberRank hE s e I l E hdef.1 hlab.1 hm hEl
    id.val rvR rv hrv hid hnamed hK (fun _ hk => namesPath_of_itemPaths hk)
  refine ⟨b,?_,result⟩
  simp [eval.given.shape_elem,call.direct,eval.given.direct_shape,uncurry]

end Lemma.Link
