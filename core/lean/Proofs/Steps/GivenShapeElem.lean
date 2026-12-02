module
public import Proofs.Steps.GivenShapeLeaf
public import Proofs.Steps.GivenCopy

/-! Package F2-B: `shape_elem` decides `Shape` for an element type, a range included. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gs_index_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem gs_reqValRep_get {vals : List eval.request.ReqVal} {cells : List eval.heap.Cell} {i : Nat}
    {rv : ReqVal} (h : ReqValRep vals cells i rv) : ∃ r, vals[i]? = some r := by
  cases h <;> exact ⟨_, by assumption⟩

theorem gs_range_end (r : ir.syntax.RangeOf) (r' : RangeOf) (h : RangeOfRep r r') :
    ∃ en, eval.given.range_end_elem r = ok en ∧ ElemRep en r'.elem := by
  cases r <;> cases r' <;> try (exfalso; exact h)
  · exact ⟨ir.syntax.Elem.Number, by simp [eval.given.range_end_elem], trivial⟩
  · rename_i m m'
    refine ⟨ir.syntax.Elem.Measure m, ?_, h⟩
    simp [eval.given.range_end_elem, gv_copy_meas]

theorem gs_shape_elem (hSite : GvSite) (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) (hFD : GvFactorsDim)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c L memo es)
    (s : eval.given.Sup) (e : ir.syntax.Elem) (I : Instance) (l : Nat) (E : Elem)
    (hdef : s.definition.val = I.definition) (hlab : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member l = some m)
    (hEl : ElemRep e E) (i : Nat) (rvR : eval.request.ReqVal) (rv : ReqVal)
    (hrv : ReqValRep ctx.request.values.val heap.cells.val i rv)
    (hid : ctx.request.values.val[i]? = some rvR) (hcost : rv.cost + 64 ≤ 2 ^ 32) :
    ∃ b, eval.given.shape_elem ctx heap s e rvR = .ok b ∧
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
    · exact ⟨false, by simp [eval.given.shape_elem], by simp [gs_shape_range]⟩
    · exact ⟨false, by simp [eval.given.shape_elem], by simp [gs_shape_range]⟩
    · exact ⟨false, by simp [eval.given.shape_elem], by simp [gs_shape_range]⟩
    · exact ⟨false, by simp [eval.given.shape_elem], by simp [gs_shape_range]⟩
    · exact ⟨false, by simp [eval.given.shape_elem], by simp [gs_shape_range]⟩
    · have hcx : x.cost + 64 ≤ 2 ^ 32 := by simp only [ReqVal.cost] at hcost; omega
      have hcy : y.cost + 64 ≤ 2 ^ 32 := by simp only [ReqVal.cost] at hcost; omega
      obtain ⟨ra, hra⟩ := gs_reqValRep_get hx
      obtain ⟨rb, hrb⟩ := gs_reqValRep_get hy
      obtain ⟨b1, hb1, hi1⟩ := gs_shape_leaf hSite hSizeRow hUnitRank hMemberRank hFD hE s en I l
        r'.elem hdef hlab hm hene hnrEnd ra x ⟨_, _, hx, hra⟩ hcx
      obtain ⟨b2, hb2, hi2⟩ := gs_shape_leaf hSite hSizeRow hUnitRank hMemberRank hFD hE s en I l
        r'.elem hdef hlab hm hene hnrEnd rb y ⟨_, _, hy, hrb⟩ hcy
      by_cases h1 : b1 = true
      · refine ⟨b2, ?_, ?_⟩
        · simp [eval.given.shape_elem, hen, gs_index_ok hra, hb1, h1, gs_index_ok hrb, hb2]
        · rw [gs_shape_range_pair, hi2]
          exact ⟨fun h => ⟨hi1.mp h1, h⟩, fun h => h.2⟩
      · refine ⟨false, ?_, ?_⟩
        · simp [eval.given.shape_elem, hen, gs_index_ok hra, hb1, h1]
        · rw [gs_shape_range_pair]
          simp only [Bool.false_eq_true, false_iff, not_and]
          exact fun h => absurd (hi1.mpr h) h1
    all_goals exact ⟨false, by simp [eval.given.shape_elem], by simp [gs_shape_range]⟩
  · have hnr : ∀ r, E ≠ .range r := fun r h => hr ⟨r, h⟩
    obtain ⟨b, hb, hiff⟩ := gs_shape_leaf hSite hSizeRow hUnitRank hMemberRank hFD hE s e I l E hdef
      hlab hm hEl hnr rvR rv ⟨_, _, hrv, hid⟩ hcost
    refine ⟨b, ?_, hiff⟩
    cases e <;> first | (simp only [eval.given.shape_elem]; exact hb) |
      (exfalso; cases E <;> first | exact hEl | exact hr ⟨_, rfl⟩)

theorem gvShapeElem_proof (hSite : GvSite) (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) (hFD : GvFactorsDim) : GvShapeElem := by
  intro ctx heap c L memo es s e id rvR Φ I l Tm E rv hE hm hSup hEl hid hrv hcost
  obtain ⟨-, -, -, hdef, hlab, -⟩ := hSup
  exact gs_shape_elem hSite hSizeRow hUnitRank hMemberRank hFD hE s e I l E hdef.1 hlab.1 hm hEl
    id.val rvR rv hrv hid hcost

end Lemma.Link
