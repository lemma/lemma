module
public import Proofs.Steps.GrowReadsLeaf
public import Proofs.Steps.GrowStrict
public import Proofs.Steps.GivenReadsRangeMain

/-! sl-run-16: the cells of reading a supplied value of an element type (`reads_elem`): a range
reads both ends (`reads_leaf`), then interns the violation of the ends (`strict`) or the range
(`range_out`), relative to the objects of its reading (`supObjs`) and the raises of the frame
(`givenRaises`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (supObjs supObjsL readOut srcsOf supVal)

/-- **The end of reading a range adds no cell besides the objects of its outcome**: the violation
of the ends (`strict`), or the range of their values (`range_out`). -/
theorem range_fin_grow {ctx : eval.context.Ctx} {c : Ctx} {Φ : Frame} {heap2 : eval.heap.Heap}
    (hwf2 : WfHeap ctx.program.exprs.nodes.val heap2)
    (hroom : heap2.cells.val.length + 4 ≤ Usize.max)
    {ra rb : alloc.vec.Vec eval.outcome.Place} (hl : ra.val.length + rb.val.length ≤ Usize.max)
    {oa ob : eval.outcome.Outcome} {oa' ob' : Outcome}
    (hoa : OutcomeRep ctx.program.exprs.nodes.val heap2 oa oa')
    (hob : OutcomeRep ctx.program.exprs.nodes.val heap2 ob ob') :
    ∀ st heap3, gvrRangeFin heap2 ra rb oa ob = ok (st, heap3) → ∀ S : List SObj,
      (∀ o', strict [oa', ob'] rangeOut = some o' → ∀ x ∈ voObjs o', x ∈ S) →
      Grow ctx.program.exprs.nodes.val S 0 heap2 heap3 := by
  intro st heap3 hrun S hS
  unfold gvrRangeFin at hrun
  obtain ⟨reads, hre, -⟩ := s1_spec_exists (gvr_append_elem rb ra (by omega))
  rw [hre] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨os, hose, hos⟩ := s1_spec_exists
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new eval.outcome.Outcome) oa
      (by simp [alloc.vec.Vec.new]; omega))
  rw [hose] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨os1, hos1e, hos1⟩ := s1_spec_exists
    (alloc.vec.Vec.push_spec os ob (by rw [hos]; simp [alloc.vec.Vec.new]; omega))
  rw [hos1e] at hrun
  simp only [bind_ok] at hrun
  have hos1' : os1.val = [oa, ob] := by rw [hos1, hos]; simp [alloc.vec.Vec.new]
  have hrep : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap2)
      (alloc.vec.Vec.deref os1).val [oa', ob'] := by
    rw [deref_val, hos1']
    exact .cons hoa (.cons hob .nil)
  obtain ⟨r, heapS, hr, -, hpost⟩ := s1_spec_exists_pair (s1_strict hwf2 (by omega)
    (alloc.vec.Vec.deref os1) hrep)
  have hsg : ∀ S : List SObj, (∀ x ∈ srcsOf (Outcome.combined [oa', ob']), x ∈ S) →
      Grow ctx.program.exprs.nodes.val S 0 heap2 heapS :=
    spec_at (P := fun r => ∀ S : List SObj, (∀ x ∈ srcsOf (Outcome.combined [oa', ob']), x ∈ S) →
      Grow ctx.program.exprs.nodes.val S 0 heap2 r.2)
      (s1_strict_grow hwf2 (by omega) (alloc.vec.Vec.deref os1) hrep) hr
  rw [hr] at hrun
  simp only [bind_ok, uncurry_apply_pair] at hrun
  cases r with
  | Values vs =>
    have hSeq := s1_strict_values_heap hr
    subst heapS
    obtain ⟨xs, hxs, hvs⟩ := hpost
    have hvs' : ValuesRep ctx.program.exprs.nodes.val heap2 (alloc.vec.Vec.deref vs) xs := by
      unfold ValuesRep; rw [deref_val]; exact hvs
    have hall := gvr_isVal_of_mapM hxs
    have hstrict : strict [oa', ob'] rangeOut = Ir.rangeOut xs := by
      unfold strict
      simp [hall, hxs]
    simp only at hrun
    obtain ⟨⟨out, heap4⟩, hr2, hg2⟩ := s1_spec_exists
      (range_out_grow (c := c) (Φ := Φ) hwf2 (by omega) (alloc.vec.Vec.deref vs) xs hvs')
    rw [hr2] at hrun
    simp only [bind_ok, uncurry_apply_pair] at hrun
    cases out with
    | none => simp at hrun
    | some o =>
      simp only at hrun
      have e := congrArg Prod.snd (s1_ok_inj hrun)
      simp only at e
      subst e
      refine hg2 S fun x hx => ?_
      cases hro : Ir.rangeOut xs with
      | none => simp [hro, optObjs] at hx
      | some o' =>
        rw [hro] at hx
        have hv : ∃ v, o' = .val v := by
          match xs, hro with
          | [_, _], hro =>
            simp only [Ir.rangeOut, Option.some.injEq] at hro
            exact ⟨_, hro.symm⟩
        obtain ⟨v, rfl⟩ := hv
        exact hS (.val v) (hstrict.trans hro) x (by simpa [optObjs, outObjs, voObjs] using hx)
  | Violation o =>
    obtain ⟨hn, hrep2⟩ := hpost
    simp only at hrun
    have e := congrArg Prod.snd (s1_ok_inj hrun)
    simp only at e
    subst e
    refine hsg S fun x hx => ?_
    cases ho' : Outcome.combined [oa', ob'] with
    | none => simp [ho', srcsOf] at hx
    | some o' =>
      rw [ho'] at hx
      have hst : strict [oa', ob'] rangeOut = some o' := by
        unfold strict
        simp [hn, ho']
      exact hS o' hst x (srcsOf_sub_voObjs o' x hx)

/-- **`reads_elem` of a range adds no cell besides the objects of its reading (`supObjs`) and the
raises of the frame (`givenRaises`).** -/
theorem reads_range_grow (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf) (hShapeElem : GvShapeElem)
    (H : AmHyps) (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {r : ir.syntax.RangeOf}
    {id : Usize} {Φ : Frame} {l : Nat} {Tm : Ty} {rr : RangeOf} {rv : ReqVal}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ Φ.instance l Tm)
    (hEl : ElemRep (.Range r) (.range rr))
    (hrv : ReqValRep ctx.request.values.val heap id.val rv)
    (hc32 : rv.cost + 64 ≤ 2 ^ 32) (hnm : rv.Named)
    (hroom : heap.cells.val.length + rv.cost + 8 < Usize.max) (hcs : CellsSmall heap)
    (key : Key) :
    ReadsGrow ctx.program.exprs.nodes.val heap
      (supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem (.range rr)) key rv ++ givenRaises c Φ Tm)
      (eval.given.reads_elem ctx heap memo s (.Range r) id) := by
  intro st heap' hrun S hS'
  have hsup : ∀ x ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem (.range rr)) key rv, x ∈ S :=
    fun x hx => hS' x (List.mem_append_left _ hx)
  have hgr : ∀ x ∈ givenRaises c Φ Tm, x ∈ S := fun x hx => hS' x (List.mem_append_right _ hx)
  have hAm := helper_readsAmountNamed_proof H.classify H.pathRead H.classifyGrow
    H.pathReadGrow H.sizePlaces H.sizeSmall H.supplied H.factorsDim H.raise
  have hLeaf := helper_readsLeaf_proof hRaise hShapeLeaf hAm hPrim hRU
  have hcost := gvr_cost_ge rv
  have hrr : RangeOfRep r rr := hEl
  obtain ⟨rvR, hget⟩ := gvr_reqval_get hrv
  unfold eval.given.reads_elem at hrun
  dsimp only at hrun
  rw [gv_index_ok hget] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨bsh, hb, hiff⟩ := hShapeElem ctx heap c L memo es s (.Range r) id rvR Φ Φ.instance l Tm
    (.range rr) rv hE hMem hS hEl hget hrv hc32
  rw [hb] at hrun
  simp only [bind_ok] at hrun
  by_cases hbb : bsh = true
  · have hshape := hiff.mp hbb
    simp only [hbb, ↓reduceIte] at hrun
    have hshape0 := hshape
    cases hshape with
    | @range rr' x y ha hb' =>
      cases hrv with
      | @range _ a b1 _ _ h hx hy =>
        rw [hget] at h
        obtain rfl := Option.some.inj h
        dsimp only at hrun
        obtain ⟨en, hen, hel, hnr⟩ := gvr_range_end hrr
        rw [hen] at hrun
        simp only [bind_ok] at hrun
        have hnx : x.Named := by cases hnm; assumption
        have hny : y.Named := by cases hnm; assumption
        simp only [ReqVal.cost] at hc32 hroom
        have hxc := gvr_cost_ge x
        have hyc := gvr_cost_ge y
        have hsupx : ∀ z ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem rr.elem) key x, z ∈ S :=
          fun z hz => hsup z (by
            simp only [supObjs, List.mem_append]
            exact Or.inl (Or.inl (Or.inl hz)))
        have hsupy : ∀ z ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem rr.elem) key y, z ∈ S :=
          fun z hz => hsup z (by
            simp only [supObjs, List.mem_append]
            exact Or.inl (Or.inl (Or.inr hz)))
        obtain ⟨⟨s1, heap1⟩, hF1, hrest⟩ := gvr_bind_ok_inv hrun
        obtain ⟨hext1, hwf1, hcs1, hlen1, hd1⟩ := (hLeaf ctx heap c L memo es s en a Φ Φ.instance
          l Tm rr.elem x hE hPd hSz hMem hS hel hnr hx (by omega) hnx (by omega) hcs).1 s1 heap1 hF1
        have hg1 : Grow ctx.program.exprs.nodes.val S 0 heap heap1 :=
          reads_leaf_grow hShapeLeaf H hRU hE hPd hSz hMem hS hel hnr hx (by omega) (by omega) hcs
            key s1 heap1 hF1 S fun z hz => by
              rcases List.mem_append.mp hz with hz | hz
              · exact hsupx z hz
              · exact hgr z hz
        simp only [uncurry] at hrest
        cases s1 with
        | Need p _ =>
          simp only [eval.given.split, bind_ok] at hrest
          have e := congrArg Prod.snd (s1_ok_inj hrest)
          simp only at e
          subst e
          exact hg1
        | Done ra oa =>
          simp only [eval.given.split, bind_ok] at hrest
          have hE1 := gvr_stepEnv_ext hE hext1 hwf1
          have hS1 := gvr_supRep_ext hext1 hS
          have hy1 := gv_reqValRep_ext hext1 hy
          obtain ⟨⟨s2, heap2⟩, hF2, hrest2⟩ := gvr_bind_ok_inv hrest
          obtain ⟨hext2, hwf2, hcs2, hlen2, hd2⟩ := (hLeaf ctx heap1 c L memo es s en b1 Φ
            Φ.instance l Tm rr.elem y hE1 hPd hSz hMem hS1 hel hnr hy1 (by omega) hny
            (by omega) hcs1).1 s2 heap2 hF2
          have hg2 : Grow ctx.program.exprs.nodes.val S 0 heap1 heap2 :=
            reads_leaf_grow hShapeLeaf H hRU hE1 hPd hSz hMem hS1 hel hnr hy1 (by omega) (by omega)
              hcs1 key s2 heap2 hF2 S fun z hz => by
                rcases List.mem_append.mp hz with hz | hz
                · exact hsupy z hz
                · exact hgr z hz
          simp only [uncurry] at hrest2
          cases s2 with
          | Need p _ =>
            simp only [bind_ok] at hrest2
            have e := congrArg Prod.snd (s1_ok_inj hrest2)
            simp only at e
            subst e
            exact grow_trans hg1 hg2
          | Done rb ob =>
            simp only [bind_ok] at hrest2
            obtain ⟨⟨r1, o1, hr1, hoa1⟩, hall1⟩ := hd1
            obtain ⟨⟨r2, o2, hr2, hob2⟩, hall2⟩ := hd2
            have hx1 := hall1 r1 o1 ⟨hr1, hoa1⟩
            have hy2 := hall2 r2 o2 ⟨hr2, hob2⟩
            have hoa : OutcomeRep ctx.program.exprs.nodes.val heap2 oa o1 :=
              Lists.outcomeMono hext2 hoa1
            have hl1 := gvr_reads_len hx1
            have hl2 := gvr_reads_len hy2
            have hlr1 := hr1.length_eq
            have hlr2 := hr2.length_eq
            have hl : ra.val.length + rb.val.length ≤ Usize.max := by omega
            change gvrRangeFin heap2 ra rb oa ob = ok (st, heap') at hrest2
            obtain ⟨-, -, -, -, hSet, -, hAns⟩ := hE
            have hg3 := range_fin_grow (c := c) (Φ := Φ) hwf2 (by omega) hl hoa hob2 st heap'
              hrest2 S fun o' hst z hz => by
                have hz' := voObjs_of_reads (instOk_of hSet hAns)
                  (ReadsSup.range hshape0 hx1 hy2 hst) (fun k h => by cases h) z hz
                refine hsup z ?_
                simp only [supObjs, List.mem_append]
                rcases List.mem_append.mp hz' with h' | h'
                · exact Or.inl (Or.inr h')
                · exact Or.inr h'
            exact grow_trans (grow_trans hg1 hg2) hg3
  · have hbf : bsh = false := by simpa using hbb
    rw [hbf] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    exact wrong_grow hE hS (by omega) st heap' hrun S hgr

end Lemma.Link
