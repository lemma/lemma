module
public import Proofs.Steps.GrowCells
public import Proofs.Steps.GrowReadsVal
public import Proofs.Steps.GivenReadsLeaf
public import Proofs.Steps.GivenAmountMain

/-! sl-run-16: the cells of reading a supplied value that is no range and no list (`wrong`,
`reads_ratio`, `reads_amount`, `reads_leaf`), relative to the objects of its reading (`supObjs`)
and the raises of the frame (`givenRaises`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (supObjs supObjsL ratioObjs readOut srcsOf amountVal supVal)

/-- `wrong` raises `shape` of the type of the member: objects of `givenRaises`. -/
theorem wrong_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame} {I : Instance}
    {l : Nat} {Tm : Ty} (hE : StepEnvCore ctx heap c L memo es)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) :
    ReadsGrow ctx.program.exprs.nodes.val heap (givenRaises c Φ Tm) (eval.given.wrong ctx heap s) := by
  intro st heap' hrun S hS'
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  unfold eval.given.wrong at hrun
  rw [gvCopyTy_proof s.ty] at hrun
  simp only [bind_ok] at hrun
  have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap (.Shape s.ty) (.shape Tm) :=
    hS.2.2.2.2.2
  obtain ⟨⟨o, heap2⟩, hr, hg⟩ := s1_spec_exists
    (s1_raise_grow hP hT rfl hwf hWP.1 hroom hS.1 hreq)
  rw [hr] at hrun
  simp only [bind_ok] at hrun
  change ok (eval.outcome.Stepped.Done (alloc.vec.Vec.new eval.outcome.Place) o, heap2) =
    ok (st, heap') at hrun
  have e := congrArg Prod.snd (s1_ok_inj hrun)
  simp only at e
  subst e
  exact hg S fun x hx => hS' x (raiseObjs_sub_givenRaises c Φ Tm (Or.inl rfl) x hx)

theorem value_num_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (r : math.rationals.Rational) (hv : Rational.Valid r) {S : List SObj}
    (hS : SObj.val (.num (Rational.toQ r)) ∈ S) :
    ∀ v heap', eval.cells.value_num heap r = ok (v, heap') → Grow nodes S 0 heap heap' := by
  intro v heap' h
  obtain ⟨v1, heap1, h1, hint, hrep⟩ := s1_value_num hwf hroom r hv
  rw [h1] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact grow_of_interned (o := .val (.num (Rational.toQ r))) hint hrep hS

/-- **`reads_ratio` adds no cell besides `ratioObjs` and the raise of `withinExactLimit mul`.** -/
theorem reads_ratio_grow (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame} {I : Instance}
    {l : Nat} {Tm : Ty} {r : math.rationals.Rational} {u : eval.request.RatioUnit} {q : ℚ}
    (hE : StepEnvCore ctx heap c L memo es)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q)
    (hroom : heap.cells.val.length + 24 + 8 < Usize.max) (hcs : CellsSmall heap) :
    ReadsGrow ctx.program.exprs.nodes.val heap
      (ratioObjs c q (ratioUnitIr u) ++ givenRaises c Φ Tm)
      (eval.given.reads_ratio ctx heap s r u) := by
  intro st heap' hrun S hS'
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hmem : ∀ x ∈ ratioObjs c q (ratioUnitIr u), x ∈ S :=
    fun x hx => hS' x (List.mem_append_left _ hx)
  unfold eval.given.reads_ratio at hrun
  rw [rational_clone_eq] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨number, heap1, h1, hint1, hnum⟩ := s1_value_num hwf (by omega) r hv
  rw [h1] at hrun
  simp only [bind_ok, uncurry] at hrun
  have hg1 : Grow ctx.program.exprs.nodes.val S 0 heap heap1 :=
    grow_of_interned (o := .val (.num (Rational.toQ r))) hint1 hnum
      (hmem _ (by simp [ratioObjs, hq]))
  obtain ⟨r1, hr1, hv1, hq1⟩ := hRU u
  rw [hr1] at hrun
  simp only [bind_ok] at hrun
  have hwf1 : WfHeap ctx.program.exprs.nodes.val heap1 := hint1.2.1
  have hl1 := hint1.2.2.2.1
  obtain ⟨size, heap2, h2, hint2, hsz⟩ := s1_value_num hwf1 (by omega) r1 hv1
  rw [h2] at hrun
  simp only [bind_ok, uncurry] at hrun
  have hg2 : Grow ctx.program.exprs.nodes.val S 0 heap1 heap2 :=
    grow_of_interned (o := .val (.num (Rational.toQ r1))) hint2 hsz
      (hmem _ (by simp [ratioObjs, hq1]))
  obtain ⟨v, hvr, hvv⟩ := s1_spec_exists (gvr_two_ids number size)
  rw [hvr] at hrun
  simp only [bind_ok] at hrun
  have hext2 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hint1.1 hint2.1
  have hwf2 : WfHeap ctx.program.exprs.nodes.val heap2 := hint2.2.1
  have hl2 := hint2.2.2.2.1
  have hcs2 : CellsSmall heap2 :=
    s1_small_of_interned (s1_small_of_interned hcs hint1 trivial) hint2 trivial
  have hvals : ValuesRep ctx.program.exprs.nodes.val heap2 (alloc.vec.Vec.deref v)
      [.num q, .num (ratioUnitIr u).size] := by
    unfold ValuesRep
    rw [deref_val, hvv]
    rw [← hq, ← hq1]
    exact .cons (Lists.repMono hint2.1 hnum) (.cons hsz .nil)
  have hfr2 := Lists.frameMono hext2 hS.1
  have hrb : ∀ v, Ir.primOut c Φ (opIr ir.syntax.Op.Mul) [.num q, .num (ratioUnitIr u).size] =
      some (.val v) → v.DimBounded := by
    intro v hv
    have hv' : Ir.primOut c Φ .mul [.num q, .num (ratioUnitIr u).size] = some (.val v) := hv
    rw [gvr_mul_nums] at hv'
    split at hv'
    · simp only [Option.some.injEq, Outcome.val.injEq] at hv'
      subst hv'
      simp [Value.DimBounded]
    · simp [Ctx.raise] at hv'
  have h45 := gvr_usize_big hE
  obtain ⟨o, heap3, hpr, hext3, hlen3, hcs3, hwf3, hrep3⟩ :=
    gvPrimOutSBounded_proof ctx heap2 c s.frame Φ ir.syntax.Op.Mul (alloc.vec.Vec.deref v) _
      ⟨hP, hWP, hwf2, hδ, hcs2, hT⟩ hfr2 hvals (by omega) h45 (by simp [Value.DimBounded]) hrb
  have hg3 := spec_at (prim_out_grow hP hT hWP hwf2 hδ hcs2 (by omega)
    (by unfold nameLimit; omega) hfr2 ir.syntax.Op.Mul (alloc.vec.Vec.deref v) _ hvals
    (by simp [Value.DimBounded]) hrb) hpr
  rw [hpr] at hrun
  simp only [bind_ok, uncurry] at hrun
  have hmul := gvr_mul_nums c Φ q (ratioUnitIr u).size
  have hop : Ir.primOut c Φ (opIr ir.syntax.Op.Mul) [.num q, .num (ratioUnitIr u).size] =
      Ir.primOut c Φ .mul [.num q, .num (ratioUnitIr u).size] := rfl
  rw [hop] at hrep3 hg3
  have hg02 := grow_trans hg1 hg2
  by_cases hf : Fits (q * (ratioUnitIr u).size)
  · have hap : Op.apply c.δ .mul [.num q, .num (ratioUnitIr u).size] =
        some (.ok (.num (q * (ratioUnitIr u).size))) := by
      unfold Op.apply
      simp [view, exact, make, hf]
    rw [hmul] at hrep3 hg3
    simp only [hf, ↓reduceIte] at hrep3 hg3
    have hg23 : Grow ctx.program.exprs.nodes.val S 0 heap2 heap3 :=
      hg3 S fun x hx => hmem x (by
        simp only [optObjs, outObjs, List.mem_singleton] at hx
        subst hx
        simp [ratioObjs, hap])
    cases o with
    | none => simp [OptOutcomeRep] at hrep3
    | some o1 =>
      simp only [OptOutcomeRep] at hrep3
      cases hrep3 with
      | val hvv1 =>
        cases hvv1 with
        | @num i x r2 _ hc hxr hv2 hq2 =>
          dsimp only at hrun
          rw [gv_index_ok (by simpa using hc)] at hrun
          simp only [bind_ok] at hrun
          obtain ⟨r3, hr3e, hr3⟩ := s1_spec_exists (rational_spec heap3 hxr)
          subst hr3
          rw [hr3e] at hrun
          simp only [bind_ok] at hrun
          rw [HeapSpec.number_draft_eq] at hrun
          simp only [bind_ok] at hrun
          obtain ⟨a, heap4, h4, hint4, hamt⟩ := s1_amount hwf3 (by omega) r3
            eval.heap.MeasDraft.Ratio (q * (ratioUnitIr u).size) Meas.ratio hv2 hq2 trivial
          rw [h4] at hrun
          simp only [bind_ok, uncurry, ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl⟩ := hrun
          exact grow_trans (grow_trans hg02 hg23)
            (grow_of_interned (o := .val (.amt (q * (ratioUnitIr u).size) .ratio)) hint4 hamt
              (hmem _ (by simp [ratioObjs, hap])))
  · rw [hmul] at hrep3 hg3
    simp only [hf, ↓reduceIte] at hrep3 hg3
    have hg23 : Grow ctx.program.exprs.nodes.val S 0 heap2 heap3 :=
      hg3 S fun x hx => hS' x (List.mem_append_right _ (raiseObjs_sub_givenRaises c Φ Tm
        (Or.inr (Or.inl rfl)) x (by simpa [optObjs, outObjs_raise] using hx)))
    cases o with
    | none => simp [OptOutcomeRep] at hrep3
    | some o1 =>
      simp only [OptOutcomeRep] at hrep3
      cases o1 with
      | Val v1 =>
        unfold Ctx.raise at hrep3
        cases hrep3
      | Violation vv =>
        dsimp only at hrun
        simp only [ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl⟩ := hrun
        exact grow_trans hg02 hg23

/-- The objects of the outcome of a reading that is no rows: its value is `supVal`, its violation
is the one `readOut` gives. -/
theorem voObjs_of_reads {c : Ctx} {M : Memo} (hI : InstOk c M) {Φ : Frame} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ Φ.instance l Tm T rv rs o) (hr : ∀ k, rv ≠ .rows k) :
    ∀ x ∈ voObjs o, x ∈ (supVal c M rv).toList.map SObj.val ++ srcsOf (readOut c M Φ l Tm T rv) := by
  intro x hx
  rw [RoomCount.readOut_eq h]
  cases o with
  | val v =>
    simp only [voObjs, List.mem_singleton] at hx
    subst hx
    rw [supVal_of_reads hI h hr rfl]
    simp
  | violation S r =>
    simp only [voObjs, List.mem_singleton] at hx
    subst hx
    simp [srcsOf]

/-- **`reads_leaf` adds no cell besides the objects of its reading (`supObjs`) and the raises of
the frame (`givenRaises`).** -/
theorem reads_leaf_grow (hShapeLeaf : GvShapeLeaf) (H : AmHyps) (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {e : ir.syntax.Elem}
    {id : Usize} {Φ : Frame} {l : Nat} {Tm : Ty} {E : Elem} {rv : ReqVal}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ Φ.instance l Tm) (hEl : ElemRep e E)
    (hnr : ∀ r, E ≠ .range r)
    (hrv : ReqValRep ctx.request.values.val heap id.val rv) (hc32 : rv.cost + 64 ≤ 2 ^ 32)
    (hroom : heap.cells.val.length + rv.cost + 8 < Usize.max)
    (hcs : CellsSmall heap) (key : Key) :
    ReadsGrow ctx.program.exprs.nodes.val heap
      (supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem E) key rv ++ givenRaises c Φ Tm)
      (eval.given.reads_leaf ctx heap memo s e id) := by
  intro st heap' hrun S hS'
  have hsup : ∀ x ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem E) key rv, x ∈ S :=
    fun x hx => hS' x (List.mem_append_left _ hx)
  have hgr : ∀ x ∈ givenRaises c Φ Tm, x ∈ S := fun x hx => hS' x (List.mem_append_right _ hx)
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hcost := gvr_cost_ge rv
  have hlen : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨rvR, hget⟩ := gvr_reqval_get hrv
  unfold eval.given.reads_leaf at hrun
  rw [gv_index_ok hget] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨bsh, hb, hiff⟩ := hShapeLeaf ctx heap c L memo es s e id rvR Φ Φ.instance l Tm E rv hE
    hMem hS hEl hnr hget hrv hc32
  rw [hb] at hrun
  simp only [bind_ok] at hrun
  by_cases hbb : bsh = true
  · have hshape := hiff.mp hbb
    simp only [hbb, ↓reduceIte] at hrun
    cases hrv with
    | @bool _ b0 h =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      obtain ⟨v, heap1, h1, hint, hrep⟩ := s1_value_bool hwf hlen b0
      dsimp only at hrun
      rw [h1] at hrun
      simp only [bind_ok] at hrun
      have e := congrArg Prod.snd (s1_ok_inj hrun)
      simp only at e
      subst e
      exact grow_of_interned (o := .val (.bool b0)) hint hrep (hsup _ (by simp [supObjs]))
    | @num _ r q0 h hv hq =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      cases hshape with
      | number hfit =>
        dsimp only at hrun
        rw [rational_clone_eq] at hrun
        simp only [bind_ok] at hrun
        obtain ⟨v, heap1, h1, hint, hrep⟩ := s1_value_num hwf hlen r
          (Rational.valid_iff.mpr ⟨hv, by rw [hq]; exact hfit⟩)
        rw [h1] at hrun
        simp only [bind_ok] at hrun
        have e := congrArg Prod.snd (s1_ok_inj hrun)
        simp only at e
        subst e
        exact grow_of_interned (o := .val (.num (Rational.toQ r))) hint hrep
          (hsup _ (by simp [supObjs, hq]))
    | @text _ v ps h hp =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      obtain ⟨i, heap1, h1, hint, hrep⟩ := s1_value_text hwf hlen (alloc.vec.Vec.deref v) ps
        (by rw [deref_val]; exact hp)
      dsimp only at hrun
      rw [h1] at hrun
      simp only [bind_ok] at hrun
      have e := congrArg Prod.snd (s1_ok_inj hrun)
      simp only at e
      subst e
      exact grow_of_interned (o := .val (.text ps)) hint hrep (hsup _ (by simp [supObjs]))
    | @amount _ r v n fs h hv hq hf =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      obtain ⟨M', rfl⟩ : ∃ M', E = .measure M' := by
        cases hshape
        exact ⟨_, rfl⟩
      have hfit : Fits n := by
        cases hshape with
        | amount hfit _ _ _ => exact hfit
      have hshape0 := hshape
      · dsimp only at hrun
        have hvr : Rational.Valid r := Rational.valid_iff.mpr ⟨hv, by rw [hq]; exact hfit⟩
        have hF : List.Forall₂ (ReqFactorRep heap) (alloc.vec.Vec.deref v).val fs := by
          simpa using hf
        have hNamed : M'.Named := by
          cases e with
          | Measure m => exact gvr_measRep_named hEl
          | _ => exact absurd hEl (by simp [ElemRep])
        have hAm := helper_readsAmountNamed_proof H.classify H.pathRead H.classifyGrow
          H.pathReadGrow H.sizePlaces H.sizeSmall H.supplied H.factorsDim H.raise
        obtain ⟨hc1, -⟩ := hAm ctx heap c L memo es s r (alloc.vec.Vec.deref v) Φ Φ.instance l Tm
          M' n fs hE hPd hSz hMem hS hvr hq hF hshape0 hNamed hc32 hroom hcs
        refine reads_amount_grow H hE hPd hSz hS hvr hq hF hshape0 hNamed hc32 hroom hcs st heap'
          hrun S ?_ ?_
        · intro x hx
          simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx | hx
          · exact hsup x (by
              simp only [supObjs, List.mem_append]
              exact Or.inl (Or.inl hx))
          · exact hgr x (raiseObjs_sub_givenRaises c Φ Tm (Or.inl rfl) x hx)
          · exact hgr x (raiseObjs_sub_givenRaises c Φ Tm (Or.inr (Or.inl rfl)) x hx)
          · exact hgr x (raiseObjs_sub_givenRaises c Φ Tm (Or.inr (Or.inr rfl)) x hx)
        · obtain ⟨-, -, -, -, hdone⟩ := hc1 st heap' hrun
          cases st with
          | Done rs o =>
            intro o' ho' x hx
            obtain ⟨⟨rs'', o'', hrs, -⟩, hall⟩ := hdone
            have hrd := hall rs'' o' ⟨hrs, ho'⟩
            obtain ⟨-, -, -, -, hSet, -, hAns⟩ := hE
            have hx' := voObjs_of_reads (instOk_of hSet hAns) hrd (fun k h => by cases h) x hx
            refine hsup x ?_
            simp only [supObjs, List.mem_append]
            rcases List.mem_append.mp hx' with h' | h'
            · exact Or.inl (Or.inr (by simpa only [supVal] using h'))
            · exact Or.inr h'
          | Need _ _ => trivial
    | @ratio _ r u n h hv hq =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      cases hshape with
      | ratio hfit =>
        dsimp only at hrun
        exact reads_ratio_grow hRU hE hS (Rational.valid_iff.mpr ⟨hv, by rw [hq]; exact hfit⟩) hq
          (by simp [ReqVal.cost] at hroom; omega) hcs st heap' hrun S (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hsup x (by simpa only [supObjs] using hx)
            · exact hgr x hx)
    | range h hx hy =>
      cases hshape with
      | range ha hb => exact absurd rfl (hnr _)
    | list h hi => cases hshape
    | rows h hn => cases hshape
  · have hbf : bsh = false := by simpa using hbb
    rw [hbf] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    exact wrong_grow hE hS (by omega) st heap' hrun S hgr

end Lemma.Link
