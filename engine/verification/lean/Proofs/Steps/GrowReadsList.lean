module
public import Proofs.Steps.GrowReadsElem
public import Proofs.Steps.GivenReadsTop

/-! The cells of reading a supplied list (`reads_top` at a list type): each item
(`reads_elem`) in a first pass, none in the second pass (the items give `Done` again and leave the
heap), then the violation of the items (`strict`) or a ready thunk of each value and the list
(`value_list`), relative to the objects of its reading (`supObjs`) and the raises of the frame
(`givenRaises`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (supObjs supObjsL readOut srcsOf supVal supVals)

/-- **`reads_elem` adds no cell besides the objects of its reading and the raises of the
frame**: a range (`reads_range_grow`) or a leaf (`reads_leaf_grow`). -/
theorem reads_elem_grow (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf) (hShapeElem : GvShapeElem)
    (H : AmHyps) (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {e : ir.syntax.Elem}
    {id : Usize} {Φ : Frame} {l : Nat} {Tm : Ty} {E : Elem} {rv : ReqVal}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ Φ.instance l Tm) (hEl : ElemRep e E)
    (hrv : ReqValRep ctx.request.values.val heap id.val rv)
    (hc32 : rv.cost + 64 ≤ 2 ^ 32) (hnm : rv.Named)
    (hroom : heap.cells.val.length + rv.cost + 8 < Usize.max) (hcs : CellsSmall heap)
    (key : Key) :
    ReadsGrow ctx.program.exprs.nodes.val heap
      (supObjs c (Memo.ofEntries es) ⟨Φ, l, Tm⟩ (.elem E) key rv ++ givenRaises c Φ Tm)
      (eval.given.reads_elem ctx heap memo s e id) := by
  by_cases hr : ∃ rr, E = .range rr
  · obtain ⟨rr, rfl⟩ := hr
    cases e with
    | Range r =>
      exact reads_range_grow hRaise hShapeLeaf hShapeElem H hPrim hRU hE hPd hSz hMem hS hEl hrv
        hc32 hnm hroom hcs key
    | _ => simp [ElemRep] at hEl
  · have hnr : ∀ r, E ≠ .range r := fun r h => hr ⟨r, h⟩
    have hne : ∀ r, e ≠ .Range r := by
      intro r h
      subst h
      cases E <;> simp [ElemRep] at hEl
      exact hr ⟨_, rfl⟩
    rw [gvr_elem_leaf hne]
    exact reads_leaf_grow hShapeLeaf H hRU hE hPd hSz hMem hS hEl hnr hrv hc32 hroom hcs key

/-- The objects of an item are among the objects of the items. -/
theorem mem_supObjsL {c : Ctx} {M : Memo} {a : RoomCount.ReadAt} {T : Ty} {key : Key} :
    ∀ {xs : List ReqVal} {x : ReqVal}, x ∈ xs →
      ∀ z ∈ supObjs c M a T key x, z ∈ supObjsL c M a T key xs := by
  intro xs
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx z hz
    simp only [supObjsL, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl (Or.inl hz)
    · exact Or.inr (ih hx z hz)

/-- The ready thunk of the value of an item is among the objects of the items. -/
theorem thunk_mem_items {c : Ctx} {M : Memo} (hI : InstOk c M) {Φ : Frame} {l : Nat} {Tm : Ty}
    {E : Elem} {key : Key} :
    ∀ {xs : List ReqVal} {rs : List Place} {os : List Outcome},
      ReadsItems c M Φ Φ.instance l Tm E xs rs os → ∀ v, Outcome.val v ∈ os →
        SObj.thunk (.ready v) ∈ supObjsL c M ⟨Φ, l, Tm⟩ (.elem E) key xs := by
  intro xs
  induction xs with
  | nil =>
    intro rs os h v hv
    cases h
    simp at hv
  | cons x rest ih =>
    intro rs os h v hv
    cases h with
    | cons h1 hr =>
      simp only [supObjsL, List.mem_append]
      rcases List.mem_cons.mp hv with hv | hv
      · subst hv
        have e1 := supVal_of_reads hI h1 (reads_elem_not_rows h1 rfl) rfl
        exact Or.inl (Or.inr (by simp [e1]))
      · exact Or.inr (ih hr v hv)

/-- The values of outcomes that are all values are among the outcomes. -/
theorem val_mem_of_mapM {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : ∀ x ∈ xs, Outcome.val x ∈ os := by
  induction os generalizing xs with
  | nil => simp at h; subst h; simp
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some] at h
      obtain ⟨ys, hys, h2⟩ := Option.bind_eq_some_iff.mp h
      have := Option.some.inj h2
      subst this
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hys x hx)
    | violation S hS => simp [Outcome.value?] at h

/-- The loop of the thunks of the values of a list adds no cell besides their ready thunks. -/
theorem thunks_loop_grow {nodes : List ir.program.Node} (vs : alloc.vec.Vec Usize)
    (xs : List Value) (heap0 : eval.heap.Heap) (hvs : List.Forall₂ (ValueRep nodes heap0) (ids vs) xs)
    (hroom : heap0.cells.val.length + vs.val.length < Usize.max) (S : List SObj)
    (hSx : ∀ x ∈ xs, SObj.thunk (.ready x) ∈ S)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (k : Usize) (hk : k.val ≤ vs.val.length)
    (hg : Lists.Grew nodes heap0 heap k.val)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((xs.take k.val).map Thunk.ready))
    (hgr : Grow nodes S 0 heap0 heap) :
    eval.given.reads_top_loop0_loop1 heap vs thunks k ⦃ r =>
      Lists.Grew nodes heap0 r.1 vs.val.length ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2) (xs.map Thunk.ready) ∧
      Grow nodes S 0 heap0 r.1 ⦄ := by
  have hxl : xs.length = vs.val.length := by
    have := hvs.length_eq; simpa [ids] using this.symm
  unfold eval.given.reads_top_loop0_loop1 eval.given.reads_top_loop0_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => vs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ vs.val.length ∧ Lists.Grew nodes heap0 q.1 q.2.2.val ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) ((xs.take q.2.2.val).map Thunk.ready) ∧
      Grow nodes S 0 heap0 q.1)
  · rintro ⟨h1, th, j⟩ ⟨hj, hgj, hthj, hgrj⟩
    simp only at hj hgj hthj hgrj ⊢
    by_cases hlt : j.val < vs.val.length
    · have hcmp : j < alloc.vec.Vec.len vs := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : vs.val[j.val]? = some vs.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx]
      simp only [bind_ok]
      have hjx : j.val < xs.length := by omega
      obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hvj : ValueRep nodes heap0 (vs.val[j.val]).val xj := by
        have := given_forall₂_getElem? hvs j.val
        have e1 : (ids vs)[j.val]? = some (vs.val[j.val]).val := by simp [ids, hx]
        rw [e1, hxj] at this
        exact this
      have hvj' := Lists.repMono hgj.1 hvj
      obtain ⟨⟨i2, heap2⟩, h2, hg2, hth2, hgr2⟩ := s1_spec_exists
        (thunk_ready_grow h1 vs.val[j.val] xj hgj.2.1
          (by have := hgj.2.2.1; omega) hvj' (hSx xj (List.mem_of_getElem? hxj)))
      simp only at hg2 hth2 hgr2
      rw [h2]
      simp only [bind_ok, uncurry]
      have hthl : th.val.length = j.val := by
        have := hthj.length_eq; simpa [ids, hjx.le, List.length_take] using this
      have hpush : th.val.length < Usize.max := by omega
      step as ⟨th1, hth1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, grow_trans hgrj hgr2, by omega⟩
      · have := hgj.trans hg2
        rw [hj1]; exact this
      · rw [hj1]
        have hT : xs.take (j.val + 1) = xs.take j.val ++ [xj] := by
          rw [List.take_add_one, hxj]; rfl
        rw [hT, List.map_append]
        have : ids th1 = ids th ++ [i2.val] := by simp [ids, hth1]
        rw [this]
        exact List.rel_append (hthj.imp fun _ _ h => Lists.thunkMono hg2.1 h) (.cons hth2 .nil)
    · have hcmp : ¬ (j < alloc.vec.Vec.len vs) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = vs.val.length := by omega
      refine ⟨by rw [← this]; exact hgj, ?_, hgrj⟩
      have hxl' : xs.take j.val = xs := by
        rw [List.take_of_length_le]; omega
      rw [hxl'] at hthj
      exact hthj
  · exact ⟨hk, hg, hth, hgr⟩

/-- **The end of reading a list adds no cell besides the objects of its outcome and the ready
thunks of the values of the items.** -/
theorem list_fin_grow {γ : Type} {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (henv : GvPure ctx heap c) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (hn : os.val.length ≤ 2 ^ 30)
    (hroom : heap.cells.val.length + os.val.length + 1 < Usize.max) {os' : List Outcome}
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os') :
    ∀ y, gvrListFin (γ := γ) heap reads os = ok y → ∀ S : List SObj,
      (∀ o', strict os' (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o' →
        ∀ x ∈ voObjs o', x ∈ S) →
      (∀ v, Outcome.val v ∈ os' → SObj.thunk (.ready v) ∈ S) →
      ∀ st' heap2, y = .done (st', heap2) → Grow ctx.program.exprs.nodes.val S 0 heap heap2 := by
  intro y hy S hS hT st' heap2 hyd
  subst hyd
  unfold gvrListFin at hy
  have hrep0 : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref os).val os' := by rw [deref_val]; exact hos
  obtain ⟨r, heapS, hr, -, hpost⟩ := s1_spec_exists_pair (s1_strict henv.2.2.1 (by omega)
    (alloc.vec.Vec.deref os) hrep0)
  have hsg : ∀ S : List SObj, (∀ x ∈ srcsOf (Outcome.combined os'), x ∈ S) →
      Grow ctx.program.exprs.nodes.val S 0 heap heapS :=
    spec_at (P := fun r => ∀ S : List SObj, (∀ x ∈ srcsOf (Outcome.combined os'), x ∈ S) →
      Grow ctx.program.exprs.nodes.val S 0 heap r.2)
      (s1_strict_grow henv.2.2.1 (by omega) (alloc.vec.Vec.deref os) hrep0) hr
  rw [hr] at hy
  simp only [bind_ok, uncurry_apply_pair] at hy
  obtain ⟨_, hWP, hwf, hδ, hcs, -⟩ := henv
  have hosl := hos.length_eq
  cases r with
  | Values vs =>
    have hSeq := s1_strict_values_heap hr
    subst heapS
    obtain ⟨xs, hxs, hvs⟩ := hpost
    have hxsl : xs.length = os'.length := gvr_mapM_length hxs
    have hvl : vs.val.length = xs.length := by
      have := hvs.length_eq; simpa [ids] using this
    have hSx : ∀ x ∈ xs, SObj.thunk (.ready x) ∈ S := fun x hx => hT x (val_mem_of_mapM hxs x hx)
    obtain ⟨⟨heap1, thunks⟩, h1, hg1, hth, hgr1⟩ := s1_spec_exists
      (thunks_loop_grow vs xs heap hvs (by omega) S hSx heap (alloc.vec.Vec.new Usize) 0#usize
        (by simp) ⟨HeapSpec.heapExtends_refl _, hwf, by omega, id⟩
        (by simp [ids, alloc.vec.Vec.new]) (grow_refl _ _ _))
    simp only at hg1 hth hgr1
    simp only at hy
    rw [h1] at hy
    simp only [bind_ok, uncurry] at hy
    have hthl : thunks.val.length ≤ 2 ^ 30 := by
      have := hth.length_eq; simp [ids] at this; omega
    have hstr : strict os' (fun vs => some (.val (.list (vs.map Thunk.ready)))) =
        some (.val (.list (xs.map Thunk.ready))) := by
      unfold strict
      simp [gvr_isVal_of_mapM hxs, hxs]
    obtain ⟨⟨i6, heap2'⟩, h2, -, -, hgr2⟩ := s1_spec_exists
      (value_list_grow heap1 thunks (xs.map Thunk.ready) hg1.2.1
        (by have := hg1.2.2.1; omega) hthl hth (hS _ hstr _ (by simp [voObjs, operandObjs])))
    simp only at hgr2
    rw [h2] at hy
    simp only [bind_ok, uncurry] at hy
    have e := s1_ok_inj hy
    simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact grow_trans hgr1 hgr2
  | Violation o =>
    obtain ⟨hn', -⟩ := hpost
    simp only at hy
    have e := s1_ok_inj hy
    simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine hsg S fun x hx => ?_
    cases ho' : Outcome.combined os' with
    | none => simp [ho', srcsOf] at hx
    | some o' =>
      rw [ho'] at hx
      have hst : strict os' (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o' := by
        unfold strict
        simp [hn', ho']
      exact hS o' hst x (srcsOf_sub_voObjs o' x hx)

/-- **Reading a supplied list adds no cell besides the objects of its reading (`supObjs`) and the
raises of the frame (`givenRaises`).** -/
theorem reads_list_grow (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf) (hShapeElem : GvShapeElem)
    (H : AmHyps) (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {f i d lb : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap
      (gvrSup f i d lb e) Φ Φ.instance l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap) (ids items) xs)
    (hshape : Shape c Φ.instance.definition l (.list E) (.list xs))
    (htot2 : heap.cells.val.length + 16 + 2 * xs.length + ReqVal.costs xs + 8 < Usize.max)
    (hn : xs.length ≤ 2 ^ 30) (hall : ∀ y ∈ xs, y.cost + 64 ≤ 2 ^ 32) (hnall : ∀ y ∈ xs, y.Named)
    (hcs : CellsSmall heap) (key : Key) :
    ReadsGrow ctx.program.exprs.nodes.val heap
      (supObjs c (Memo.ofEntries es) ⟨Φ, l, .list E⟩ (.list E) key (.list xs) ++
        givenRaises c Φ (.list E))
      (eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
        ctx.request.entries ctx.request.first heap memo f i d lb e items e 0#usize) := by
  intro st heap' hrun S hS'
  have hsup : ∀ x ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, .list E⟩ (.list E) key (.list xs),
      x ∈ S := fun x hx => hS' x (List.mem_append_left _ hx)
  have hgr : ∀ x ∈ givenRaises c Φ (.list E), x ∈ S :=
    fun x hx => hS' x (List.mem_append_right _ hx)
  have hitem : ∀ x ∈ xs, ∀ z ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, .list E⟩ (.elem E) key x,
      z ∈ S := by
    intro x hx z hz
    refine hsup z ?_
    simp only [supObjs, List.mem_append]
    exact Or.inl (Or.inl (mem_supObjsL hx z hz))
  have hAm := helper_readsAmountNamed_proof H.classify H.pathRead H.classifyGrow
    H.pathReadGrow H.sizePlaces H.sizeSmall H.supplied H.factorsDim H.raise
  have hElem := helper_readsElem_proof hRaise hShapeLeaf hShapeElem hAm hPrim hRU
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have htot : heap.cells.val.length + ReqVal.costs xs + 8 < Usize.max := by omega
  have hitl : items.val.length = xs.length := by
    have := hit.length_eq; simpa [ids] using this
  have hcall := gvr_list_call hElem hE hPd hSz hMem hS hel hdimE (ids := items.val) (xs := xs)
  have hreq : SeqReq ctx heap items.val xs := by
    intro k u x' hu hx'
    have := given_forall₂_getElem? hit k
    have e1 : (ids items)[k]? = some u.val := by simp [ids, hu]
    rw [e1, hx'] at this
    exact ⟨this, hall x' (List.mem_of_getElem? hx'), hnall x' (List.mem_of_getElem? hx')⟩
  have hcge := gvr_costs_ge xs
  unfold eval.given.reads_top_loop0 at hrun
  refine gvr_loop_partial (fun q => items.val.length - q.2.val)
    (fun q => q.2.val ≤ items.val.length ∧ FirstSt ctx heap xs q.2.val q.1 ∧
      (∀ t < q.2.val, FirstHist ctx heap memo (gvrSup f i d lb e) e items xs t q.1) ∧
      Grow ctx.program.exprs.nodes.val S 0 heap q.1)
    (fun y => Grow ctx.program.exprs.nodes.val S 0 heap y.2) _ ?_ _
    (heap, 0#usize) rfl ?_ (st, heap') hrun
  · rintro ⟨hk, j⟩ ⟨hj, hst, hH, hgk⟩ r hr
    simp only at hj hst hH hgk hr ⊢
    obtain ⟨hext1, hwf1, hcs1, hlen1⟩ := hst
    unfold eval.given.reads_top_loop0.body at hr
    by_cases hlt : j.val < items.val.length
    · have hcmp : j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte] at hr
      have hx : items.val[j.val]? = some items.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx] at hr
      simp only [bind_ok] at hr
      obtain ⟨⟨s1, h1⟩, hF, hrest⟩ := gvr_bind_ok_inv hr
      simp only [uncurry] at hrest
      have hjx : j.val < xs.length := by omega
      obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hc1 := gvr_costs_take_succ hxj
      have hle := gvr_costs_take_le xs (j.val + 1)
      obtain ⟨hrq, hcj, hnj⟩ := hreq j.val _ xj hx hxj
      have hRS := hcall j.val _ xj hk hx hxj hrq hext1 hwf1 hcs1 hcj hnj (by omega)
      obtain ⟨h1e, h1w, h1c, h1l, -⟩ := hRS.1 s1 h1 hF
      have hg1 : Grow ctx.program.exprs.nodes.val S 0 hk h1 :=
        reads_elem_grow hRaise hShapeLeaf hShapeElem H hPrim hRU (gvr_stepEnv_ext hE hext1 hwf1)
          hPd hSz hMem (gvr_supRep_ext hext1 hS) hel (gv_reqValRep_ext hext1 hrq) hcj hnj
          (by omega) hcs1 key s1 h1 hF S fun z hz => by
            rcases List.mem_append.mp hz with hz | hz
            · exact hitem xj (List.mem_of_getElem? hxj) z hz
            · exact hgr z hz
      cases s1 with
      | Need p kp =>
        simp only [eval.given.split, bind_ok] at hrest
        obtain rfl := (Result.ok_injective hrest).symm
        exact grow_trans hgk hg1
      | Done ra oa =>
        simp only [eval.given.split, bind_ok] at hrest
        obtain ⟨j1, hj1e, hj1⟩ := s1_spec_exists
          (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
        rw [hj1e] at hrest
        simp only [bind_ok] at hrest
        obtain rfl := (Result.ok_injective hrest).symm
        dsimp only
        refine ⟨⟨by omega, ⟨HeapSpec.heapExtends_trans hext1 h1e, h1w, h1c, ?_⟩, ?_,
          grow_trans hgk hg1⟩, by omega⟩
        · rw [hj1]; omega
        · intro t ht
          rw [hj1] at ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
          · exact firstHist_mono (hH t ht) h1e
          · exact ⟨_, hk, h1, ra, oa, hx, ⟨hext1, hwf1, hcs1, hlen1⟩, hF,
              HeapSpec.heapExtends_refl _⟩
    · have hcmp : ¬ (j < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte] at hr
      have hjn : j.val = xs.length := by omega
      have hTk : xs.take j.val = xs := by rw [List.take_of_length_le]; omega
      rw [hTk] at hlen1
      obtain ⟨⟨h2, reads, os⟩, hsp, hh2, -, hss⟩ := s1_spec_exists
        (gvr_second_pass_all hElem hE hPd hSz hMem hS hel hdimE hit hall hnall htot hext1 hwf1
          (fun t ht => hH t (by omega)))
      simp only at hss hh2
      rw [hh2] at hsp
      rw [hsp] at hr
      simp only [bind_ok] at hr
      change gvrListFin hk reads os = ok r at hr
      obtain ⟨rs', os', hrs, hos, hitems⟩ := hss
      rw [hitl, List.take_length] at hitems
      have hosl := gvr_items_length_eq hitems
      have hos1l : os.val.length = xs.length := by rw [← hosl]; exact hos.length_eq
      have henv : GvPure ctx hk c := ⟨hP, hWP, hwf1, hδ, hcs1, hT⟩
      obtain ⟨y, hy, st', heap2, -, -, rfl, -, -⟩ :=
        s1_spec_exists (gvr_list_fin henv reads os (by omega) (by omega) hos)
      rw [hy] at hr
      obtain rfl := (Result.ok_injective hr).symm
      obtain ⟨-, -, -, -, hSet, -, hAns⟩ := hE
      have hI := instOk_of hSet hAns
      refine grow_trans hgk (list_fin_grow henv reads os (by omega) (by omega) hos _ hy S ?_ ?_
        st' heap2 rfl)
      · intro o' hst z hz
        have hz' := voObjs_of_reads hI (ReadsSup.list hshape hitems hst) (fun k h => by cases h)
          z hz
        refine hsup z ?_
        simp only [supObjs, List.mem_append]
        rcases List.mem_append.mp hz' with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · intro v hv
        refine hsup _ ?_
        simp only [supObjs, List.mem_append]
        exact Or.inl (Or.inl (thunk_mem_items hI hitems v hv))
  · exact ⟨by simp, ⟨HeapSpec.heapExtends_refl _, hwf, hcs, by simp [ReqVal.costs]⟩,
      fun t ht => by simp at ht, grow_refl _ _ _⟩

end Lemma.Link
