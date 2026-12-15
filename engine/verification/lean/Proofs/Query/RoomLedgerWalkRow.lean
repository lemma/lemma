module
public import Proofs.Query.RoomLedgerWalkBase

/-! The room of the walks, route B, layer 5 (rd-run-18): the lists of rows a walk reads
(`rows_read`, `rows_place`, `list_read`) in the ledger. The key of a member no argument binds and
the frame of a list read are objects of the universe (`RowsCover`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- **`World::rows_read` in the walk**: `rows_read_spec`, the key of the member an object of the
universe. -/
theorem rows_read_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hn : nodes = W.ctx.program.exprs.nodes.val) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {inst l m_expr : Usize} {I : Instance} {x : Expr} (hi : InstanceRep nodes heap inst.val I)
    (hl : l.val < nameLimit) (hx : ExprRep nodes m_expr.val x)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : I.argument l.val = none → SObj.key (I.path ++ [.label l.val]) ∈ U.obj ∨
      SObj.key (I.path ++ [.label l.val]) ∈ U.robj T) :
    eval.query.world.World.rows_read W heap inst l m_expr ⦃ r =>
      WS nodes P A N U heapB w wid T rs W heap ps W r.2 ps ∧ (r.1 = true ↔ RowsReadE w I l.val x) ⦄ := by
  unfold eval.query.world.World.rows_read
  step with gv_instance_argument hi l as ⟨o, ho⟩
  cases o with
  | some t =>
    simp only [Option.isSome_some, ↓reduceIte, spec_ok]
    obtain ⟨T', hT, -⟩ := ho
    refine ⟨WS.refl hw h hcs, ?_⟩
    simp [RowsReadE, hT]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with gv_instance_path hi as ⟨path, hpath⟩
    obtain ⟨key, heap1, hpush, hkey, hst⟩ := ws_path_pushR (s := .Label l) (g := .label l.val) hf hwe
      hw hcs h hroom hpath ⟨rfl, hl⟩ (hU ho)
    rw [hpush, bind_ok]
    have hreq1 := gv_requestRep_ext hst.stp.ext hreq
    have hx' : ExprRep W.ctx.program.exprs.nodes.val m_expr.val x := hn ▸ hx
    step with given_request_lookup hst.stp.wf hreq1 hkey as ⟨o1, ho1⟩
    rcases ho1 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, hy, hsome⟩
    · dsimp only
      refine spec_bind (given_without_fallback_spec W.ctx m_expr l hx') ?_
      intro b hb
      rw [spec_ok]
      refine ⟨hst, ?_⟩
      rw [hb]
      simp [RowsReadE, ho, hnone]
    · dsimp only
      obtain ⟨cv, hcv, hrows⟩ := reqVal_rows hy
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hcv, bind_ok]
      cases cv with
      | Rows n =>
        simp only [spec_ok]
        obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
        refine ⟨hst, ?_⟩
        simp [RowsReadE, ho, hsome]
      | _ =>
        refine spec_bind (given_without_fallback_spec W.ctx m_expr l hx') ?_
        intro b hb
        rw [spec_ok]
        refine ⟨hst, ?_⟩
        rw [hb]
        have hnr : ∀ n, y ≠ .rows n := fun n e => by
          obtain ⟨_, e'⟩ := hrows.mpr ⟨n, e⟩
          cases e'
        simp only [RowsReadE, ho, hsome, true_and, Option.some.injEq]
        constructor
        · exact Or.inr
        · rintro (⟨n, e⟩ | e)
          · exact absurd e (hnr n)
          · exact e

/-- **`World::rows_place` in the walk**: `rows_place_spec`, the frame of the list an object of the
universe. -/
theorem rows_place_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hn : nodes = W.ctx.program.exprs.nodes.val)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {inst l : Usize} {I : Instance} (hi : InstanceRep nodes heap inst.val I)
    (hl : l.val < nameLimit) (hroom : 4 * S P A N + 2 ≤ Usize.max) (hU : RowsCover U w T I l.val) :
    eval.query.world.World.rows_place W heap inst l ⦃ r =>
      WS nodes P A N U heapB w wid T rs W heap ps W r.2 ps ∧ RowsPlace nodes w r.2 I l.val r.1 ⦄ := by
  unfold eval.query.world.World.rows_place
  step with gv_instance_definition hi as ⟨d, hd⟩
  obtain ⟨hdv, -⟩ := hd
  step with given_member hca.prog hca.tables d l as ⟨o, ho⟩
  rw [hdv] at ho
  cases hD : w.ctx.prog.definitions[I.definition]? with
  | none =>
    rw [hD] at ho
    subst ho
    simp only [spec_ok]
    exact ⟨WS.refl hw h hcs, fun D m h => by rw [hD] at h; cases h⟩
  | some D =>
    rw [hD] at ho
    dsimp only at ho
    cases hm : D.member l.val with
    | none =>
      rw [hm] at ho
      subst ho
      simp only [spec_ok]
      exact ⟨WS.refl hw h hcs, fun D' m h => by
        rw [hD] at h
        simp only [Option.some.injEq] at h
        intro h'; subst h; rw [hm] at h'; cases h'⟩
    | some md =>
      rw [hm] at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      dsimp only
      have hx : ExprRep nodes m.expr.val md.expr := hn ▸ hmr.2.2.2
      step with rows_read_W hf hwe hn hw hcs h hreq hi hl hx hroom hU.1 as ⟨b, heap1, hst, hb⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨hst, fun D' m' hD' hm' hr => ?_⟩
        rw [hD] at hD'
        simp only [Option.some.injEq] at hD'
        subst hD'
        rw [hm] at hm'
        cases hm'
        exact absurd (hb.mpr hr) (by simp)
      | true =>
        simp only [↓reduceIte]
        have hi1 := gv_instanceRep_ext hst.stp.ext hi
        have hRR : w.RowsRead I l.val md := hb.mp rfl
        obtain ⟨fr, heap2, hfr, hfrr, hst2⟩ := ws_make_frameR (o := some l) (ol := some l.val) hf hwe
          hst.stp.wf hst.small hst.wl hroom hi1 ⟨rfl, hl⟩ (hU.2 D md hD hm hRR).1
        rw [hfr, bind_ok]
        exact (spec_ok _).mpr ⟨hst.trans hst2, D, md, hD, hm, hRR, hfrr, hx⟩

/-- **`World::list_read` in the walk**: `list_read_spec`, the place of the list a place of the
universe. -/
theorem list_read_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {s : eval.query.world.Reached} {I : Instance} (hs : InstanceRep nodes heap s.«instance».val I)
    (hsr : ReadsOk ps s.reads) {l : Usize} (hl : l.val < nameLimit)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) (hU : RowsCover U w T I l.val) :
    eval.query.world.World.list_read W heap s l lists ⦃ r => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps r.1 r.2.1 ps' ∧
      ReadsOk ps' r.2.2 ∧ ∃ o, RowsPlace nodes w r.2.1 I l.val o ∧
      ∃ xs xs', IdSetRep lists xs ∧ IdSetRep r.2.2 xs' ∧ (o = none → xs' = xs) ∧
        ∀ p, o = some p → ∃ π i sx, PlaceRep nodes r.2.1 p π ∧ ps'[i]? = some π ∧
          IdSetRep s.reads sx ∧ ∀ x, x ∈ xs' ↔ x ∈ xs ∨ x ∈ sx ∨ x = i ⦄ := by
  have hL := wl_cells_places hf h hw
  unfold eval.query.world.World.list_read
  step with rows_place_W hf hwe hc.nodes hc.agree hw hcs h hreq hs hl hroom hU as
    ⟨o, heap1, hS1, hRP⟩
  obtain ⟨xs, hxs, hxl⟩ := hls
  cases o with
  | none =>
    dsimp only
    rw [spec_ok]
    exact ⟨ps, hS1, ⟨xs, hxs, hxl⟩, none, hRP, xs, xs, hxs, hxs, fun _ => rfl,
      fun p hp => by cases hp⟩
  | some p =>
    dsimp only
    obtain ⟨sx, hsx, hsxl⟩ := hsr
    have hsxlen := readsOk_length hsx hsxl
    have hxlen := readsOk_length hxs hxl
    obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
    step with idSet_copy_spec hsx (by omega) as ⟨rs', hrs⟩
    step with insert_id_W hf hwe hS1.stp.wf hS1.small hS1.wl hpp (hU.2 D m hD hm hRR).2
      ⟨sx, hrs, hsxl⟩ hroom as ⟨W2, rs1, ps2, hS2, hrs1, i, sx0, sx1, hsx0, hsx1, hi, hsx1m⟩
    have hsx0e : sx0 = sx := hsx0.1.symm.trans hrs.1
    subst hsx0e
    obtain ⟨sx1', hsx1', hsx1l⟩ := hrs1
    have hsx1e : sx1' = sx1 := hsx1'.1.symm.trans hsx1.1
    subst hsx1e
    have hL2 := wl_cells_places hf hS2.wl hS2.stp.wf
    have hsx1len := readsOk_length hsx1 hsx1l
    have hpre := hS2.stp.pre.length_le
    refine spec_bind (idSet_insert_all_spec hxs hsx1 (by omega)) ?_
    rintro ⟨b, lists1⟩ ⟨-, hl1s⟩
    show (ok (W2, heap1, lists1) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps2, hS1.trans hS2, ⟨_, hl1s, fun x hx => ?_⟩, some p,
      ⟨D, m, hD, hm, hRR, hpp⟩, xs, _, hxs, hl1s, fun hn => (by cases hn), fun p' hp' => ?_⟩
    · rcases mem_idUnion.mp hx with hx | hx
      · exact lt_of_lt_of_le (hxl x hx) hS2.stp.pre.length_le
      · exact hsx1l x hx
    · cases hp'
      refine ⟨_, i, _, hpp, hi, hsx, fun x => ?_⟩
      rw [mem_idUnion, hsx1m x]

end Ledger

end Lemma.Link.QueryWorld
