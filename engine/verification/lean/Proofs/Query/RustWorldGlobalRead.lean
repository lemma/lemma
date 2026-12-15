module
public import Proofs.Query.RustWorldGlobalRows

/-! Part C9d of goal 5: the lists of rows a walk of `world.rs` reads (`rows_read`, `rows_place`,
against `World.RowsRead`) and the rows it keeps (`row_at`). The context of the world agrees with the
program of the world of the model (`CtxAgree`), and its request is that of the world
(`RequestRep`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- **`given_without_fallback`**: the expression is the `given` of the member with no fallback. -/
theorem given_without_fallback_spec (ctx : eval.context.Ctx) (expr l : Usize) {X : Expr}
    (hX : ExprRep ctx.program.exprs.nodes.val expr.val X) :
    eval.query.world.given_without_fallback ctx expr l ⦃ b => b = true ↔ X = .given l.val none ⦄ := by
  unfold eval.query.world.given_without_fallback
  cases hX <;> rw [gv_index_ok (by assumption)] <;> simp only [bind_ok, spec_ok] <;>
    first
    | (simp; done)
    | (rename_i hl _
       obtain ⟨hl, -⟩ := hl
       subst hl
       simp only [decide_eq_true_eq, Expr.given.injEq, and_true]
       exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩)

/-- What `rows_read` decides: no argument binds the member, and the request gives rows at its key
or its expression is its `given` with no fallback. -/
def RowsReadE (w : World) (I : Instance) (l : Nat) (x : Expr) : Prop :=
  I.argument l = none ∧ ((∃ n, w.ctx.req (I.path ++ [.label l]) = some (.rows n)) ∨ x = .given l none)

theorem rowsReadE_iff {w : World} {I : Instance} {l : Nat} {m : MemberDecl} :
    RowsReadE w I l m.expr ↔ w.RowsRead I l m := Iff.rfl

/-- The request value at a key is rows exactly when the cell of its value is. -/
theorem reqVal_rows {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {x : Ir.ReqVal} (h : ReqValRep vals heap i x) :
    ∃ y, vals[i]? = some y ∧ ((∃ n, y = .Rows n) ↔ ∃ n, x = .rows n) := by
  cases h <;> exact ⟨_, by assumption, by simp⟩

/-- **`World::rows_read`**: `World.RowsRead` of the instance and the member of the expression; the
heap grows by the key of the member. -/
theorem rows_read_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap} (hn : nodes = W.ctx.program.exprs.nodes.val)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {inst l m_expr : Usize} {I : Instance} {x : Expr} (hi : InstanceRep nodes heap inst.val I)
    (hl : l.val < nameLimit) (hx : ExprRep nodes m_expr.val x)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.rows_read W heap inst l m_expr ⦃ r =>
      HeapStep nodes heap r.2 ∧ (CellsSmall heap → CellsSmall r.2) ∧
        (r.1 = true ↔ RowsReadE w I l.val x) ⦄ := by
  unfold eval.query.world.World.rows_read
  step with gv_instance_argument hi l as ⟨o, ho⟩
  cases o with
  | some t =>
    simp only [Option.isSome_some, ↓reduceIte, spec_ok]
    obtain ⟨T, hT, -⟩ := ho
    refine ⟨HeapGrow.refl hw 2, id, ?_⟩
    simp [RowsReadE, hT]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with gv_instance_path hi as ⟨path, hpath⟩
    obtain ⟨key, heap1, hpush, hst, hkey⟩ := path_push_step (s := .Label l) (g := .label l.val) hwe hw
      hroom hpath ⟨rfl, hl⟩
    have hsm := path_push_small hw hroom hpath hpush
    rw [hpush, bind_ok]
    have hreq1 := gv_requestRep_ext hst.1 hreq
    have hx' : ExprRep W.ctx.program.exprs.nodes.val m_expr.val x := hn ▸ hx
    step with given_request_lookup hst.2.1 hreq1 hkey as ⟨o1, ho1⟩
    rcases ho1 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, hy, hsome⟩
    · dsimp only
      refine spec_bind (given_without_fallback_spec W.ctx m_expr l hx') ?_
      intro b hb
      rw [spec_ok]
      refine ⟨hst, hsm, ?_⟩
      rw [hb]
      simp [RowsReadE, ho, hnone]
    · dsimp only
      obtain ⟨cv, hcv, hrows⟩ := reqVal_rows hy
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hcv, bind_ok]
      cases cv with
      | Rows n =>
        simp only [spec_ok]
        obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
        refine ⟨hst, hsm, ?_⟩
        simp [RowsReadE, ho, hsome]
      | _ =>
        refine spec_bind (given_without_fallback_spec W.ctx m_expr l hx') ?_
        intro b hb
        rw [spec_ok]
        refine ⟨hst, hsm, ?_⟩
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

/-- What `rows_place` gives: the place of the list of rows `l` of the instance when reading a unit
along a path reads it (`World.RowsRead`), and none when it reads none. -/
def RowsPlace (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap) (I : Instance)
    (l : Nat) (o : Option eval.outcome.Place) : Prop :=
  match o with
  | none => ∀ D m, w.ctx.prog.definitions[I.definition]? = some D → D.member l = some m →
      ¬ w.RowsRead I l m
  | some p => ∃ D m, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
      w.RowsRead I l m ∧ PlaceRep nodes heap p ⟨I.frame l, m.expr⟩

theorem rowsPlace_mono {nodes : List ir.program.Node} {w : World} {heap heap' : eval.heap.Heap}
    {I : Instance} {l : Nat} {o : Option eval.outcome.Place} (he : HeapExtends heap heap')
    (h : RowsPlace nodes w heap I l o) : RowsPlace nodes w heap' I l o := by
  cases o with
  | none => exact h
  | some p =>
    obtain ⟨D, m, hD, hm, hr, hp⟩ := h
    exact ⟨D, m, hD, hm, hr, gv_placeRep_ext he hp⟩

/-- **`World::rows_place`**. -/
theorem rows_place_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap} (hn : nodes = W.ctx.program.exprs.nodes.val)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {inst l : Usize} {I : Instance} (hi : InstanceRep nodes heap inst.val I)
    (hl : l.val < nameLimit)
    (hroom : heap.cells.val.length + kidsSum heap heap.cells.val.length + 4 ≤ Usize.max) :
    eval.query.world.World.rows_place W heap inst l ⦃ r =>
      HeapGrow nodes 4 heap r.2 ∧ (CellsSmall heap → CellsSmall r.2) ∧
        RowsPlace nodes w r.2 I l.val r.1 ⦄ := by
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
    exact ⟨HeapGrow.refl hw 4, id, fun D m h => by rw [hD] at h; cases h⟩
  | some D =>
    rw [hD] at ho
    dsimp only at ho
    cases hm : D.member l.val with
    | none =>
      rw [hm] at ho
      subst ho
      simp only [spec_ok]
      exact ⟨HeapGrow.refl hw 4, id, fun D' m h => by
        rw [hD] at h
        simp only [Option.some.injEq] at h
        intro h'; subst h; rw [hm] at h'; cases h'⟩
    | some md =>
      rw [hm] at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      dsimp only
      have hx : ExprRep nodes m.expr.val md.expr := hn ▸ hmr.2.2.2
      step with rows_read_spec hwe hn hw hreq hi hl hx (by omega) as ⟨b, heap1, hst, hsm1, hb⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨hst.mono (by omega), hsm1, fun D' m' hD' hm' hr => ?_⟩
        rw [hD] at hD'
        simp only [Option.some.injEq] at hD'
        subst hD'
        rw [hm] at hm'
        cases hm'
        exact absurd (hb.mpr hr) (by simp)
      | true =>
        simp only [↓reduceIte]
        have hi1 := gv_instanceRep_ext hst.1 hi
        have hr1 : heap1.cells.val.length + 2 ≤ Usize.max := by have := hst.2.2; omega
        obtain ⟨fr, heap2, hfr, hst2, hfrr⟩ := make_frame_step (o := some l) (ol := some l.val) hwe
          hst.2.1 hr1 hi1 ⟨rfl, hl⟩
        have hsm2 := make_frame_small hwe hst.2.1 hr1 hi1 (o := some l) (ol := some l.val) ⟨rfl, hl⟩ hfr
        rw [hfr, bind_ok]
        exact (spec_ok _).mpr ⟨hst.trans hst2, fun h => hsm2 (hsm1 h), D, md, hD, hm, hb.mp rfl,
          hfrr, hx⟩

/-- What `row_at` decides: the instance is a row of the list at the key, at the position `k` when
one is given. -/
theorem row_at_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {inst key : Usize} {k : Option Usize} {J : Instance} {K : Key}
    (hi : InstanceRep nodes heap inst.val J) (hk : PathRep heap key.val K) :
    eval.query.world.row_at heap inst key k ⦃ b =>
      b = true ↔ ∃ j, J.path = K ++ [.position j] ∧ ∀ y, k = some y → j = y.val ⦄ := by
  unfold eval.query.world.row_at
  step with gv_instance_path hi as ⟨p, hp⟩
  generalize J.path = P at hp ⊢
  cases hp with
  | nil hc =>
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hc, bind_ok]
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj
    rw [hj] at *
    simp at *
  | @push _ b s K' g hc hb hs =>
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hc, bind_ok]
    cases s with
    | Label u =>
      cases g <;> simp only [SegRep] at hs
      simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj
      have := (List.append_inj' hj rfl).2
      simp at this
    | Application u =>
      cases g <;> simp only [SegRep] at hs
      simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj
      have := (List.append_inj' hj rfl).2
      simp at this
    | Position x =>
      cases g <;> simp only [SegRep] at hs
      rename_i xl
      obtain ⟨hx, -⟩ := hs
      subst hx
      dsimp only
      by_cases hbk : b = key
      · subst hbk
        have hKK : K' = K := given_pathRep_functional hb hk
        subst hKK
        simp only [↓reduceIte]
        cases k with
        | none =>
          simp only [spec_ok, true_iff]
          exact ⟨x.val, rfl, fun y hy => by cases hy⟩
        | some y =>
          simp only [spec_ok, decide_eq_true_eq]
          constructor
          · intro h
            subst h
            exact ⟨x.val, rfl, fun y' hy' => by cases hy'; rfl⟩
          · rintro ⟨j, hj, hjy⟩
            have := (List.append_inj' hj rfl).2
            simp only [List.cons.injEq, Segment.position.injEq, and_true] at this
            exact UScalar.eq_of_val_eq (this.trans (hjy y rfl))
      · simp only [hbk, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j hj
        have := (List.append_inj' hj rfl).1
        subst this
        exact fun _ => hbk (UScalar.eq_of_val_eq (given_pathRep_inj hw hb hk))

end Lemma.Link.QueryWorld
