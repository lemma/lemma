module
public import Proofs.Query.RoomLedgerElemsG
public import Proofs.Query.RustWorldGlobalReq

/-! The room of `compute`, route B, layer 4 (rd-run-13): **the tail of `compute`** (`Dr_rg`).
`rows_given` interns the key of the member (`path_push`, at most one cell) exactly when the place is
`given l fb` with no argument for `l` and a member `l` of a list type of rows (`RgPush`); otherwise
it interns nothing (`rows_given_cells`). The id of the place interns no cell (`id_L`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.QueryDepthW

/-- **`rows_given` pushes the key of the member at `π`**: `π` is `given l fb` with no argument for
`l`, and the member `l` of the definition of the instance is a list of rows. -/
def RgPush (w : World) (π : Place) : Prop :=
  ∃ (l : Nat) (fb : Option Expr) (D : Definition) (m : MemberDecl) (dd : Nat),
    π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))

/-- **The cells of `rows_given` at `π`**: one where it pushes the key of the member. -/
noncomputable def rgCost (w : World) (π : Place) : Nat := if RgPush w π then 1 else 0

theorem rowsGiven_rgPush {w : World} {π : Place} (h : Family.RowsGiven w π) : RgPush w π := by
  obtain ⟨l, fb, D, m, dd, he, ha, hD, hm, hT, -⟩ := h
  exact ⟨l, fb, D, m, dd, he, ha, hD, hm, hT⟩

/-- `World::rows_given` at a `given`, with its exact count of cells. -/
theorem rows_given_of_given_cells {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {pi : eval.outcome.Place} {Φ : Frame} (hf : FrameRep nodes heap pi.frame.val Φ)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (u : Usize) (fb : Option Usize) (l : Nat)
    (ofb : Option Expr) (hnode : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some (.Given u fb))
    {X : Expr} (hX : X = .given l ofb) (hu : NatRep u l) :
    eval.query.world.World.rows_given W heap pi ⦃ r =>
      r.2.cells.val.length ≤ heap.cells.val.length + rgCost w ⟨Φ, X⟩ ∧ RowsPath W heap pi r ⦄ := by
  unfold eval.query.world.World.rows_given
  rw [gv_index_ok hnode, bind_ok]
  dsimp only
  subst hX
  obtain ⟨hul, hl⟩ := hu
  subst hul
  step with with_call (gv_frame_instance hf) as ⟨inst,fi, hi⟩
  step with with_call (gv_instance_argument hi u) as ⟨o,arg, ho⟩
  cases o with
  | some t =>
    simp only [Option.isSome_some, ↓reduceIte, spec_ok]
    exact ⟨by omega,.inl rfl⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with with_call (gv_instance_definition hi) as ⟨d,defn, hd⟩
    obtain ⟨hdv, -⟩ := hd
    step with with_call (given_member hca.prog hca.tables d u) as ⟨o1,member, ho1⟩
    rw [hdv] at ho1
    cases hD : w.ctx.prog.definitions[Φ.instance.definition]? with
    | none =>
      rw [hD] at ho1
      subst ho1
      simp only [spec_ok]
      exact ⟨by omega,.inl rfl⟩
    | some D =>
      rw [hD] at ho1
      dsimp only at ho1
      cases hm : D.member u.val with
      | none =>
        rw [hm] at ho1
        subst ho1
        simp only [spec_ok]
        exact ⟨by omega,.inl rfl⟩
      | some md =>
        rw [hm] at ho1
        obtain ⟨m, rfl, hmr⟩ := ho1
        dsimp only
        step with with_call (Encode.row_definition_agree m.ty md.ty hmr.2.1) as ⟨o2,row, ho2n, ho2s⟩
        cases o2 with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte, spec_ok]
          exact ⟨by omega,.inl rfl⟩
        | some f =>
          obtain hT := ho2s f rfl
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          have hc1 : rgCost w ⟨Φ, .given u.val ofb⟩ = 1 := by
            unfold rgCost
            exact ite_eq_left_of_eq_true _ _ (eq_true ⟨u.val, ofb, D, md, f.val, rfl, ho, hD, hm, hT⟩)
          step with with_call (gv_instance_path hi) as ⟨path,ip, hpath⟩
          obtain ⟨key, heap1, hpush, hst, hkey⟩ := path_push_step (s := .Label u)
            (g := .label u.val) hwe hw hroom hpath ⟨rfl, hl⟩
          have hlen := path_push_len (s := .Label u) (g := .label u.val) hwe hw hroom hpath ⟨rfl, hl⟩
            hpush
          rw [hpush, bind_ok]
          have hreq1 := gv_requestRep_ext hst.1 hreq
          step with with_call (given_request_lookup hst.2.1 hreq1 hkey) as ⟨o3,lookup, ho3⟩
          rcases ho3 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, hy, hsome⟩
          · dsimp only
            rw [spec_ok]
            refine ⟨?_,.inr ⟨u,fb,inst,d,m,f,path,key,none,hnode,fi,arg,defn,member,row,ip,hpush,lookup,hlen⟩⟩
            show heap1.cells.val.length ≤ _
            rw [hc1]
            exact hlen
          · dsimp only
            obtain ⟨cv, hcv, hrows⟩ := reqVal_rows hy
            rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hcv, bind_ok]
            cases cv <;> simp only [spec_ok] <;>
              refine ⟨?_,.inr ⟨u,fb,inst,d,m,f,path,key,some v,hnode,fi,arg,defn,member,row,ip,hpush,lookup,hlen⟩⟩ <;> (show heap1.cells.val.length ≤ _; rw [hc1]; exact hlen)

/-- **`World::rows_given` with its exact count of cells**: `rows_given_spec_small` and at most
`rgCost w π` cells. -/
theorem rows_given_cells {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap} (hn : nodes = W.ctx.program.exprs.nodes.val)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {pi : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap pi π)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.rows_given W heap pi ⦃ r =>
      HeapStep nodes heap r.2 ∧ (r.1 = true ↔ Family.RowsGiven w π) ∧
        (CellsSmall heap → CellsSmall r.2) ∧
        r.2.cells.val.length ≤ heap.cells.val.length + rgCost w π ∧ RowsPath W heap pi r ⦄ := by
  refine spec_mono (spec_and (rows_given_spec_small hwe hn hca hw hreq hp hroom) ?_)
    fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  obtain ⟨hf, hx⟩ := hp
  obtain ⟨Φ, X⟩ := π
  dsimp only at hf hx
  have hx' : ExprRep W.ctx.program.exprs.nodes.val pi.expr.val X := hn ▸ hx
  cases hx' with
  | givenNone h hl =>
    exact rows_given_of_given_cells hwe hca hw hreq hf hroom _ none _ none h rfl hl
  | givenSome h hl he =>
    exact rows_given_of_given_cells hwe hca hw hreq hf hroom _ (some _) _ (some _) h rfl hl
  | _ =>
    unfold eval.query.world.World.rows_given
    rw [gv_index_ok (by assumption), bind_ok, spec_ok]
    exact ⟨Nat.le_add_right _ _,.inl rfl⟩

end Lemma.Link.QueryWorld
