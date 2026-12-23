module

public import Proofs.Query.WorldHeap
public import Proofs.Query.WorldStage
public import Proofs.Query.GraphGivens
public import Proofs.Encode.IntakeCtx
public import Proofs.Encode.IntakePaths
public import Proofs.Heap.Intern
public import Proofs.Heap.Parts
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenContext
public import Proofs.Steps.GivenRequest

/-! **A `given` whose lists are concrete**: `rows_given` of `world.rs`, whether the request gives the
rows of a list of rows or the `given` has no fallback (`RowsGiven`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- The request values of the Rust and of the specification are rows together. -/
theorem reqVal_cell {vals : List eval.request.ReqVal} {i : Nat} {y : Ir.ReqVal}
    (h : ReqValRep vals heap i y) :
    ∃ v, vals[i]? = some v ∧ ((∃ n, v = .Rows n) ↔ ∃ n, y = .rows n) := by
  cases h <;> exact ⟨_, by assumption, by simp⟩

/-- The context of the world of `compute` agrees with that of the plan and its request. -/
theorem At.env (A : At nodes c w R E id.val π pi W heap ps) (hS : Stage c w) :
    PathsSpec.PEnv nodes W.ctx heap c := by
  have h := A.known.core.ctx
  rw [hS.ctx] at h
  exact QueryGraph.pEnv_of A.known.wf h A.known.core.wfCtx hS.setup

/-- `World::rows_given` at a `given`. -/
theorem rows_given_of_given (hcx : w.ctx = c) (hwe : WfExprs nodes) (hca : Encode.CtxAgree W.ctx c.prog c.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request c.req) {Φ : Frame}
    (hf : FrameRep nodes heap pi.frame.val Φ) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (u : Usize) (fb : Option Usize) (l : Nat) (ofb : Option Expr)
    (hnode : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some (.Given u fb)) {X : Expr}
    (hX : X = .given l ofb) (hu : NatRep u l) (hfb : fb.isNone = ofb.isNone) :
    eval.query.world.World.rows_given Lemma_irEvalStepsApplicationBuffer W heap pi () ⦃ r =>
      Grew nodes heap r.2.1 1 ∧ ∃ b, r.1 = .Ok b ∧ (b = true ↔ RowsGiven w ⟨Φ, X⟩) ⦄ := by
  subst hcx
  have hg0 : Grew nodes heap heap 1 := (Grew.refl hw).mono (by omega)
  unfold eval.query.world.World.rows_given
  rw [Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok]
  dsimp only
  subst hX
  obtain ⟨hul, hl⟩ := hu
  subst hul
  refine spec_bind (gv_frame_instance hf) ?_
  rintro inst hi
  refine spec_bind (gv_instance_argument hi u) ?_
  rintro o ho
  cases o with
  | some t =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, spec_ok]
    obtain ⟨T, hT, -⟩ := ho
    refine ⟨hg0, _, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨l', fb', -, -, -, he, ha, -⟩
    simp only [Expr.given.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rw [hT] at ha
    cases ha
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (gv_instance_definition hi) ?_
    rintro d hd
    obtain ⟨hdv, -⟩ := hd
    refine spec_bind (given_member hca.prog hca.tables d u) ?_
    rintro o1 ho1
    rw [hdv] at ho1
    have hnot : ∀ (hc : ∀ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D →
        D.member u.val = some m → ∀ dd, ¬ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))),
        ¬ Family.RowsGiven w ⟨Φ, .given u.val ofb⟩ := by
      rintro hc ⟨l', fb', D, m, dd, he, -, hD, hm, hT, -⟩
      simp only [Expr.given.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hc D m hD hm dd hT
    cases hD : w.ctx.prog.definitions[Φ.instance.definition]? with
    | none =>
      rw [hD] at ho1
      subst ho1
      simp only [spec_ok]
      refine ⟨hg0, _, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact hnot fun D m h => by rw [hD] at h; cases h
    | some D =>
      rw [hD] at ho1
      dsimp only at ho1
      cases hm : D.member u.val with
      | none =>
        rw [hm] at ho1
        subst ho1
        simp only [spec_ok]
        refine ⟨hg0, _, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        exact hnot fun D' m h h' => by
          rw [hD] at h; cases h; rw [hm] at h'; cases h'
      | some md =>
        rw [hm] at ho1
        obtain ⟨m, rfl, hmr⟩ := ho1
        dsimp only
        refine spec_bind (Encode.row_definition_agree m.ty md.ty hmr.2.1) ?_
        rintro o2 ⟨ho2n, ho2s⟩
        cases o2 with
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, spec_ok]
          refine ⟨hg0, _, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          exact hnot fun D' m' h h' dd => by
            rw [hD] at h; cases h; rw [hm] at h'; cases h'; exact ho2n rfl dd
        | some f =>
          obtain hT := ho2s f rfl
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte]
          refine spec_bind (gv_instance_path hi) ?_
          rintro path hpath
          simp only [Lemma_irEvalStepsApplicationBuffer.extend,Std.bind_assoc]
          refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of hwe) (s := .Label u)
            (g := .label u.val) hw hroom hpath ⟨rfl, hl⟩) ?_
          rintro ⟨key, heap1⟩ ⟨hg1, hkey⟩
          have hext := hg1.1
          have hwf1 := hg1.2.1
          simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          have hreq1 := gv_requestRep_ext hext hreq
          have hrg : ∀ (hreqk : (∃ n, w.ctx.req (Φ.instance.path ++ [.label u.val]) =
              some (.rows n)) ∨ ofb = none), Family.RowsGiven w ⟨Φ, .given u.val ofb⟩ :=
            fun hreqk => ⟨u.val, ofb, D, md, f.val, rfl, ho, hD, hm, hT, hreqk⟩
          have hrg' : Family.RowsGiven w ⟨Φ, .given u.val ofb⟩ →
              (∃ n, w.ctx.req (Φ.instance.path ++ [.label u.val]) = some (.rows n)) ∨
                ofb = none := by
            rintro ⟨l', fb', D', m', dd, he, -, hD', hm', -, hr⟩
            simp only [Expr.given.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact hr
          have hfbn : fb.isNone = true ↔ ofb = none := by
            rw [hfb]
            cases ofb <;> simp
          refine spec_bind (given_request_lookup hwf1 hreq1 hkey) ?_
          rintro o3 ho3
          rcases ho3 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, hy, hsome⟩
          · dsimp only
            rw [spec_ok]
            refine ⟨hg1, _, rfl, ?_⟩
            show fb.isNone = true ↔ _
            rw [hfbn]
            constructor
            · intro h; exact hrg (Or.inr h)
            · intro h
              rcases hrg' h with ⟨n, e⟩ | e
              · rw [show Φ.instance.path ++ [Segment.label u.val] =
                  Φ.instance.path ++ [Segment.label u.val] from rfl, hnone] at e
                cases e
              · exact e
          · dsimp only
            obtain ⟨cv, hcv, hrows⟩ := reqVal_cell hy
            rw [Lemma.Link.HeapSpec.vec_index_ok hcv, bind_ok]
            cases cv with
            | Rows n =>
              simp only [spec_ok]
              obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
              exact ⟨hg1, _, rfl, iff_of_true rfl (hrg (Or.inl ⟨n', hsome⟩))⟩
            | _ =>
              simp only [spec_ok]
              refine ⟨hg1, _, rfl, ?_⟩
              show fb.isNone = true ↔ _
              rw [hfbn]
              have hnr : ∀ n, y ≠ .rows n := fun n e => by
                obtain ⟨_, e'⟩ := hrows.mpr ⟨n, e⟩
                cases e'
              constructor
              · intro h; exact hrg (Or.inr h)
              · intro h
                rcases hrg' h with ⟨n, e⟩ | e
                · rw [hsome] at e
                  cases e
                  exact absurd rfl (hnr n)
                · exact e

/-- **`World::rows_given`**: whether the place is a `given` whose lists are concrete
(`RowsGiven`). -/
theorem rows_given_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 64) :
    eval.query.world.World.rows_given Lemma_irEvalStepsApplicationBuffer W heap pi () ⦃ r =>
      (∃ b, r.1 = .Ok b ∧ (b = true ↔ RowsGiven w π)) ∧ Grew nodes heap r.2.1 1 ⦄ := by
  have E := A.env hS
  have hN := A.known.core.nodesEq
  have hroom := hfit.room (by omega)
  have hp := A.rep
  obtain ⟨Φ, x⟩ := π
  by_cases hx : ∃ l fb, x = .given l fb
  · obtain ⟨l, ofb, rfl⟩ := hx
    obtain ⟨u, fb, hn, hu, hfb⟩ : ∃ u fb, nodes[pi.expr.val]? = some (.Given u fb) ∧ NatRep u l ∧
        fb.isNone = ofb.isNone := by
      have h := hp.2
      cases h with
      | givenSome h hl _ => exact ⟨_, _, h, hl, rfl⟩
      | givenNone h hl => exact ⟨_, _, h, hl, rfl⟩
    refine spec_mono (rows_given_of_given hS.ctx A.exprs E.agree A.known.wf E.req hp.1 hroom u fb l ofb
      (hN ▸ hn) rfl hu hfb) ?_
    rintro r ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  · have hnr : ¬ RowsGiven w ⟨Φ, x⟩ := by
      rintro ⟨l, fb, -, -, -, he, -⟩
      exact hx ⟨l, fb, he⟩
    obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hp.2
    have hng : ∀ u fb, n ≠ .Given u fb := by
      rintro u fb rfl
      apply hx
      have h := hp.2
      cases h <;> simp_all
    unfold eval.query.world.World.rows_given
    rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
    cases n <;> first
      | exact absurd rfl (hng _ _)
      | (simp only [spec_ok]
         exact ⟨⟨_,rfl,iff_of_false Bool.false_ne_true hnr⟩, (Grew.refl A.known.wf).mono (by omega)⟩)

end Lemma.Link.WorldEnsure
