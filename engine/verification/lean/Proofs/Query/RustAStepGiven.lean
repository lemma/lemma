module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustAStepMet

/-! **The rule of a `given`** (`abstract_step` at `Node::Given`): the search in the mode `Pass` with
the places met on the paths that the supplied value names fixed (`reps.followed.met`), from what
`named_by` gives for those paths (`KnownOk`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QuerySearch Lemma.Link.Follow Lemma.Link.WorldEnsure

variable {w : Late.World} {A : Annotations} {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps}
  {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place}
  {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}

/-- **The entries met**, and what is known of the paths in the memo that has them. -/
theorem given_met (H : TS.Hyp w A) (hann : w.ctx.ann = A) {nodes : List ir.program.Node}
    (hg : Late.GoodP w A ⟨Φ, .given l fb⟩) {f : eval.paths.Followed}
    (hk : KnownOk nodes heap w ⟨Φ, .given l fb⟩ f) :
    ∃ es, List.Forall₂ (EntryRep nodes heap) f.met.val es ∧ (es.map (·.place)).Nodup ∧
      (∀ e ∈ es, Met w.ctx e) ∧ (∀ e ∈ es, Late.GoodP w A e.place ∧ Late.Rooted w A e.place) ∧
      es.length ≤ stepRoom ∧
      GivenKnown nodes heap w.ctx ⟨Φ, .given l fb⟩ es f.known := by
  by_cases hs : Φ.instance.argument l = none ∧ ∃ rv, w.ctx.req (Φ.keyOf l) = some rv
  · obtain ⟨hb, rv, hr⟩ := hs
    obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
    obtain ⟨-, -, hd, D, m, hD, hm, -, -⟩ := TS.GivenP.given_ctx H hP
    rw [hd] at hD
    obtain ⟨es, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk.1 Φ l fb rv D m rfl hb hD hm hr
    refine ⟨es, h1, h2, h3, hann ▸ h4, h5, ?_⟩
    intro l' fb' rv' he _ hr'
    cases he
    change w.ctx.req (Φ.keyOf l) = some rv' at hr'
    rw [hr] at hr'
    cases hr'
    refine ⟨h6, fun D' m' hD' hm' => ?_⟩
    change w.ctx.prog.definitions[Φ.instance.definition]? = some D' at hD'
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact ⟨h7, h8⟩
  · have hnone : ∀ (Φ' : Ir.Frame) (l' : Nat) (fb' : Option Expr) (rv : ReqVal),
        (⟨Φ, .given l fb⟩ : Place) = ⟨Φ', .given l' fb'⟩ → Φ'.instance.argument l' = none →
        w.ctx.req (Φ'.keyOf l') ≠ some rv := by
      intro Φ' l' fb' rv h h1 h2
      cases h
      exact hs ⟨h1, rv, h2⟩
    refine ⟨[], by rw [hk.2 hnone]; exact .nil, List.nodup_nil, by simp, by simp, by simp, ?_⟩
    intro l' fb' rv h1 h2 h3
    cases h1
    exact (hs ⟨h2, rv, h3⟩).elim

theorem given_searchAt (W : QWorld w A) (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hk : KnownOk ctx.program.exprs.nodes.val heap w ⟨Φ, .given l fb⟩ rr.followed)
    : ∃ es, SearchAt w A ⟨ctx, rr⟩ heap gv (metR w gv es R) place ⟨Φ, .given l fb⟩
        .Pass rr.followed.met.val es ∧
      PinnedF w (metR w gv es R) (modeOf (.given l fb)) es ∧
      ∀ e ∈ es, Late.GoodP w A e.place ∧ Late.Rooted w A e.place := by
  obtain ⟨es, h1, h2, h3, h4, h5, h6⟩ := given_met P.env.fam.hyp P.env.ann Q.good hk
  have Sr : SearchAt w A ⟨ctx, rr⟩ heap gv (metR w gv es R) place ⟨Φ, .given l fb⟩ .Pass
      rr.followed.met.val es :=
    { toRepsAt := metR_repsAt P
      toPlaceAt := Q
      fam := Or.inl (Or.inl trivial)
      step := searchStep_pass
      keyed := fun _ h => by rcases h with h | h <;> cases h
      fix := metR_fix W P.recs h2 h3 (fun e he => (h4 e he).1) _
      fixRep := h1
      fixLen := h5.trans (Nat.div_le_div_left (by decide) (by decide))
      known := h6
      values := fun h => by cases h }
  exact ⟨es, Sr, metR_pinned W P.recs h3 (fun e he => (h4 e he).1) _, h4⟩

/-- **The rule of a `given`**, as extracted. -/
theorem given_rule_spec (W : QWorld w A) (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hk : KnownOk ctx.program.exprs.nodes.val heap w ⟨Φ, .given l fb⟩ rr.followed)
    (more : alloc.vec.Vec eval.outcome.Place) (hmore : more.val.length ≤ heapRoom) :
    (do
      let s := alloc.vec.Vec.deref rr.followed.met
      let (r, heap1, more1) ←
        Lemma.Link.QueryLists.directSearch heap { ctx, reps := rr } place
          eval.query.astep.Mode.Pass s more
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← eval.query.astep.Gathered.into_result val
        ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r1, heap1, more1)) ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w A heap gv ⟨Φ, .given l fb⟩ more r ⦄ := by
  obtain ⟨es,Sr,pinned,_⟩ := given_searchAt W P Q hk
  exact search_rule_spec Sr trivial (fun e l ds ty => by simp) rfl (W.sufficient _ _ trivial)
    pinned (alloc.vec.Vec.deref rr.followed.met)
    (Lemma.Proofs.deref_val rr.followed.met) more hmore

end Lemma.Link.QueryAStep
