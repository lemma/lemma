module

public import Proofs.Query.RustLists2Keyed
public import Proofs.Query.RustAStep

/-! **`keyedPost_holds`**, the premise `KeyedPost` of
`astep_keyed_spec` from the environment of `abstract_step` (`AStepEnv`) and the premises of
`keyed` over the lists of the list place (`KeyedPrem`): `keyed_spec`, the table of depths and the
places `more` unchanged, an error at a place not given (`keyedErr_not`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Link.QuerySearch Lemma.Link.QueryAStep

/-- The environment of `abstract_step` gives the pure environment of `keyed_out`. -/
theorem astepEnv_pureEnvR {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R) : PureEnvR ctx heap w.ctx :=
  ⟨E.hC.1, E.hWf.1, E.hw, E.hδ, E.hcs, E.hWf.2.2.2.2⟩

/-- **`KeyedPost`** (premise of `astep_keyed_spec`) at `unique l` and `index l`. -/
theorem keyedPost_holds (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (K : KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (AbsStep.repOf (hideR ps R)))) :
    KeyedPost ctx heap depths limit rr place lI more w ps ⟨Φ, x⟩ := by
  unfold KeyedPost
  refine spec_mono (keyed_spec hraise E.hW (astepEnv_pureEnvR E) E.hn E.hrr E.hA E.hg E.hsz hxb
    hp.1 hp.2 hl K) ?_
  rintro ⟨res, heap'⟩ ⟨hx, hw', hcs', herr, hok, -⟩
  refine ⟨hx, hw', hcs', depthRep_extend hx E.hD, fun q hq => ?_, fun r hr => ⟨rfl, hok r hr⟩⟩
  obtain ⟨σ, hq', hn⟩ := keyedErr_not (herr q hq)
  exact ⟨σ, [], [], hq', hn, by simp, .nil, by simp, by simp⟩

/-- **`KeyedGrow`** (the additive room) at `unique l` and `index l`: `keyed` adds at most
`G` cells for any `G` at least `keyedListGrow` of its pinned list. -/
theorem keyedGrow_holds (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool} {G : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (K : KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (AbsStep.repOf (hideR ps R))))
    (hG : ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
      keyedListGrow w.ctx.prog (AbsStep.repOf (hideR ps R)) ts ≤ G) :
    KeyedGrow ctx heap limit rr place lI G :=
  spec_mono (keyed_spec hraise E.hW (astepEnv_pureEnvR E) E.hn E.hrr E.hA E.hg E.hsz hxb
    hp.1 hp.2 hl K) fun _ h => h.2.2.2.2.2.1 G hG

/-- **`keyed` ends `Err` exactly when what it looks up is not given** (`KeyedDone`). -/
def KeyedDet (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (place : eval.outcome.Place) (lI : Usize) (w : World)
    (ps : List Place) (R : Place → ARec) (Φ : Ir.Frame) (l : Expr) : Prop :=
  eval.query.astep.lists.keyed ctx heap { ctx, reps := rr, limit } place lI ⦃ r =>
    (∀ q, r.1 = .Err q → ¬ KeyedDone w ps R Φ l) ∧ (∀ res, r.1 = .Ok res → KeyedDone w ps R Φ l) ⦄

/-- **`KeyedDet`** at `unique l` and `index l`. -/
theorem keyedDet_holds (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (K : KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (AbsStep.repOf (hideR ps R)))) :
    KeyedDet ctx heap limit rr place lI w ps R Φ l :=
  spec_mono (keyed_spec hraise E.hW (astepEnv_pureEnvR E) E.hn E.hrr E.hA E.hg E.hsz hxb
    hp.1 hp.2 hl K) fun _ h => h.2.2.2.2.2.2

end Lemma.Link.QueryLists
