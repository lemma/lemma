module
public import Proofs.Query.SuppliedRowsHost
public import Proofs.Query.OpenUnitsHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.graph plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}


open Closure QueryWorld QueryHnf Lemma.Machine

/-- A consultation follows the actual branch, including the absence of a
declaration or supplied value. Only open members need unit discovery. -/
theorem GraphHost.consult (hosted : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {c : Ctx} {W0 : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hkind : W0.kind = .Widening)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hcells : heap.cells.val.length ≤ heapRoom) {G : List eval.query.machine.GivenAt}
    (g : eval.query.machine.GivenAt)
    (hg : GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g)
    (ends : eval.query.graph.Ends) {W : eval.query.world.World}
    {b : eval.query.graph.GraphBuilder} {met : eval.query.graph.Consulted}
    (I : RowsInv nodes c ps ends heap W0 G (OwnOf c ps ends g) 1 W b met)
    (units : UnitDiscovery host m live W0.ctx c.prog)
    (space : 4 * heap.cells.val.length + 2 * G.length + 5 ≤ bound)
    (budget : ∀ k v, c.req k = some v → v.cost ≤ bound) :
    try_consults_rows (graphOps host) (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
        (context.DimensionBuffer.Blanket host) (UnitBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) W heap b g met ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,o,i,_) ← try_consults_rows Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer knownSlot Lemma_irEvalContextSearchBuffer
              Lemma_irEvalContextDimensionBuffer Lemma_irEvalQueryGraphUnitBuffer
              (Lemma_irPlanPremisesTableBuffer _) W heap b g met ends ()
            ok (a,t,o,i)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  obtain ⟨p,rfl,hW⟩ := I.world
  obtain ⟨ms,pairs,cnt,hix,hms,_,hb,hcnt,_⟩ := I.trie
  obtain ⟨Φ,l,fb,hp,_,_,hd,hl,_,hsup,_⟩ := hg
  subst hl
  have hctx := worldRep_ctx hW
  have hmsl := held_room hix.nodup hms
  obtain ⟨o,member,ho⟩ := spec_imp_exists
    (Lemma.Link.given_member hctx.1 hW.wfCtx.2.2.2.2 g.definition g.label)
  have neq : core.cmp.PartialEq.ne.trait_default
      eval.query.world.Kind.Insts.CoreCmpPartialEqKind W0.kind .Widening = ok false := by
    obtain ⟨bb,test,eq⟩ := spec_imp_exists (core.cmp.PartialEq.ne.trait_default.spec
      eval.query.world.Kind.Insts.CoreCmpPartialEqKind W0.kind .Widening (by
        show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq W0.kind .Widening ⦃ _ ⦄
        rw [kind_eq',spec_ok]; simp))
    rw [test]
    rw [hkind] at eq
    have no : bb = false := by simpa using eq
    rw [no]
  simp only [try_consults_rows,neq,bind_ok,massert,Bool.false_eq_true,not_false_eq_true,
    ↓reduceIte,member,core.option.Option.is_none]
  cases o
  case none =>
    simp only [Option.isNone_none,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
  rw [hd] at ho
  obtain ⟨D,mm,hD,hm⟩ : ∃ D mm, c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member g.label.val = some mm := by
    split at ho
    · contradiction
    · split at ho
      · contradiction
      · exact ⟨_,_,by assumption,by assumption⟩
  have supply :
      try_supplied_rows (graphOps host) (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
        (context.DimensionBuffer.Blanket host) {W0 with paths := p} heap b g met.paths ends state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,o,i,_) ← try_supplied_rows Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer knownSlot Lemma_irEvalContextSearchBuffer
              Lemma_irEvalContextDimensionBuffer {W0 with paths := p} heap b g met.paths ends ()
            ok (a,t,o,i)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
    cases hsv : g.supplied with
    | none =>
      simp only [try_supplied_rows,hsv,bind_ok,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) rfl
    | some rv =>
      rw [hsv] at hsup
      obtain ⟨RV,hreq,hRV⟩ := hsup
      exact hosted.supplied_rows cache cells here paid hW hwf hS hrep hδ hcells g hp
        hD hm rv hsv hreq hRV hb met.paths hix hms ends (by omega) (budget _ _ hreq)
  refine spec_bind supply ?_
  rintro ⟨r,w1,b1,paths1,t1⟩ ⟨xs,a,result⟩
  dsimp only at result ⊢
  rcases result with ⟨h1,p1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid a stop rfl
  have direct := WorldStorage.restore_four
    (try_supplied_rows Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
      knownSlot Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
      {W0 with paths := p} heap b g met.paths ends ())
  rw [same,bind_ok] at direct
  simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err =>
    simp only [bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .granted a h1 p1 rfl
  simp only [bind_ok]
  cases g.«open»
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted a h1 p1 rfl
  simp only [ite_true]
  have V := RoomUnit.vEnv_of_rep hctx hW.wfCtx hrep hS.planned.hshaped
  refine WorldEnded.after_writes a paid ?_
  refine spec_bind (hosted.open_units V units g ⟨D,mm,by rw [hd]; exact hD,hm⟩
    {met with paths := paths1} I.members.1
    (by have := I.members.2.1; dsimp only; omega) I.targets h1 p1) ?_
  rintro ⟨r2,met2,t2⟩ ⟨ys,ay,result⟩
  dsimp only at result ⊢
  rcases result with ⟨h2,p2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped p1 ay stop rfl
  have direct2 := WorldStorage.restore_pair
    (try_open_units Lemma_irEvalTableIndexBuffer Lemma_irEvalQueryGraphUnitBuffer
      (Lemma_irPlanPremisesTableBuffer _) W0.ctx g {met with paths := paths1} ())
  rw [same,bind_ok] at direct2
  cases r2 <;> simp only [direct2,uncurry,bind_ok,WorldId.from_err,spec_ok] <;>
    exact .granted ay h2 p2 rfl

end Lemma.Ir.Execution
