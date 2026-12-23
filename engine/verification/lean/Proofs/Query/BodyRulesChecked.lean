module
public import Proofs.Query.BodyCoreChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

theorem RecordHost.body_rules (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header stride 8)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    (space : held W h + 4 ≤ bound) (size : 6 * (h.cells.val.length + 2) + 2 ≤ bound)
    {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {el : Elems} {T : Thunk → Prop} (ht : ThunksOf nodes h el.elems T) :
    W.body_rules (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (steps_lists.MapBuffer.Blanket host) h pi rep reads el state ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (out,t,g,a,d,k,_) ← W.body_rules Lemma_irEvalQueryWorldRecordBuffer directIds
              Lemma_irEvalSteps_listsMapBuffer h pi rep reads el ()
            ok (out,t,g,a,d,k))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1),r.2.2.2.2.2.2) ⦄ := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨n,hn,hcase⟩ := bodyNode2_of_expr A.rep.2
  have node : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some n :=
    A.known.core.nodesEq ▸ hn
  rcases hcase with ⟨-,hb⟩ | ⟨l,y,ul,ub,pb,mb,hbo,hb,hul,hub,hpb,hmb⟩
  · simp only [body_rules_none _ _ _ _ node hb,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  simp only [body_rules_some _ _ _ _ node hb]
  refine b.body_core rows here paid hS A layout items budget caps space size hB hr ht
    hbo hul hub ?_
  intro product map
  have eq := (hpb.mp product).symm.trans (hmb.mp map)
  cases eq

end Lemma.Ir.Execution
