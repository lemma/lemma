module
public import Proofs.Query.GivenVisitHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.graph plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}


open Closure QueryWorld QueryHnf Lemma.Machine

/-- Process the remaining suffix in closure order. The prefix invariant
counts shared rows once and carries all grants to the next visit. -/
theorem GraphHost.visits (hosted : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {c : Ctx} {W0 : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hkind : W0.kind = .Widening)
    (hwf : WfHeap nodes heap) (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hcells : heap.cells.val.length ≤ heapRoom)
    (closed : query.machine.Closed) (hgl : closed.givens.val.length ≤ heapRoom)
    (hgs : ∀ g ∈ closed.givens.val,
      GivenRep c W0.ctx.request.values.val heap ps (c.widening c.ann) g)
    (ends : Ends) (units : UnitDiscovery host m live W0.ctx c.prog)
    (space : 4 * heap.cells.val.length + 2 * closed.givens.val.length + 5 ≤ bound)
    (budget : ∀ k v, c.req k = some v → v.cost ≤ bound) :
    ∀ n : Nat, ∀ (W : query.world.World) (b : GraphBuilder) (met : Consulted) (i : Usize),
      i.val + n = closed.givens.val.length →
      RowsInv nodes c ps ends heap W0 (closed.givens.val.take i.val) (fun _ => False) 0 W b met →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
    try_givens_rows_loop (graphOps host) (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
        (context.DimensionBuffer.Blanket host) (UnitBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) W heap b closed met ends state i ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,o,i,_) ← try_givens_rows_loop Lemma_irEvalQueryGraphEdgeBuffer
              Lemma_irEvalPathsPathBuffer knownSlot Lemma_irEvalContextSearchBuffer
              Lemma_irEvalContextDimensionBuffer Lemma_irEvalQueryGraphUnitBuffer
              (Lemma_irPlanPremisesTableBuffer _) W heap b closed met ends () i
            ok (a,t,o,i)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro W b met i len inv state prior here paid
    unfold try_givens_rows_loop
    conv in (loop _ (W,b,met,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i < closed.givens.len := by
      simpa using (show ¬ i.val < closed.givens.val.length by omega)
    simp only [uncurry,try_givens_rows_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro W b met i len inv state prior here paid
    unfold try_givens_rows_loop
    conv in (loop _ (W,b,met,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have lt : i.val < closed.givens.val.length := by omega
    have more : i < closed.givens.len := by simpa using lt
    have get := List.getElem?_eq_getElem lt
    have item := hgs _ (List.getElem_mem lt)
    have take : closed.givens.val.take (i.val + 1) =
        closed.givens.val.take i.val ++ [closed.givens.val[i.val]] := by
      rw [List.take_add_one,get]; rfl
    simp only [try_givens_rows_loop.body,more,↓reduceIte,vec_index_ok get,bind_ok]
    obtain ⟨⟨r,w,o,k,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (hosted.given_visit cache cells here paid hkind hwf hS hrep hδ hcells
        _ item ends inv units (by simp; omega) budget)
    case inr =>
      change r = .Err reason at eq
      subst r
      rw [run]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨d,w1,o1,k1,⟨⟩⟩,direct,valid⟩ :=
      spec_imp_exists (given_rows_spec hkind hwf hS hrep hδ hcells (by simp; omega)
        _ item ends inv)
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    rw [run,direct]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases d with
    | Err reason =>
      simp only [WorldId.from_err,bind_ok,uncurry,spec_ok]
      exact .granted a h1 p1 rfl
    | Ok value =>
      obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have next : j.val = i.val + 1 := by rw [js]; simp
      simp only [inc,bind_ok]
      refine WorldEnded.after_writes a paid ?_
      refine ih w1 o1 k1 j (by omega) ?_ h1 p1
      rw [next,take]
      exact valid

end Lemma.Ir.Execution
