module
public import Proofs.Query.EndTailChecked
public import Proofs.ExecutionRow
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

variable {cell item header size : Usize}

def endAt (records : RecordBuffer M) (ids : table.IndexBuffer M)
    (rows : cells.RowBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (i k : Usize) (el : Elems) (state : M) :
    Result (core.result.Result Unit Halt × eval.query.world.World × heap.Heap × Elems × M) := do
  let (r,g,s) ← cells.try_element rows h i k state
  let flag ← eval.query.astep.lists.allocated r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch flag
  match cf with
  | core.ops.control_flow.ControlFlow.Continue t => endTail records ids W g t el s
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame Halt) residual
    ok (reason,W,g,el,s)

theorem RecordHost.end_at (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {i : Usize} {v : Value} {ts : List Thunk} (hv : ValueRep nodes h i.val v) (hts : v.asList? = some ts)
    (hb : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann π ⟨Ψ,e⟩)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 3) ≤ bound)
    (room : h.cells.val.length + 2 < Usize.max) {k : Usize} (hk : k.val < ts.length) :
    endAt (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.RowBuffer.Blanket host) W h i k el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← endAt Lemma_irEvalQueryWorldRecordBuffer directIds directRows W h i k el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  obtain ⟨⟨t,g⟩,read,grow,rep⟩ := spec_imp_exists
    (element_spec h i k v ts A.known.wf room hv hts hk)
  dsimp only at grow rep
  obtain ⟨xs,charge,mid,run⟩ := rows.element (length := 0) b.width here paid A.known.wf room
    (show h.cells.val.length + 1 ≤ bound by unfold held at space; omega) hv hts hk read
  have ax := charge.layout layout.cells items
  unfold endAt
  simp only [Lists.direct_element read,uncurry,eval.query.astep.lists.allocated,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases run with ⟨got,active,pass⟩ | ⟨reason,part,got,_,_,stop⟩
  case inr =>
    simp only [got,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [got,uncurry,bind_ok]
  obtain ⟨move,A1⟩ := A.grow grow.1 grow.2.1 (grow.2.2.2 A.known.core.small)
  refine WorldEnded.after_writes ax paid ?_
  refine b.end_tail active pass layout (caps.mono grow.1.1) ?_
    (budget.move A.known.core move) A1 rep ?_ (hel.mono grow.1 (List.prefix_refl ps))
  · have := grow.2.2.1
    unfold held at space ⊢
    omega
  · intro e Ψ eq
    exact hb e Ψ (eq ▸ List.getElem_mem hk)

end Lemma.Ir.Execution
