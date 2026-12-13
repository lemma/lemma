module
public import Proofs.Query.QueryAStepLookup
public import Proofs.Query.RustAStepAdd

/-! The actual node lookup, search mode and charge of a call from abstract_step.
Keep the loop premises before the semantic postcondition forgets them. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir Lemma.Link.QuerySearch
open Lemma.Link.HeapSpec Lemma.Ir.AbsStep

namespace Lemma.Link.QueryAStep

def directMode (n : ir.program.Node) : Option eval.query.astep.Mode :=
  match n with
  | .Project .. => some .Pass
  | _ => searchNode n

theorem directMode_of_search {n m} (h : searchNode n = some m) : directMode n = some m := by
  cases n <;> first | exact h | cases h

def OperandLimit : ir.program.Node → Prop
  | .And es | .Or es => es.val.length ≤ 2^55
  | _ => True

def Launch (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable)
    (limit : Usize) (rr : eval.query.astep.ReadReps) (p : eval.outcome.Place)
    (count budget : Nat) : Prop :=
  ∃ n mode, ∃ L : LoopEnv, ∃ Lim paid,
    eval.query.astep.is_element ctx heap p = ok false ∧
    ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ directMode n = some mode ∧
    LoopHyp L Lim ctx.program ctx.annotations ctx.tables ctx.request p mode rr limit ∧
    SearchCharge L ctx p paid ∧ (paid = uniformCharge L ∨ ∃ extra, paid = unaryPaid L.T extra) ∧
    L.heap0 = heap ∧ L.ps.length = count ∧ L.fixedR = [] ∧ L.fixedL = [] ∧
    WfHeap L.nodes L.heap0 ∧ CellsSmall L.heap0 ∧ DepthRep L.nodes L.heap0 depths ∧ DoneDom L ∧
    L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ budget

inductive Dispatch (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (p : eval.outcome.Place) (count budget : Nat) : Prop where
  | element : eval.query.astep.is_element ctx heap p = ok true →
      Dispatch ctx heap depths limit rr p count budget
  | search : Launch ctx heap depths limit rr p count budget →
      Dispatch ctx heap depths limit rr p count budget
  | operator {n} : eval.query.astep.is_element ctx heap p = ok false →
      ctx.program.exprs.nodes.val[p.expr.val]? = some n → directMode n = none → OperandLimit n →
      Dispatch ctx heap depths limit rr p count budget

theorem searchHyp {w A LL ctx heap depths limit rr gs R p} {π : Place} {mode Cr Cost Lim Ob}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hmode : modeOf' mode = modeOf π.expr)
    (leaves : ∀ fs rs o, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      SK w.ctx R gs (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (room : LoopRoom (searchEnv ctx heap w R gs π Cr Cost Ob) Lim rr)
    (node : NodeOk (searchEnv ctx heap w R gs π Cr Cost Ob) ctx p Lim) :
    LoopHyp (searchEnv ctx heap w R gs π Cr Cost Ob) Lim ctx.program ctx.annotations
      ctx.tables ctx.request p mode rr limit where
  nodes := rfl
  wfe := E.hn
  raise := ⟨E.hC.1,E.hWf.1,E.hδ,E.hWf.2.2.2.2⟩
  modeEq := hmode.symm
  values := fun h => (modeOf_ne_values π.expr (hmode.symm.trans (congrArg modeOf' h))).elim
  repsRep := E.hrr
  lim := E.hlimit
  wit := wit_of_ps witB_le
  reads := leaves
  room := room
  node := node

end Lemma.Link.QueryAStep
