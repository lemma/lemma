module
public import Proofs.Query.QueryStart
public import Proofs.Bounds.WideGuard
public import Proofs.Query.ConditionBoth

/-! A widening round already pays for the maximum strict arity at every
made place. The slot table may contain additional places. Its actual
length is part of the retained world, independent of edge traffic. -/

@[expose] public section

open Aeneas.Std Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Size Conditions PlanRoom QueryGraph QueryDepthW QueryDepthW.Rank

theorem query_edge_limit (c : Ctx) (S : Start) (cells : Nat) :
    edgeLimit c.prog ((c.widening c.ann).places c.ann S) ≤ queryInitial c S cells := by
  let w := c.widening c.ann
  let P := w.places c.ann S
  have step : max 4 c.prog.mostParts ≤ stepAdds (capsOf c w S) c.prog.mostParts
      c.requestPaths c.valueCost P (w.runs c.ann S) (w.width c.ann S) (w.cost c.ann S) := by
    unfold stepAdds advanceLen computeLen stepOfLen runLen astepLen
    omega
  have many := Nat.mul_le_mul (show P ≤ 3 * P by omega) step
  exact many.trans (by
    simp only [queryInitial,weightedRoundAdds,RetryMode.round,w,P]
    omega)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride keySize : Usize} {bound cells P fee U : Nat}
    {C : Caps} {ctx : context.Ctx} {nodes : List ir.program.Node} {c : Ctx} {S : Start} {rt : Rate}
    {pi : outcome.Place} {π : Place} {W : query.world.World} {h : heap.Heap} {ps : List Place}
    {es : List Entry} {before : query.machine.Closed} {pending : Option query.machine.Requireds}

theorem ClosureHost.wide_budget
    (b : ClosureHost host m live word entry place flag record row stride bound)
    (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (out : OutputStorage host m live bound) (memoSize : es.length ≤ bound)
    (stage : QueryStage C ctx nodes c S P rt fee U cells pi π W h ps)
    (setup : Setup c c.ann) (law : TotalLaw c es)
    (count : before.givens.val.length ≤ P)
    (made : ∀ ms, pending = some ms → ms.made.val.length ≤ P)
    (edges : edgeLimit c.prog P ≤ bound) (space : cells + 1 ≤ bound) :
    ∀ ms, pending = some ms → ∀ rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps,
      ActiveReady rows.region host m live word entry out.header out.flag bound es ∧ es.length ≤ bound ∧
      before.givens.val.length ≤ bound ∧ SlotsAt query.machine.KeySet host m live keySize ∧
      (ms.sets.val.length + 1) * keySize.val < 2 ^ (m.bits - 1) := by
  intro ms saved rows
  have used := (held_le_owes _ _ _).trans stage.size
  unfold held at used
  rw [rows.table.1.length_eq] at used
  have sets := rows.slots
  have active := (rows.traffic setup law).trans
    ((Nat.mul_le_mul_right (max 4 c.prog.mostParts) (made ms saved)).trans edges)
  have places := (Nat.le_mul_of_pos_right P (show 0 < max 4 c.prog.mostParts by omega)).trans edges
  have words : bound * word.val < 2 ^ (m.bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ bound)
      (b.records.merge.wordSize.trans (by decide))) b.layout.cells
  exact ⟨⟨⟨b.records.merge,b.records.width,b.layout.room,words,b.layout.cells,b.layout.start⟩,
    out.prune.headers,out.prune.marks,active,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ memoSize) words,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ memoSize) out.prune.headerBytes,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ memoSize) out.prune.flagBytes⟩,
    memoSize,count.trans places,keys,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show ms.sets.val.length + 1 ≤ bound by omega)) bytes⟩

end Lemma.Ir.Execution
