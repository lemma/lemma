module
public import Proofs.Machine.BodyWriter
public import Proofs.Machine.ScanCore
public import Proofs.Machine.RunPlace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

variable {M : Type}

/-- Start each operation with the history of the preceding operation.
A failed operation never provides a live continuation. -/
structure Continues (ops : eval.machine.TotalHost M) (live : M → Prop)
    (blocked : eval.storage.Stop → Prop) (state : M)
    {bound : Nat} (writer : PlaceWriter M bound) : Prop where
  table : writer.table = ops.tableIndexBufferInst
  slot : writer.slot = ops.plantypingSlotSelfPlaceInst
  start : writer.live state
  next : ∀ {s}, writer.live s → live s
  stop : ∀ {reason}, writer.failed reason → blocked reason

structure TotalModel (ops : eval.machine.TotalHost M) (E : List Entry) (W : Nat) where
  live : M → Prop
  blocked : eval.storage.Stop → Prop
  limit : ∀ {reason}, Stopped W reason → blocked reason
  rules : ∀ {state}, live state → ∀ {n}, n < Usize.max → n ≤ 2 * W →
    ∃ writer : PlaceWriter M n, Continues ops live blocked state writer
  bodies : ∀ {state}, live state → ∀ cells {places}, places < Usize.max →
    cells ≤ W → places ≤ 2 * W →
    ∃ writer : BodyWriter M cells places,
      Continues ops live blocked state writer.toPlaceWriter ∧ writer.rows = ops.steps_listsMapBufferInst
  values : ∀ {state}, live state → ∃ writer : SweepReader M W,
    Continues ops live blocked state writer.toPlaceWriter ∧ writer.frames = ops.cellsFrameBufferInst ∧
      writer.search = ops.contextSearchBufferInst
  visit : ∀ {state}, live state → ∀ (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place},
    (Determinism c) → (IsAnswer c E) →
    (∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) →
    (∀ e ∈ E, e.outcome.DimBounded) → (NumsFit E) →
    (∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) →
    ∀ {rates : RunRates}, (rates.Valid c E) → (WorkFor c E W) →
    ∀ (trail : eval.machine.Trail), (trail.key.val = c.prog.maxKey) →
    (heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail.named) →
    (AnswerEnv ctx heap c memo es0) →
    (∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place) →
    (PlaceRep ctx.program.exprs.nodes.val heap root π0) →
    (∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0) →
    (trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0) →
    (named.Inv ctx c heap (Memo.ofEntries es0) trail.named) →
    ops.visit state ctx heap memo trail root ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok next => live next ∧ RunPost named ctx c E heap es0 π0 trail rates r.2 ⦄

end Lemma.Machine
