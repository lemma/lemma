module
public import Proofs.Machine.StepUse
public import Proofs.Paths.Facts
public import Proofs.Machine.PathsFound

/-! What the machine uses of `NamedPaths::step`, the rule of a place as the machine runs it: the
rule of `eval.steps.step`, but for a `given` whose supplied value names paths, which it follows
from what it has found of them already.

`NamedModel` states it: an invariant of what is found, the cursors that a place may be stepped with,
and what a step gives. The machine is proven from a model; `Proofs/Machine/NamedProof.lean` gives
the model of the Rust. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

/-- What a step of the machine gives for the place `π`, from the heap `heap` and what is found
`named`, when it gives the heap `heap'` and `named'`. -/
def NamedStepPost (size : eval.paths.NamedPaths → Nat) (ctx : eval.context.Ctx) (c : Ctx)
    (es : List Entry) (π : Place) (refReads : List Place) (keep : Bool)
    (heap : eval.heap.Heap) (named : eval.paths.NamedPaths)
    (r : core.result.Result eval.outcome.Stepped eval.storage.Stop)
    (heap' : eval.heap.Heap) (named' : eval.paths.NamedPaths)
    (cursor : Usize → Prop) : Prop :=
  match r with
  | .Err s =>
    -- one step cannot read the supplied value, or hold the places read on the paths that it names;
    -- or the heap has no room for the rule after the instances on the paths were found
    s = .Index ∧ heap'.cells.val.length + size named ≤ heap.cells.val.length + size named' ∧
      (stepRoom < refReads.length + suppliedCost c π ∨
        heapRoom < heap'.cells.val.length)
  | .Ok (.Done rs o) =>
    ∃ rs' o', OutcomeRep ctx.program.exprs.nodes.val heap' o o' ∧
      (keep = true → List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') rs.val rs') ∧
      Step c (Memo.ofEntries es) π rs' o' ∧
      heap'.cells.val.length + size named ≤ heap.cells.val.length + size named' + 18 +
        4 * max rs'.dedup.length o'.listLen + suppliedCost c π + shapeCost π
  | .Ok (.Need q k) =>
    ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧ Memo.ofEntries es πq = none ∧
      Forced c (Memo.ofEntries es) π πq ∧ cursor k ∧
      heap'.cells.val.length + size named ≤ heap.cells.val.length + size named' + 18 +
        suppliedCost c π + shapeCost π

/-- What the machine uses of `NamedPaths::step`. -/
structure NamedModel where
  /-- What is found of the paths that supplied values name is right, for a heap and a memo. -/
  Inv : eval.context.Ctx → Ctx → eval.heap.Heap → Memo → eval.paths.NamedPaths → Prop
  /-- The cache records exactly the path IDs whose facts are available. -/
  paths : ∀ {ctx c heap M n}, Inv ctx c heap M n →
    ∃ ps, PathsSpec.PathsInv ctx heap c n.paths ps
  found : ∀ {ctx c heap M n}, Inv ctx c heap M n →
    ∃ qs As, FoundRep ctx.program.exprs.nodes.val heap c M n.index n.found.val qs As
  /-- What is found only grows. -/
  Ext : eval.paths.NamedPaths → eval.paths.NamedPaths → Prop
  /-- The cursors that a place may be stepped with. -/
  Cursor : eval.context.Ctx → Ctx → eval.outcome.Place → eval.heap.Heap → eval.outcome.Memo →
    eval.paths.NamedPaths → Usize → Prop
  /-- The paths found. -/
  size : eval.paths.NamedPaths → Nat
  size_eq : ∀ n, size n = n.found.val.length
  ext_refl : ∀ n, Ext n n
  ext_trans : ∀ {a b d}, Ext a b → Ext b d → Ext a d
  size_mono : ∀ {a b}, Ext a b → size a ≤ size b
  /-- The paths found are paths that the request names. -/
  size_le : ∀ {ctx c heap M n}, Inv ctx c heap M n → size n ≤ c.requestPaths
  inv_mono : ∀ {ctx c heap heap' M M' n}, Inv ctx c heap M n → HeapExtends heap heap' →
    WfHeap ctx.program.exprs.nodes.val heap' → M.Le M' → Inv ctx c heap' M' n
  /-- Nothing is found at first. -/
  new : ∀ (ctx : eval.context.Ctx) (c : Ctx) (heap : eval.heap.Heap) (M : Memo),
    CtxRep ctx heap c → ∃ n, eval.paths.NamedPaths.new ctx.program.root = .ok n ∧
      Inv ctx c heap M n ∧ size n = 0
  cursor_start : ∀ ctx c place heap memo n, Cursor ctx c place heap memo n 0#usize
  cursor_mono : ∀ {ctx c place heap heap' memo memo' n n' k},
    Cursor ctx c place heap memo n k → HeapExtends heap heap' →
    memo.entries.val <+: memo'.entries.val → Ext n n' → Cursor ctx c place heap' memo' n' k
  /-- A step from the memo of an answer, for a place that has a rule in a memo that has what the
  memo has: it is sound, the place that it needs has no entry and is read by every rule of the
  place, and it stops only when one step cannot read a supplied value or hold the places read on its
  paths, or when the heap has no room for the rule. -/
  step : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (memo : eval.outcome.Memo)
    (es : List Entry) (named : eval.paths.NamedPaths) (place : eval.outcome.Place) (π : Place)
    (k : Usize) (keep : Bool) (M' : Memo) (rs' : List Place) (o' : Outcome),
    AnswerEnv ctx heap c memo es → HeapStepRoom heap → Inv ctx c heap (Memo.ofEntries es) named →
    PlaceRep ctx.program.exprs.nodes.val heap place π →
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    StepSide c (Memo.ofEntries es) π → Cursor ctx c place heap memo named k →
    (Memo.ofEntries es).Le M' → Step c M' π rs' o' → o'.DimBounded →
    ∃ r named' heap', eval.paths.NamedPaths.step named ctx heap memo place k keep =
        .ok (r, named', heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      Ext named named' ∧ Inv ctx c heap' (Memo.ofEntries es) named' ∧
      NamedStepPost size ctx c es π rs' keep heap named r heap' named'
        (Cursor ctx c place heap' memo named')

end Lemma.Machine
