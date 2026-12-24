module
public import Proofs.ExecutionKeyStep
public import Proofs.ExecutionStacks
public import Proofs.ExecutionVetoStep
public import Proofs.ExecutionReference
public import Proofs.ExecutionCollect
public import Proofs.ExecutionArithmetic
public import Proofs.ExecutionUnitCost
public import Proofs.ExecutionMap
public import Proofs.ExecutionQuantifierStorage
public import Proofs.ExecutionFoldCost
public import Proofs.ExecutionFindReads
public import Proofs.ExecutionGiven
public import Specification.Ir.EvalStorage
public import Proofs.Memo.Denial
public import Proofs.Memo.Storage

/-! The stack keeps its allocation when a dependency completes. Each checked push
updates the same pending places and cursors as an ordinary machine step. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Machine

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.eval.storage

variable {M : Type}

/-- The allocator's observations belong to root storage and one physical memo, at its
actual point in the execution. -/
structure MemoBuffers (host : Storage M) (m : Machine) (state : M) (events : List Event) where
  live : M → List Event → Prop
  here : live state events
  place : Usize
  placeSize : place.val ≤ 16
  places : FreshHost outcome.Place host m live place
  entry : Usize
  word : Usize
  entrySize : entry.val ≤ 32
  wordSize : word.val ≤ 8
  entries : FreshHost outcome.Entry host m live entry
  slots : FreshHost Usize host m live word

/-- Each root or memo transition retains the actual translated call and its result.
The count bounds the requested entry position, including initial capacity. -/
inductive MemoAction (host : Storage M) (m : Machine) (state : M) (events : List Event) :
    M → Nat → List Event → Option Stop → Prop where
  | places {n : Usize} {next result} (b : MemoBuffers host m state events)
      (call : plan.premises.TableBuffer.Blanket.fresh outcome.Place host state n = ok (result,next)) :
      MemoAction host m state events next n.val (rootStorage n.val b.place.val)
        (match result with | .Ok _ => none | .Err reason => some reason)
  | start {n : Usize} {next result} (b : MemoBuffers host m state events)
      (call : outcome.Memo.try_with_capacity host n state = ok (result,next)) :
      MemoAction host m state events next n.val (memoStart n.val b.entry.val b.word.val)
        (match result with | .Ok _ => none | .Err reason => some reason)
  | write {e out : outcome.Memo} {value next result capacity}
      (b : MemoBuffers host m state events)
      (space : AtCapacity capacity host m b.live b.entry state events e.entries)
      (call : outcome.Memo.try_push host e value state = ok (result,out,next)) :
      MemoAction host m state events next (e.entries.val.length + 1)
        (memoWrite capacity b.entry.val b.word.val e.entries.val.length e.slots.val.length
          (Lemma.Bytes.grownSlots e.slots.val.length))
        (match result with | .Ok _ => none | .Err reason => some reason)

/-- Observations for the optional read and for the Boolean cell and its
index. All three are relative to the same prefix of the caller's history. -/
structure InspectionBuffers (host : Storage M) (m : Machine) (state : M) (events : List Event)
    (h : heap.Heap) (keep : Bool) (answer : Option Outcome) where
  live : M → List Event → Prop
  here : live state events
  capacity : Nat
  growth : Growth
  cell : Usize
  word : Usize
  place : Usize
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  placeSize : place.val ≤ 16
  room : InspectionStepRoom capacity growth cell word place host m live state events h keep answer

/-- A checked expression step, with the storage requested at this
point in the caller's history. -/
inductive StepAction (host : Storage M) (m : Machine) (state : M) (prior : List Event) :
    M → Place → Nat → List Event → Option Stop → Prop where
  | run {nodes h es memo p π keep next result out}
      (stores : Lemma.Link.Lists.MemoReads nodes h memo es)
      (operand : Lemma.Link.PlaceRep nodes h p π)
      (b : InspectionBuffers host m state prior h keep (Memo.ofEntries es π))
      (call : steps.try_step_veto host h memo p keep state = ok (result,out,next)) :
      StepAction host m state prior next ⟨π.frame,.isVeto π.expr⟩ h.cells.val.length
        (inspectionStepEvents b.capacity b.growth b.cell b.word b.place h keep (Memo.ofEntries es π))
        (match result with | .Ok _ => none | .Err reason => some reason)

  | literal {Φ h d length limit expr next result out}
      (size : literalWords expr = some limit)
      (shape : Literal d length limit)
      (few : Lemma.Link.ChunksFew h)
      (b : LiteralBuffers host m state prior h d length)
      (call : literalCall host state h d length = ok (result,out,next)) :
      StepAction host m state prior next ⟨Φ,expr⟩ h.cells.val.length b.events
        (match result with | .Ok _ => none | .Err reason => some reason)

  | reference {Φ ctx h memo np pending keep next result out expr s writes}
      (cost : ReferenceWrites host m state prior h expr writes)
      (call : stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
        ⟨s,state⟩ ctx h memo np pending keep = ok (result,⟨s,next⟩,out,np)) :
      StepAction host m state prior next ⟨Φ,expr⟩ h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | list {Φ} {h : heap.Heap} {p} {es : Slice Usize} {xs : List Expr} {ty next result out writes}
      (length : es.val.length = List.length xs)
      (cost : Collection (h.cells.val.length + xs.length) xs.length 8 writes)
      (call : steps.try_step_list (steps.ListBuffer.Blanket host)
        h p es state = ok (result,out,next)) :
      StepAction host m state prior next ⟨Φ,.list xs ty⟩ h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | junction {π : Place} {h : heap.Heap} {memo p b cursor}
      {es : Slice Usize} {next result out writes}
      (length : junctionLength π.expr = some es.val.length)
      (cost : JunctionWrites h.cells.val.length es.val.length writes)
      (call : steps.try_junction_at host h memo p b es cursor state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | keyed {π : Place} {h : heap.Heap} {ctx memo p l index cursor}
      {next result out writes limit x}
      (form : π.expr = Lemma.Link.Lists.keyedExpr index x)
      (cost : KeyStepCost limit writes)
      (call : steps_lists.try_step_keyed host ctx h memo p (l,index) cursor state =
        ok (result,out,next)) :
      StepAction host m state prior next π limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | lookup {π : Place} {h : heap.Heap} {ctx memo p table}
      {keys : Slice Usize} {next result out writes}
      (length : strictArity π.expr = some (keys.val.length + 1))
      (cost : StrictWrites h.cells.val.length (keys.val.length + 1) writes)
      (call : steps_lists.try_step_lookup host ctx h memo p table keys state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | strict {π : Place} {h : heap.Heap} {ctx memo p action}
      {es : Slice Usize} {next result out writes}
      (length : strictArity π.expr = some es.val.length)
      (cost : StrictWrites h.cells.val.length es.val.length writes)
      (call : steps.try_strict_step host ctx h memo p action es state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | unit {π : Place} {h : heap.Heap} {ctx memo p fields} {factors : Slice ir.program.Factor}
      {next result out writes}
      (shape : π.expr = .unit fields) (len : fields.length = factors.val.length)
      (cost : UnitCost m.bits h.cells.val.length factors.val.length 0 writes)
      (call : steps.try_step_unit host ctx h memo p factors state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | unitScale {π : Place} {h : heap.Heap} {ctx memo p measure unit}
      {next result out writes}
      (length : strictArity π.expr = some 1)
      (cost : StrictWrites h.cells.val.length 1 writes)
      (call : steps.try_step_size_of (units.SizeBuffer.Blanket host)
        ctx h memo p measure unit state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | endpoint {π : Place} {h : heap.Heap} {ctx memo p a first}
      {next result out writes}
      (length : strictArity π.expr = some 2)
      (cost : StrictWrites h.cells.val.length 2 writes)
      (call : steps_lists.try_step_end (steps_lists.EndBuffer.Blanket host)
        ctx h memo p a first state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | given {π : Place} {label : Nat} {fallback : Option Expr} {h : heap.Heap}
      {ctx memo pending np declared next result named out writes limit failure}
      (form : π.expr = .given label fallback)
      (bound : h.cells.val.length ≤ limit)
      (cost : InputWrites h.cells.val.length limit m.bits writes)
      (call : paths.NamedPaths.try_given host np ctx h memo pending declared state =
        ok (result,named,out,next))
      (stop : ∀ reason, failure = some reason → result = .Err reason) :
      StepAction host m state prior next π limit writes failure

  | find {π : Place} {a b : Expr} {h : heap.Heap} {ctx memo p body cursor limit}
      {next result out writes}
      (form : π.expr = .find a b)
      (bound : h.cells.val.length ≤ limit)
      (cost : FindWrites h.cells.val.length limit writes)
      (call : steps_lists.try_step_find (steps_lists.FindBuffer.Blanket host)
        ctx h memo p body cursor state = ok (result,out,next)) :
      StepAction host m state prior next π limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | quantifier {π : Place} {a b : Expr} {h : heap.Heap} {memo p body absorb cursor limit}
      {next result out writes}
      (form : π.expr = .any a b ∨ π.expr = .all a b)
      (bound : h.cells.val.length ≤ limit)
      (cost : BodyWrites h.cells.val.length limit writes)
      (call : steps_lists.try_step_quantifier (steps_lists.QuantifierBuffer.Blanket host)
        h memo p body absorb cursor state = ok (result,out,next)) :
      StepAction host m state prior next π limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | selection {π : Place} {a b : Expr} {h : heap.Heap} {ctx memo p body kind cursor limit}
      {next result out writes}
      (form : π.expr = .filter a b ∨ ∃ d, π.expr = .sort a b d)
      (bound : h.cells.val.length ≤ limit)
      (cost : SelectionWrites h.cells.val.length limit writes)
      (call : steps_lists.try_elementwise host ctx h memo p (body,kind) cursor state =
        ok (result,out,next)) :
      StepAction host m state prior next π limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | fold {π : Place} {a b : Expr} {h : heap.Heap} {ctx memo p body kind cursor limit}
      {next result out writes}
      (width : m.bits = Usize.numBits)
      (form : π.expr = .product a b ∨ ∃ t, π.expr = .sum a b t)
      (bound : h.cells.val.length ≤ limit)
      (cost : FoldStepWrites h.cells.val.length limit writes)
      (call : steps_lists.try_elementwise host ctx h memo p (body,kind) cursor state =
        ok (result,out,next)) :
      StepAction host m state prior next π limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | map {Φ : Frame} {a b : Expr} {h : heap.Heap} {memo p x y limit}
      {next result out writes}
      (bound : h.cells.val.length ≤ limit)
      (cost : MapWrites h.cells.val.length limit writes)
      (call : steps_lists.try_step_map (steps_lists.MapBuffer.Blanket host)
        h memo p x y state = ok (result,out,next)) :
      StepAction host m state prior next ⟨Φ,.map a b⟩ limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | pair {Φ : Frame} {expr a b : Expr} {h : heap.Heap} {ctx memo p limit action}
      {es : Slice Usize} {next result out writes}
      (form : expr = .append a b ∧ action = .Append ∨ expr = .top a b ∧ action = .Top)
      (bound : h.cells.val.length ≤ limit) (length : es.val.length = 2)
      (cost : StrictCost h.cells.val.length es.val.length limit action writes)
      (call : steps.try_strict_step host ctx h memo p action es state = ok (result,out,next)) :
      StepAction host m state prior next ⟨Φ,expr⟩ limit writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | binary {π : Place} {h : heap.Heap} {memo p kind keep} {op : ir.syntax.Op}
      {es : Slice Usize} {next result out writes args}
      (width : m.bits = Usize.numBits) (form : π.expr = .prim op.toIr args)
      (length : args.length = es.val.length)
      (active : arithmeticArity op.toIr args.length ∨ compares op.toIr ∧ args.length = 2)
      (cost : StrictCost h.cells.val.length es.val.length 0 (.Primitive op) writes)
      (call : steps.try_step_pair host h memo p kind es keep state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | unary {π : Place} {h : heap.Heap} {memo p ctx} {op : ir.syntax.Op}
      {es : Slice Usize} {next result out writes args}
      (width : m.bits = Usize.numBits) (form : π.expr = .prim op.toIr args)
      (length : args.length = es.val.length)
      (active : arithmeticArity op.toIr args.length ∨ compares op.toIr ∧ args.length = 2)
      (cost : StrictCost h.cells.val.length es.val.length 0 (.Primitive op) writes)
      (call : steps.try_strict_step host ctx h memo p (.Primitive op) es state = ok (result,out,next)) :
      StepAction host m state prior next π h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

  | application {Φ : Frame} {h : heap.Heap} {p f n fl nl}
      {args : Slice ir.program.Argument} {xs : List (Nat × Expr)} {next result out writes}
      (length : args.val.length = xs.length)
      (cost : Collection (h.cells.val.length + Φ.positions.length + xs.length + 2)
        xs.length 16 writes)
      (call : steps.try_step_apply (steps.ApplicationBuffer.Blanket host)
        h p f n args state = ok (result,out,next)) :
      StepAction host m state prior next ⟨Φ,.apply fl nl xs⟩ h.cells.val.length writes
        (match result with | .Ok _ => none | .Err reason => some reason)

/-- Each visited place retains its memo position and the vector returned
by the step. The ordinary evaluator retains neither. -/
inductive TraceItem : Type → Prop where
  | index : TraceItem Usize
  | reads : TraceItem (alloc.vec.Vec outcome.Place)

inductive StackHistory (host : Storage M) (m : Machine) (initial : M) (tracing : Bool) :
    M → stacks.PlaceStack → List Event → Prop where
  | start {s} (fresh : stacks.PlaceStack.new = ok s) : StackHistory host m initial tracing initial s []
  | push {state next s t p events b} (before : StackHistory host m initial tracing state s events)
      (atTop : Buffer.At b host state s.items s.top m events)
      (reserved : Backed host state next s.items (s.top.val+1) b.capacity)
      (pushed : stacks.PlaceStack.push s p = ok t)
      (passed : Passed m (events ++ b.events s.top)) :
      StackHistory host m initial tracing next t (events ++ b.events s.top)
  | memo {state next s prior n writes} (before : StackHistory host m initial tracing state s prior)
      (act : MemoAction host m state prior next n writes none)
      (passed : Passed m (prior ++ writes)) :
      StackHistory host m initial tracing next s (prior ++ writes)
  | step {state next s prior place n writes} (before : StackHistory host m initial tracing state s prior)
      (act : StepAction host m state prior next place n writes none)
      (passed : Passed m (prior ++ writes)) :
      StackHistory host m initial tracing next s (prior ++ writes)
  | retain {T : Type} {state next s prior b} {row out : alloc.vec.Vec T} {value : T} {k : Usize}
      (before : StackHistory host m initial tracing state s prior)
      (enabled : tracing = true) (item : TraceItem T)
      (observed : Buffer.At b host state row row.len m prior)
      (call : storage.append host state row value = ok (.Ok k,next,out))
      (passed : Passed m (prior ++ b.events row.len)) :
      StackHistory host m initial tracing next s (prior ++ b.events row.len)
  | pop {state s t p events} (before : StackHistory host m initial tracing state s events)
      (popped : stacks.PlaceStack.pop s = ok (p,t)) : StackHistory host m initial tracing state t events

variable {tracing : Bool} {host : Storage M} {m : Machine} {initial state : M}
  {s : stacks.PlaceStack} {events : List Event}

theorem StackHistory.passed (history : StackHistory host m initial tracing state s events) :
    Passed m events := by
  induction history with
  | start => simp [Passed]
  | push _ _ _ _ pass _ => exact pass
  | memo _ _ pass _ => exact pass
  | step _ _ pass _ => exact pass
  | retain _ _ _ _ _ pass _ => exact pass
  | pop _ _ ih => exact ih

/-- The host reports the capacity and its allocation decision at each observed state. -/
def StackHost (host : Storage M) (m : Machine) (initial : M) (tracing : Bool := false) : Prop :=
  ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∃ b : Buffer, b.At host state s.items s.top m events

/-- The buffers visible at a single step, independent of how its caller
arrived at this allocation history. -/
structure StepBuffers (host : Storage M) (m : Machine) (state : M) (events : List Event) : Prop where
  list :
    ∃ (live : M → List Event → Prop) (cell word header stride : Usize),
      live state events ∧ Collector Usize host m live heap.Heap.ids cell word header stride 8
  keyed :
    ∃ live : M → List Event → Prop, live state events ∧ Nonempty (KeyRowsHost host m live) ∧
      Nonempty (TableHost host m live)
  strict :
    ∃ live : M → List Event → Prop, live state events ∧ Nonempty (StrictHost host m live)
  application :
    ∃ (live : M → List Event → Prop) (cell word header stride : Usize),
      live state events ∧ Collector heap.Arg host m live heap.Heap.args cell word header stride 16
  reference :
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ReferenceHost host m state events h
  literal :
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ∀ {d length limit}, Literal d length limit →
      Nonempty (LiteralBuffers host m state events h d length)
  inspect :
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ∀ keep answer,
      Nonempty (InspectionBuffers host m state events h keep answer)

/-- The selected operator returns the actual post-allocation invariant.
    A StepAction records cost and call, but cannot by itself establish
    which successful writes occurred. -/
structure StepSupply (host : Storage M) (m : Machine) (state : M) (events : List Event)
    (resume : M → List Event → Prop) : Prop where
  list :
    ∃ (live : M → List Event → Prop) (cell word header stride : Usize),
      live state events ∧ (∀ {t xs}, live t xs → resume t xs) ∧ Collector Usize host m live heap.Heap.ids cell word header stride 8
  keyed :
    ∃ live : M → List Event → Prop, live state events ∧ (∀ {t xs}, live t xs → resume t xs) ∧ Nonempty (KeyRowsHost host m live) ∧
      Nonempty (TableHost host m live)
  strict :
    ∃ live : M → List Event → Prop, live state events ∧ (∀ {t xs}, live t xs → resume t xs) ∧ Nonempty (StrictHost host m live)
  application :
    ∃ (live : M → List Event → Prop) (cell word header stride : Usize),
      live state events ∧ (∀ {t xs}, live t xs → resume t xs) ∧ Collector heap.Arg host m live heap.Heap.args cell word header stride 16
  reference :
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ReferenceSupply host m state events h resume
  literal :
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ∀ {d length limit}, Literal d length limit →
      ∃ b : LiteralBuffers host m state events h d length, ∀ {t xs}, b.live t xs → resume t xs
  inspect :
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ∀ keep answer,
      ∃ b : InspectionBuffers host m state events h keep answer, ∀ {t xs}, b.live t xs → resume t xs

theorem StepBuffers.supply (b : StepBuffers host m state events) :
    StepSupply host m state events (fun _ _ => True) := by
  constructor
  · obtain ⟨live,c,w,h,k,here,buf⟩ := b.list
    exact ⟨live,c,w,h,k,here,fun _ => trivial,buf⟩
  · obtain ⟨live,here,keys⟩ := b.keyed
    exact ⟨live,here,fun _ => trivial,keys⟩
  · obtain ⟨live,here,runtime⟩ := b.strict
    exact ⟨live,here,fun _ => trivial,runtime⟩
  · obtain ⟨live,c,w,h,k,here,buf⟩ := b.application
    exact ⟨live,c,w,h,k,here,fun _ => trivial,buf⟩
  · exact fun h room => (b.reference h room).supply
  · intro h room d length limit shape
    obtain ⟨buf⟩ := b.literal h room shape
    exact ⟨buf,fun _ => trivial⟩
  · intro h room keep answer
    obtain ⟨buf⟩ := b.inspect h room keep answer
    exact ⟨buf,fun _ => trivial⟩

structure EvalHost (host : Storage M) (m : Machine) (initial : M) (tracing : Bool := false) : Prop where
  stack : StackHost host m initial tracing
  list : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∃ (live : M → List Event → Prop) (cell word header stride : Usize),
      live state events ∧ Collector Usize host m live heap.Heap.ids cell word header stride 8
  keyed : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∃ live : M → List Event → Prop, live state events ∧ Nonempty (KeyRowsHost host m live) ∧
      Nonempty (TableHost host m live)
  strict : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∃ live : M → List Event → Prop, live state events ∧ Nonempty (StrictHost host m live)
  application : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∃ (live : M → List Event → Prop) (cell word header stride : Usize),
      live state events ∧ Collector heap.Arg host m live heap.Heap.args cell word header stride 16
  reference : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ReferenceHost host m state events h
  literal : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ∀ {d length limit}, Literal d length limit →
      Nonempty (LiteralBuffers host m state events h d length)
  inspect : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max → ∀ keep answer,
      Nonempty (InspectionBuffers host m state events h keep answer)
  start : ∀ {state s events}, StackHistory host m initial tracing state s events →
    Nonempty (MemoBuffers host m state events)
  write : ∀ {state s events}, StackHistory host m initial tracing state s events →
    ∀ e : outcome.Memo, ∃ (b : MemoBuffers host m state events) (capacity : Nat),
      AtCapacity capacity host m b.live b.entry state events e.entries

theorem EvalHost.buffers (b : EvalHost host m initial tracing)
    (history : StackHistory host m initial tracing state s events) :
    StepBuffers host m state events :=
  ⟨b.list history, b.keyed history, b.strict history, b.application history, b.reference history, b.literal history, b.inspect history⟩

/-- Stack storage and the caller's invariant travel together. The
    original evaluator projects to the stack history, while callers
    that continue allocating keep a live observation of the same host. -/
structure EvalSupply (host : Storage M) (m : Machine) (initial : M) (tracing : Bool)
    (live : M → List Event → Prop) (running : M → stacks.PlaceStack → List Event → Prop) : Prop where
  active : ∀ {state s events}, running state s events ↔
    StackHistory host m initial tracing state s events ∧ live state events
  stack : ∀ {state s events}, running state s events → ∃ b : Buffer,
    b.At host state s.items s.top m events ∧
    ∀ {p t next}, stacks.PlaceStack.try_push host s state p = ok (.Ok (),t,next) →
      Passed m (events ++ b.events s.top) → live next (events ++ b.events s.top)
  buffers : ∀ {state s events}, running state s events → StepSupply host m state events live
  start : ∀ {state s events}, running state s events → ∃ b : MemoBuffers host m state events,
    ∀ {t xs}, b.live t xs → live t xs
  write : ∀ {state s events}, running state s events → ∀ e : outcome.Memo,
    ∃ (b : MemoBuffers host m state events) (capacity : Nat),
      AtCapacity capacity host m b.live b.entry state events e.entries ∧
      ∀ {t xs}, b.live t xs → live t xs

theorem EvalHost.supply (b : EvalHost host m initial tracing) :
    EvalSupply host m initial tracing (fun _ _ => True) (StackHistory host m initial tracing) := by
  refine ⟨by simp,?_,fun hist => (b.buffers hist).supply,?_,?_⟩
  · intro state s xs hist
    obtain ⟨buf,observed⟩ := b.stack hist
    exact ⟨buf,observed,fun _ _ => trivial⟩
  · intro state s xs hist
    obtain ⟨buf⟩ := b.start hist
    exact ⟨buf,fun _ => trivial⟩
  · intro state s xs hist memo
    obtain ⟨buf,cap,observed⟩ := b.write hist memo
    exact ⟨buf,cap,observed,fun _ => trivial⟩

/-- The extra heap layout is relevant only when an inspection is reached. -/
def InspectionLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ x, e.place.expr = .isVeto x → (work + 1) * 96 < 2 ^ (bits - 1)

structure StepLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop where
  inspection : InspectionLayout bits E work
  literal : LiteralLayout bits E work
  reference : ReferenceLayout bits E work
  list : ListLayout bits E work
  application : ApplicationLayout bits E work
  junction : JunctionLayout bits E work
  strict : StrictLayout bits E work
  arithmetic : ArithmeticLayout bits E work
  units : UnitLayout bits E work
  rows : RowLayout bits E work
  givens : GivenLayout bits E work
  finds : FindLayout bits E work
  quantifiers : QuantifierLayout bits E work
  selections : SelectionLayout bits E work
  folds : FoldLayout bits E work
  keyed : ∀ e ∈ E, ∀ index x, e.place.expr = Lemma.Link.Lists.keyedExpr index x →
    (3 * work + 4) * 96 < 2 ^ (bits - 1) ∧ (2 * work + 1) * 168 < 2 ^ (bits - 1) ∧
      max 65536 (3 * work + 1) * 24 < 2 ^ (bits - 1)

def StepStop (host : Storage M) (m : Machine) (initial : M) (E : List Entry)
    (work : Nat) (reason : Stop) (tracing : Bool := false) : Prop :=
  ∃ state s events next n writes,
    StackHistory host m initial tracing state s events ∧ n ≤ work ∧
    (∃ e ∈ E, StepAction host m state events next e.place n writes (some reason)) ∧
    Lemma.Link.PlanRoom.GrowthStop m (events ++ writes) reason

private theorem append_capacity {bits bound n work limit : Nat} {writes}
    (cells : (work + 2 * (work + work) + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + work) * 8 < 2 ^ (bits - 1))
    (boundFits : bound ≤ limit) (le : limit ≤ work) (few : n ≤ limit + limit)
    (charged : Collection (bound + 2 * n) n 8 writes) :
    Addressable bits writes :=
  have len := few.trans (Nat.add_le_add le le)
  have size := Nat.add_le_add (boundFits.trans le) (Nat.mul_le_mul_left 2 len)
  charged.layout
    (lt_of_le_of_lt (Nat.mul_le_mul_right 96 (Nat.add_le_add_right size 1)) cells)
    (lt_of_le_of_lt (Nat.mul_le_mul_right 8 (max_le_max le_rfl len)) items)

private theorem calculation_layout {bits work bound count E events} {e : Entry}
    {op : ir.syntax.Op} {args : List Expr}
    (fits : StepLayout bits E work) (mem : e ∈ E) (le : bound ≤ work)
    (width : bits = Usize.numBits) (form : e.place.expr = .prim op.toIr args)
    (length : args.length = count)
    (active : arithmeticArity op.toIr args.length ∨ compares op.toIr ∧ args.length = 2)
    (cost : StrictCost bound count 0 (.Primitive op) events) : Addressable bits events := by
  subst count
  have limits : args.length * 16 < 2 ^ (bits - 1) ∧ (work + 3) * 96 < 2 ^ (bits - 1) ∧
      max 65536 work * 16 < 2 ^ (bits - 1) := by
    rcases active with arity | ⟨cmp,two⟩
    · by_cases neg : op.toIr = .not
      · rw [neg] at arity form
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (by simpa [arithmeticArity] using arity)
        exact fits.strict e mem _ (by rw [form]; rfl)
      have few : args.length ≤ 2 := by
        generalize op.toIr = key at arity
        cases key <;> simp [arithmeticArity] at arity <;> omega
      have := fits.arithmetic e mem _ _ form arity neg
      have := arithmetic_dimensions width
      omega
    · obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp two
      apply fits.strict e mem
      rw [form]
      generalize op.toIr = key at cmp ⊢
      cases key <;> simp [strictArity,compares] at cmp ⊢
  obtain ⟨reads,cells,items⟩ := limits
  cases cost with
  | basic bill => exact bill.layout le reads cells items
  | joined kind => simp at kind
  | applied eq arity before last =>
    cases eq
    exact (before.layout le reads cells items).append
      (last.layout width le (by omega) (fits.arithmetic e mem _ _ form arity))

theorem StepAction.layout {E : List Entry} {work n : Nat} {e : Entry} {next writes result}
    (step : StepAction host m state events next e.place n writes result)
    (fits : StepLayout m.bits E work) (mem : e ∈ E) (le : n ≤ work) :
    Addressable m.bits writes := by
  generalize he : e.place = operand at step
  cases step with
  | run _ _ b _ =>
    have size := fits.inspection e mem _ (congrArg Place.expr he)
    exact inspection_step_layout (by omega) b.cellSize b.wordSize b.placeSize
  | literal size shape few b _ =>
    obtain ⟨cells,words⟩ := fits.literal e mem _ ((congrArg (fun p : Place => literalWords p.expr) he).trans size)
    exact literal_layout b shape few (by omega) words
  | reference cost _ => exact cost.layout fits.reference mem (congrArg Place.expr he) le
  | list _ cost _ =>
    obtain ⟨cells,items⟩ := fits.list e mem _ _ (congrArg Place.expr he)
    exact cost.layout (lt_of_le_of_lt (Nat.mul_le_mul_right 96
      (Nat.add_le_add_right (Nat.add_le_add_right le _) 1)) cells) items
  | junction len cost _ =>
    obtain ⟨reads,cells,items⟩ := fits.junction e mem _
      ((congrArg (fun p : Place => junctionLength p.expr) he).trans len)
    exact cost.layout le reads cells items
  | given shape bound cost _ _ =>
    obtain ⟨cells,items⟩ := fits.givens e mem _ _ (by rw [he]; exact shape)
    exact cost.layout (bound.trans le) le cells items
  | find shape bound cost _ =>
    obtain ⟨cells,items⟩ := fits.finds e mem _ _ (by rw [he]; exact shape)
    exact cost.layout bound le cells items
  | quantifier shape bound cost _ =>
    obtain ⟨cells,items⟩ := fits.quantifiers e mem _ _ (by rw [he]; exact shape)
    exact cost.layout bound le cells items
  | selection shape bound cost _ =>
    obtain ⟨cells,items⟩ := fits.selections e mem _ _ (by rw [he]; exact shape)
    exact cost.layout bound le cells items
  | fold width shape bound cost _ =>
    obtain ⟨cells,items⟩ := fits.folds e mem _ _ (by rw [he]; exact shape)
    exact cost.layout width bound le cells items
  | map bound cost _ =>
    obtain ⟨cells,items⟩ := fits.rows e mem _ _ (.inr (.inl (congrArg Place.expr he)))
    exact cost.layout bound le cells items
  | pair shape bound len cost _ =>
    have form := congrArg Place.expr he
    obtain ⟨cells,items⟩ := fits.rows e mem _ _ (by
      rcases shape with ⟨eq,_⟩ | ⟨eq,_⟩
      · exact .inl (form.trans eq)
      · exact .inr (.inr (form.trans eq)))
    obtain ⟨reads,strictCells,strictItems⟩ := fits.strict e mem 2 (by
      rcases shape with ⟨eq,_⟩ | ⟨eq,_⟩ <;> rw [form,eq] <;> rfl)
    cases cost with
    | basic charge => exact charge.layout (bound.trans le) (by omega) strictCells strictItems
    | joined _ charge few joined =>
      exact Addressable.append (charge.layout (bound.trans le) (by omega) strictCells strictItems)
        (append_capacity cells items bound le few joined)
    | applied eq => rcases shape with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases eq
  | binary width form length active cost _ | unary width form length active cost _ =>
    exact calculation_layout fits mem le width ((congrArg Place.expr he).trans form) length active cost
  | unit shape len cost _ =>
    obtain ⟨cells,items⟩ := fits.units e mem _ (by rw [he]; exact shape)
    rw [len] at cells items
    exact UnitCost.layout cost le (by clear cost; omega) cells items
  | keyed form cost _ =>
    obtain ⟨space,tables,items⟩ := fits.keyed e mem _ _ ((congrArg Place.expr he).trans form)
    exact cost.layout le space tables items
  | lookup len cost _ | strict len cost _ | endpoint len cost _ | unitScale len cost _ =>
    obtain ⟨reads,cells,items⟩ := fits.strict e mem _
      ((congrArg (fun p : Place => strictArity p.expr) he).trans len)
    exact cost.layout le reads cells items
  | application _ cost _ =>
    obtain ⟨cells,items⟩ := fits.application e mem _ _ _ (congrArg Place.expr he)
    rw [he] at cells
    exact cost.layout (lt_of_le_of_lt (Nat.mul_le_mul_right 96
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right le _) _) 3)) cells) items

theorem StepStop.refused {E : List Entry} {work : Nat} {reason : Stop}
    (failure : StepStop host m initial E work reason tracing)
    (fits : StepLayout m.bits E work) :
    reason = .Refused ∧ ∃ state s events next n writes,
      StackHistory host m initial tracing state s events ∧ n ≤ work ∧
      (∃ e ∈ E, StepAction host m state events next e.place n writes (some reason)) ∧
      ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
        m.grants (events ++ before) bytes = false := by
  obtain ⟨state,s,events,next,n,writes,hist,le,act,fail⟩ := failure
  have room : Addressable m.bits writes := by
    obtain ⟨e,mem,step⟩ := act
    exact step.layout fits mem le
  obtain ⟨kind,deny⟩ := fail.denied hist.passed room
  exact ⟨kind,state,s,events,next,n,writes,hist,le,act,deny⟩

def MemoStop (host : Storage M) (m : Machine) (initial : M) (bound : Nat) (reason : Stop) (tracing : Bool := false) : Prop :=
  ∃ state s events next n writes,
    StackHistory host m initial tracing state s events ∧ n ≤ bound ∧
    MemoAction host m state events next n writes (some reason) ∧
    Lemma.Link.PlanRoom.GrowthStop m (events ++ writes) reason

theorem MemoStop.mono {a b : Nat} {reason : Stop} (le : a ≤ b)
    (stopped : MemoStop host m initial a reason tracing) : MemoStop host m initial b reason tracing := by
  obtain ⟨state,s,events,next,n,writes,hist,lt,act,fail⟩ := stopped
  exact ⟨state,s,events,next,n,writes,hist,lt.trans le,act,fail⟩

theorem MemoStop.refused {bound : Nat} {reason : Stop}
    (failure : MemoStop host m initial bound reason tracing)
    (fits : 32 * bound < 2 ^ (m.bits - 1)) (minimum : 128 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ state s events next n writes,
      StackHistory host m initial tracing state s events ∧ n ≤ bound ∧
      MemoAction host m state events next n writes (some reason) ∧
      ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
        m.grants (events ++ before) bytes = false := by
  obtain ⟨state,s,events,next,n,writes,hist,le,act,fail⟩ := failure
  have room : Addressable m.bits writes := by
    generalize some reason = result at act
    cases act with
    | places b =>
      have space := Nat.mul_le_mul le b.placeSize
      unfold rootStorage freshEvents
      split <;> simp [Addressable]
      omega
    | start b =>
      apply memoStart_layout
      · have := Nat.mul_le_mul le b.entrySize
        omega
      · have := b.wordSize
        omega
    | write b =>
      apply memoWrite_layout
      · have := Nat.mul_le_mul le b.entrySize
        omega
      · have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 le) b.wordSize
        omega
  obtain ⟨kind,deny⟩ := fail.denied hist.passed room
  exact ⟨kind,state,s,events,next,n,writes,hist,le,act,deny⟩

def StackStop (host : Storage M) (m : Machine) (initial : M) (bound : Nat) (reason : Stop) (tracing : Bool := false) : Prop :=
  ∃ state s events, ∃ b : Buffer, StackHistory host m initial tracing state s events ∧
    s.top.val < bound ∧ b.At host state s.items s.top m events ∧
    ∀ rest, ResourceFailureAt m ((events ++ b.events s.top) ++ rest)
      (stopAt (s.top.val+1) b.stride reason)

/-- Only pushes below the proved bound on pending places need backing. -/
def StackRoom (host : Storage M) (m : Machine) (initial : M) (bound : Nat) (tracing : Bool := false) : Prop :=
  ∀ {state s events} {b : Buffer}, StackHistory host m initial tracing state s events →
    s.top.val < bound → b.At host state s.items s.top m events →
    Sufficient m (events ++ b.events s.top)

theorem StackRoom.of_grants {bound : Nat} (fits : bound < 2 ^ m.bits)
    (layout : ∀ {state s events} {b : Buffer}, StackHistory host m initial tracing state s events →
      b.At host state s.items s.top m events → bound * b.stride.val < 2 ^ (m.bits - 1))
    (grant : ∀ {state s events} {b : Buffer}, StackHistory host m initial tracing state s events →
      b.At host state s.items s.top m events → s.top.val < bound →
      b.capacity.val < s.top.val+1 →
      m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * b.stride.val) = true) :
    StackRoom host m initial bound tracing := by
  intro state s events b hist lt atTop
  have check : s.top.val+1 < 2 ^ m.bits := Nat.lt_of_le_of_lt lt fits
  have index := hist.passed.push (e := .index (s.top.val+1)) (by simp [Event.check,check])
  refine (passed_iff.mp ?_).2
  by_cases grow : b.capacity.val < s.top.val+1
  · have size := lt_of_le_of_lt (Nat.mul_le_mul_right b.stride.val lt) (layout hist atTop)
    have allocated := index.push (e := .allocate ((s.top.val+1)*b.stride.val))
      (by simp [Event.check,size,grant hist atTop lt grow])
    simpa [Buffer.events,requested,grow] using allocated
  · simpa [Buffer.events,requested,grow] using index

theorem StackRoom.no_stop {bound : Nat} (room : StackRoom host m initial bound tracing)
    (reason : Stop) : ¬ StackStop host m initial bound reason tracing := by
  rintro ⟨state,s,events,b,hist,lt,atTop,failed⟩
  have fits : InputFits m (events ++ b.events s.top) := by
    intro n hn
    rcases List.mem_append.mp hn with old | new
    · exact (passed_iff.mp hist.passed).1 n old
    · simp [Buffer.events, requested] at new
  exact no_failure fits (room hist lt atTop) _ (by simpa using failed [])

/-- If the entire pending stack fits the platform layout, a stop requires
an actual denied growth request. Reusing an inactive slot cannot stop. -/
theorem Buffer.denied {bound : Nat} {b : Buffer} {atSlot : Usize} {reason : Stop}
    (pass : Passed m events) (lt : atSlot.val < bound) (fits : bound < 2 ^ m.bits)
    (layout : bound * b.stride.val < 2 ^ (m.bits - 1))
    (stop : ∀ rest, ResourceFailureAt m ((events ++ b.events atSlot) ++ rest)
      (stopAt (atSlot.val+1) b.stride reason)) :
    reason = .Refused ∧ b.capacity.val < atSlot.val + 1 ∧
    m.grants (events ++ [.index (atSlot.val+1)]) ((atSlot.val+1) * b.stride.val) = false := by
  have check : atSlot.val+1 < 2 ^ m.bits := Nat.lt_of_le_of_lt lt fits
  have index := pass.push (e := .index (atSlot.val+1)) (by simp [Event.check,check])
  have denied : ¬ Passed m (events ++ b.events atSlot) := by
    intro passed
    obtain ⟨hi,hs⟩ := passed_iff.mp passed
    exact no_failure hi hs _ (by simpa using stop [])
  have grow : b.capacity.val < atSlot.val+1 := by
    by_contra ng
    exact denied (by simpa [Buffer.events,requested,ng] using index)
  have size := lt_of_le_of_lt (Nat.mul_le_mul_right b.stride.val lt) layout
  have grant : m.grants (events ++ [.index (atSlot.val+1)]) ((atSlot.val+1) * b.stride.val) = false := by
    by_contra ng
    have allocated := index.push (e := .allocate ((atSlot.val+1)*b.stride.val))
      (by simp [Event.check,size,show m.grants _ _ = true from Bool.eq_true_of_not_eq_false ng])
    exact denied (by simpa [Buffer.events,requested,grow] using allocated)
  have failed : ResourceFailureAt m ((events ++ b.events atSlot) ++ [])
      (.refused ((atSlot.val+1)*b.stride.val)) :=
    ⟨events ++ [Event.index (atSlot.val+1)],.allocate ((atSlot.val+1)*b.stride.val),[],by simp [Buffer.events,requested,grow],
      by simp [Event.check,size,grant],index⟩
  have same := (stop []).unique failed
  refine ⟨?_,grow,grant⟩
  cases reason <;> simp [stopAt] at same ⊢

theorem StackStop.refused {bound : Nat} {reason : Stop}
    (failure : StackStop host m initial bound reason tracing) (fits : bound < 2 ^ m.bits)
    (layout : ∀ {state s events} {b : Buffer}, StackHistory host m initial tracing state s events →
      b.At host state s.items s.top m events → bound * b.stride.val < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ state s events, ∃ b : Buffer,
      StackHistory host m initial tracing state s events ∧ b.At host state s.items s.top m events ∧
      s.top.val < bound ∧ b.capacity.val < s.top.val+1 ∧
      m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * b.stride.val) = false := by
  obtain ⟨state,s,events,b,hist,lt,atTop,stop⟩ := failure
  obtain ⟨kind,grow,grant⟩ := Buffer.denied hist.passed lt fits (layout hist atTop) stop
  exact ⟨kind,state,s,events,b,hist,atTop,lt,grow,grant⟩

/-- The native pending frame is a place and one cursor. For admitted
requests, a checked stack cannot exhaust an index or overflow its layout. -/
theorem StackStop.native {reason : Stop} (failure : StackStop host m initial (2^30) reason tracing)
    (native : m.bits = 64)
    (stride : ∀ {state s events} {b : Buffer}, StackHistory host m initial tracing state s events →
      b.At host state s.items s.top m events → b.stride.val = 24) :
    reason = .Refused ∧ ∃ state s events, ∃ b : Buffer,
      StackHistory host m initial tracing state s events ∧ b.At host state s.items s.top m events ∧
      s.top.val < 2 ^ 30 ∧ b.capacity.val < s.top.val+1 ∧
      m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * 24) = false := by
  obtain ⟨refused,state,s,events,b,hist,observed,lt,grow,denied⟩ :=
    failure.refused (by rw [native]; decide) (by
      intro state s events b hist atTop
      rw [native,stride hist atTop]
      decide)
  rw [stride hist observed] at denied
  exact ⟨refused,state,s,events,b,hist,observed,lt,grow,denied⟩

theorem EvalSupply.schedule {invariant : M → List Event → Prop}
    {running : M → stacks.PlaceStack → List Event → Prop}
    (physical : EvalSupply host m initial tracing invariant running)
    (ready : running state s events) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length) {bound : Nat} (lt : s.top.val < bound) (p : stacks.Pending) :
    stacks.PlaceStack.try_push host s state p ⦃ r => match r.1 with
      | .Err reason => r.2.1 = s ∧ StackStop host m initial bound reason tracing
      | .Ok _ => stacks.PlaceStack.push s p = ok r.2.1 ∧
        ∃ later, running r.2.2 r.2.1 later ⦄ := by
  have history := (physical.active.mp ready).1
  obtain ⟨b,observed,back⟩ := physical.stack ready
  obtain ⟨⟨result,t,next⟩,call,post⟩ := spec_imp_exists
    (try_stack_push_spec host state s p b history.passed width live observed)
  rw [call]
  apply (spec_ok _).mpr
  cases result with
  | Err reason => exact ⟨post.1,state,s,events,b,history,lt,observed,post.2⟩
  | Ok val =>
    cases val
    obtain ⟨_,_,_,push,pass,reserved⟩ := post
    exact ⟨push,_,physical.active.mpr ⟨history.push observed reserved push pass,back call pass⟩⟩

theorem StackHistory.schedule (history : StackHistory host m initial tracing state s events)
    (physical : StackHost host m initial tracing) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length) {bound : Nat} (lt : s.top.val < bound) (p : stacks.Pending) :
    stacks.PlaceStack.try_push host s state p ⦃ r => match r.1 with
      | .Err reason => r.2.1 = s ∧ StackStop host m initial bound reason tracing
      | .Ok _ => stacks.PlaceStack.push s p = ok r.2.1 ∧
        ∃ later, StackHistory host m initial tracing r.2.2 r.2.1 later ⦄ := by
  obtain ⟨b,observed⟩ := physical history
  refine spec_mono (try_stack_push_spec host state s p b history.passed width live observed) ?_
  rintro ⟨result,t,next⟩ post
  cases result with
  | Err reason => exact ⟨post.1,state,s,events,b,history,lt,observed,post.2⟩
  | Ok =>
    obtain ⟨_,_,_,push,pass,reserved⟩ := post
    exact ⟨push,_,history.push observed reserved push pass⟩

/-- A stop inside a resumed evaluator is the first unmet request in the
whole history, even if an earlier allocation had exactly the same size. -/
theorem StackStop.from_prefix {prior : List Event} {bound : Nat} {reason : Stop}
    (failure : StackStop host (m.after prior) initial bound reason tracing) (passed : Passed m prior) :
    ∃ state s events, ∃ b : Buffer,
      StackHistory host (m.after prior) initial tracing state s events ∧
      s.top.val < bound ∧ b.At host state s.items s.top (m.after prior) events ∧
      Passed m (prior ++ events) ∧
      ∀ rest, ResourceFailureAt m (prior ++ events ++ b.events s.top ++ rest)
        (stopAt (s.top.val+1) b.stride reason) := by
  obtain ⟨state,s,events,b,hist,lt,atTop,stop⟩ := failure
  refine ⟨state,s,events,b,hist,lt,atTop,passed.after_iff.mp hist.passed,fun rest => ?_⟩
  simpa only [List.append_assoc] using passed.failure_after.mp (stop rest)

end Lemma.Ir.Execution
