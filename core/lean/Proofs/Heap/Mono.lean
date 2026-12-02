module
public import Specification.Link.Heap

/-! Representations are kept when the heap or the table of the program is extended. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir

/-- The lookup of a node is kept. -/
def NodesMono (nodes nodes' : List ir.program.Node) : Prop :=
  ∀ (i : Nat) (n : ir.program.Node), nodes[i]? = some n → nodes'[i]? = some n

/-- The lookup of a cell is kept. -/
def CellsMono (cells cells' : List eval.heap.Cell) : Prop :=
  ∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → cells'[i]? = some c

theorem NodesMono.of_prefix {nodes nodes' : List ir.program.Node} (h : nodes <+: nodes') :
    NodesMono nodes nodes' := by
  intro i n hi
  obtain ⟨t, rfl⟩ := h
  have := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_append_left this]
  exact hi

theorem CellsMono.of_prefix {cells cells' : List eval.heap.Cell} (h : cells <+: cells') :
    CellsMono cells cells' := by
  intro i n hi
  obtain ⟨t, rfl⟩ := h
  have := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_append_left this]
  exact hi

theorem exprRep_mono {nodes nodes' : List ir.program.Node} (hn : NodesMono nodes nodes') :
    (∀ i e, ExprRep nodes i e → ExprRep nodes' i e) ∧
    (∀ a b, ArgsRep nodes a b → ArgsRep nodes' a b) ∧
    (∀ a b, FactorsRep nodes a b → FactorsRep nodes' a b) ∧
    (∀ a b, BranchesRep nodes a b → BranchesRep nodes' a b) := by
  refine ⟨fun i e h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
  · refine ExprRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))
  · refine ArgsRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))
  · refine FactorsRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))
  · refine BranchesRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))

theorem pathRep_mono {cells cells' : List eval.heap.Cell} (hc : CellsMono cells cells') {i : Nat}
    {k : Key} (h : PathRep cells i k) : PathRep cells' i k := by
  induction h with
  | nil h0 => exact .nil (hc _ _ h0)
  | push h0 _ hs ih => exact .push (hc _ _ h0) ih hs

theorem heapRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') :
    (∀ i v, ValueRep nodes cells i v → ValueRep nodes' cells' i v) ∧
    (∀ i v, ThunkRep nodes cells i v → ThunkRep nodes' cells' i v) ∧
    (∀ i v, InstanceRep nodes cells i v → InstanceRep nodes' cells' i v) ∧
    (∀ i v, FrameRep nodes cells i v → FrameRep nodes' cells' i v) := by
  have hp : ∀ i k, PathRep cells i k → PathRep cells' i k := fun i k h => pathRep_mono hc h
  refine ⟨fun i v h => ?_, fun i v h => ?_, fun i v h => ?_, fun i v h => ?_⟩
  · refine ValueRep.rec (motive_1 := fun i v _ => ValueRep nodes' cells' i v)
        (motive_2 := fun i v _ => ThunkRep nodes' cells' i v)
        (motive_3 := fun i v _ => InstanceRep nodes' cells' i v)
        (motive_4 := fun i v _ => FrameRep nodes' cells' i v)
        (motive_5 := fun a b _ => InstArgsRep nodes' cells' a b)
        (motive_6 := fun a b _ => BindsRep nodes' cells' a b)
        (motive_7 := fun a b _ => RowsRep nodes' cells' a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes' cells') a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes' cells') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hc; assumption) | (apply (exprRep_mono hn).1; assumption) | (apply hp; assumption))
  · refine ThunkRep.rec (motive_1 := fun i v _ => ValueRep nodes' cells' i v)
        (motive_2 := fun i v _ => ThunkRep nodes' cells' i v)
        (motive_3 := fun i v _ => InstanceRep nodes' cells' i v)
        (motive_4 := fun i v _ => FrameRep nodes' cells' i v)
        (motive_5 := fun a b _ => InstArgsRep nodes' cells' a b)
        (motive_6 := fun a b _ => BindsRep nodes' cells' a b)
        (motive_7 := fun a b _ => RowsRep nodes' cells' a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes' cells') a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes' cells') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hc; assumption) | (apply (exprRep_mono hn).1; assumption) | (apply hp; assumption))
  · refine InstanceRep.rec (motive_1 := fun i v _ => ValueRep nodes' cells' i v)
        (motive_2 := fun i v _ => ThunkRep nodes' cells' i v)
        (motive_3 := fun i v _ => InstanceRep nodes' cells' i v)
        (motive_4 := fun i v _ => FrameRep nodes' cells' i v)
        (motive_5 := fun a b _ => InstArgsRep nodes' cells' a b)
        (motive_6 := fun a b _ => BindsRep nodes' cells' a b)
        (motive_7 := fun a b _ => RowsRep nodes' cells' a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes' cells') a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes' cells') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hc; assumption) | (apply (exprRep_mono hn).1; assumption) | (apply hp; assumption))
  · refine FrameRep.rec (motive_1 := fun i v _ => ValueRep nodes' cells' i v)
        (motive_2 := fun i v _ => ThunkRep nodes' cells' i v)
        (motive_3 := fun i v _ => InstanceRep nodes' cells' i v)
        (motive_4 := fun i v _ => FrameRep nodes' cells' i v)
        (motive_5 := fun a b _ => InstArgsRep nodes' cells' a b)
        (motive_6 := fun a b _ => BindsRep nodes' cells' a b)
        (motive_7 := fun a b _ => RowsRep nodes' cells' a b)
        (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes' cells') a b)
        (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes' cells') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hc; assumption) | (apply (exprRep_mono hn).1; assumption) | (apply hp; assumption))

theorem valueRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {i : Nat} {v : Value}
    (h : ValueRep nodes cells i v) : ValueRep nodes' cells' i v := (heapRep_mono hn hc).1 i v h

theorem thunkRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {i : Nat} {v : Thunk}
    (h : ThunkRep nodes cells i v) : ThunkRep nodes' cells' i v :=
  (heapRep_mono hn hc).2.1 i v h

theorem instanceRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {i : Nat} {v : Instance}
    (h : InstanceRep nodes cells i v) : InstanceRep nodes' cells' i v :=
  (heapRep_mono hn hc).2.2.1 i v h

theorem frameRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {i : Nat} {v : Frame}
    (h : FrameRep nodes cells i v) : FrameRep nodes' cells' i v :=
  (heapRep_mono hn hc).2.2.2 i v h

theorem valuesRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {a : List Nat} {b : List Value}
    (h : List.Forall₂ (ValueRep nodes cells) a b) : List.Forall₂ (ValueRep nodes' cells') a b :=
  h.imp fun _ _ h => valueRep_mono hn hc h

theorem thunksRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {a : List Nat} {b : List Thunk}
    (h : List.Forall₂ (ThunkRep nodes cells) a b) : List.Forall₂ (ThunkRep nodes' cells') a b :=
  h.imp fun _ _ h => thunkRep_mono hn hc h

theorem subjectRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {i : Nat} {s : Subject}
    (h : SubjectRep nodes cells i s) : SubjectRep nodes' cells' i s := by
  cases h with
  | mk h0 hp hm hb =>
    refine .mk (hc _ _ h0) (pathRep_mono hc hp) hm ?_
    exact hb.imp fun e p h => ⟨(exprRep_mono hn).1 _ _ h.1, h.2⟩

theorem reqRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {r : eval.heap.Req}
    {q : Requirement} (h : ReqRep nodes cells r q) : ReqRep nodes' cells' r q := by
  cases r <;> cases q <;> simp only [ReqRep] at h ⊢ <;>
    first
    | exact h
    | exact valueRep_mono hn hc h
    | exact ⟨h.1, valuesRep_mono hn hc h.2⟩
    | exact ⟨valuesRep_mono hn hc h.1, valuesRep_mono hn hc h.2⟩
    | exact valuesRep_mono hn hc h

theorem sourceRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {i : Nat} {s : Source}
    (h : SourceRep nodes cells i s) : SourceRep nodes' cells' i s := by
  cases h with
  | mk h0 hs hr => exact .mk (hc _ _ h0) (subjectRep_mono hn hc hs) (reqRep_mono hn hc hr)

theorem outcomeRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {o : eval.outcome.Outcome}
    {p : Outcome} (h : OutcomeRep nodes cells o p) : OutcomeRep nodes' cells' o p := by
  cases h with
  | val h => exact .val (valueRep_mono hn hc h)
  | violation hne h => exact .violation hne (h.imp fun _ _ h => sourceRep_mono hn hc h)

theorem placeRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {p : eval.outcome.Place}
    {π : Place} (h : PlaceRep nodes cells p π) : PlaceRep nodes' cells' p π :=
  ⟨frameRep_mono hn hc h.1, (exprRep_mono hn).1 _ _ h.2⟩

theorem entryRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {e : eval.outcome.Entry}
    {x : Entry} (h : EntryRep nodes cells e x) : EntryRep nodes' cells' e x :=
  ⟨placeRep_mono hn hc h.1, outcomeRep_mono hn hc h.2.1,
    h.2.2.imp fun _ _ h => placeRep_mono hn hc h⟩

theorem memoRep_mono {nodes nodes' : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    (hn : NodesMono nodes nodes') (hc : CellsMono cells cells') {m : eval.outcome.Memo}
    {es : List Entry} (h : MemoRep nodes cells m es) : MemoRep nodes' cells' m es :=
  h.imp fun _ _ h => entryRep_mono hn hc h

end Lemma.Link.HeapSpec
