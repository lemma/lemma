module
public import Proofs.ExecutionMeasuredRange
public import Proofs.Steps.GivenFinal

/-! A supplied amount or interval may suspend while looking up a unit.
The cost of the supplied factors pays for reading each item twice. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

inductive MeasuredItem : Elem → Prop where
  | amount {dim} : MeasuredItem (.measure (.dimension dim))
  | interval {dim} : MeasuredItem (.range (.measure (.dimension dim)))

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {u : given.MeasuredInput}
    {c : Ctx} {es : List Entry} {Φ : Frame} {l d : Nat} {t : Ty} {bound : Nat}
    {e : ir.syntax.Elem} {E : Elem} {id : Usize} {dim : Dimension} {raw : request.ReqVal}
    {value : ReqVal} {ns : List Nat} {result : outcome.Stepped}

private theorem leaf_space
    (shape : Shape c d l (.elem (.measure (.dimension dim))) value) :
    2 * leafCells value ≤ value.cost ∧ leafCells value ≤ 20 * amountUnits value ∧
    0 < amountUnits value := by
  cases shape with
  | @amount n fs dim fit nonempty indexed units =>
    have := gv_units_storage fs
    have := List.length_pos_of_ne_nil nonempty
    simp only [leafCells,ReqVal.cost,amountUnits]
    omega

theorem MeasuredItem.space (kind : MeasuredItem E) (shape : Shape c d l (.elem E) value) :
    2 * elemCells value ≤ value.cost ∧ elemCells value ≤ 21 * itemUnits value := by
  cases kind with
  | amount =>
    have := leaf_space shape
    cases shape
    simp only [itemUnits,elemCells]
    omega
  | interval =>
    cases shape with
    | range left right =>
      have x := leaf_space left
      have y := leaf_space right
      simp only [elemCells,itemUnits,ReqVal.cost]
      omega

theorem MeasuredItem.budget (kind : MeasuredItem E) (xs : List ReqVal)
    (shapes : ∀ x ∈ xs, Shape c d l (.elem E) x) :
    2 * seqCells elemCells xs ≤ ReqVal.costs xs ∧
    seqCells elemCells xs ≤ 21 * (xs.map itemUnits).sum := by
  induction xs with
  | nil => simp [seqCells,ReqVal.costs]
  | cons x xs ih =>
    have tail := ih (fun y mem => shapes y (List.mem_cons_of_mem _ mem))
    have head := kind.space (shapes x (by simp))
    simp only [seqCells,List.map_cons,List.sum_cons,ReqVal.costs] at tail ⊢
    omega

theorem StrictHost.measured_elem (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : MeasuredEnv u h c es Φ l t bound)
    (kind : MeasuredItem E) (element : ElemRep e E)
    (node : u.ctx.request.values.val[id.val]? = some raw)
    (rep : ReqValRep u.ctx.request.values.val h id.val value)
    (shape : Shape c Φ.instance.definition l (.elem E) value)
    (known : KnownRep u.ctx.program.exprs.nodes.val h c (Memo.ofEntries es) True u.known value)
    (room : ReqStepRoom value) (named : value.Named)
    (counts : List.Forall₂ (KnownReads h u.known) value.pathsRead ns)
    (budget : ns.sum ≤ stepRoom) (safe : ReadRoom h (elemCells value))
    (limit : h.cells.val.length + elemCells value ≤ bound)
    (run : given.reads_elem u.ctx h u.memo u.known u.member e id = ok (result,out)) :
    MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
      (given.MeasuredInput.element host u h raw state) result out := by
  cases kind with
  | interval =>
    cases e with
    | Range r =>
      exact b.measured_range width here paid env element node rep shape known room named
        counts budget safe limit run
    | _ => exact False.elim element
  | amount =>
    have notRange : ∀ r, e ≠ .Range r := by
      intro r eq
      subst e
      exact False.elim element
    rw [gvr_elem_leaf notRange] at run
    have eq : elemCells value = leafCells value := by cases shape; rfl
    rw [eq] at safe limit
    have read := (b.measured_leaf width here paid env element node rep shape known room named
      counts budget safe limit run).2.2.2.2.2
    cases shape
    cases rep with
    | amount get _ _ _ =>
      rw [node] at get
      cases Option.some.inj get
      exact read

end Lemma.Ir.Execution
