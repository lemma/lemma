module
public import Proofs.Machine.BytesPrimitive
public import Proofs.Steps.ListsBFold

/-! Every made accumulator is the output of the previous primitive. Its own measure keys and scalar validity bound the next copy, including a failing last step. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

def CopyWork (x : primitives.Operand) :=
  copy_operand x = ok x ∧ FreshCopy x.dimension dimBytes ∧
  match x.sc with
  | .Num q | .Ratio q => math.rationals.Rational.Insts.CoreCloneClone.clone q = ok q ∧ RationalRoom q
  | .Text t => FreshCopy t wordBytes
  | .Bool _ => True

theorem copyWork {x : primitives.Operand} (valid : x.Ok) (keys : ∀ p ∈ x.dimension.val, p.1.val < Ir.nameLimit) :
    CopyWork x := by
  obtain ⟨-, -, -, -, cap,-⟩ := F1.operandOf_toValue valid keys
  obtain ⟨y,copy,same⟩ := spec_imp_exists (Lists.lb_copy_operand_spec x)
  subst y
  refine ⟨copy,?_⟩
  unfold copy_operand at copy
  obtain ⟨sc,read,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨d,build,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨s,v⟩ := x
  cases Result.ok_injective copy
  refine ⟨?_,?_⟩
  · simpa [FreshCopy] using copyPath (xs := d.deref) (width := dimBytes)
      (by simpa [Ir.nameLimit] using cap) (by decide) build
  have good := valid.1
  cases sc with
  | Bool => trivial
  | Num q | Ratio q => exact ⟨rational_clone_eq _,rationalRoom good⟩
  | Text t =>
    obtain ⟨w,make,read⟩ := (bind_eq_ok ..).mp read
    cases Result.ok_injective read
    have le : t.val.length < 2^32 := good
    simpa [FreshCopy] using copyPath (xs := t.deref) (width := wordBytes)
      (by simpa using le.le) (by decide) make

def FoldVisit (h : eval.heap.Heap) (op : ir.syntax.Op) (acc : Usize) (vs : Slice Usize)
    (z : Option primitives.Operand × Usize) :=
  z.2.val ≤ vs.val.length ∧ (z.2.val < vs.val.length →
    ∃ v, vs.index_usize z.2 = ok v ∧ match z.1 with
    | none => ∃ pair out, eval.copies.two_ids acc v = ok pair ∧ pair.val = [acc,v] ∧
        GraphRoom pair.val.length idBytes ∧ eval.outcomes.operands_of h pair.deref = ok out ∧
        OperandPath h pair.deref out
    | some m => ∃ y a, OperandRead h v (some y) ∧ CopyWork m ∧
        fold_step h op m v = ok a ∧
        primitives.apply op (Array.to_slice (Array.make 2#usize [m,y])) = ok a)

def FoldCopies (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (op : ir.syntax.Op)
    (acc : Usize) (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  History (Lists.foldBody ctx h f op acc vs) (fun z _ => FoldVisit h op acc vs z)
    (none,0#usize) (some o,hv)

theorem foldCopies {ctx h f op acc vs o hv nodes} (wf : WfHeap nodes h) (small : CellsSmall h)
    (trace : Lists.FoldTrace ctx h f op acc vs none 0#usize (some o,hv)) :
    FoldCopies ctx h f op acc vs o hv := by
  have paid {z r} (eq : Lists.foldBody ctx h f op acc vs z = ok r)
      (inv : z.2.val ≤ vs.val.length ∧ ∀ m, z.1 = some m → m.Ok ∧ ∀ p ∈ m.dimension.val, p.1.val < Ir.nameLimit)
      (done : ∀ y, r = .done y → y.1 = some o) : FoldVisit h op acc vs z := by
    obtain ⟨made,i⟩ := z
    refine ⟨inv.1,?_⟩
    intro lt
    dsimp only at lt
    simp only [Lists.foldBody,fold_out_loop.body,ite_eq_left (show i < vs.len by scalar_tac)] at eq
    obtain ⟨ap,call,eq⟩ := (bind_eq_ok ..).mp eq
    have defined : ap ≠ .Undefined := by
      intro bad
      subst ap
      cases Result.ok_injective eq
      cases done _ rfl
    cases made with
    | none =>
      obtain ⟨v,read,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨pair,make,call⟩ := (bind_eq_ok ..).mp call
      unfold eval.outcomes.applied_to at call
      obtain ⟨out,build,-⟩ := (bind_eq_ok ..).mp call
      have two := spec_at (Lists.lb_two_ids acc v) make
      exact ⟨v,read,pair,out,make,two,rawRoom (by simp [two]) (by decide),build,
        operandPath wf small (by simp [two]) build⟩
    | some m =>
      obtain ⟨v,read,step⟩ := (bind_eq_ok ..).mp call
      have run := step
      unfold fold_step at run
      obtain ⟨opt,get,run⟩ := (bind_eq_ok ..).mp run
      obtain _ | y := opt
      · cases Result.ok_injective run; exact (defined rfl).elim
      have copy := copyWork (inv.2 m rfl).1 (inv.2 m rfl).2
      simp only [copy.1,lift,bind_ok] at run
      exact ⟨v,read,y,ap,operandRead wf small get,copy,step,run⟩
  unfold Lists.FoldTrace at trace
  unfold FoldCopies
  generalize (none,0#usize) = start at trace ⊢
  generalize endEq : (some o,hv) = last at trace ⊢
  induction trace with
  | stop call work =>
    cases endEq
    exact .stop call (paid call work (by intro y eq; cases eq; rfl))
  | more call work tail ih =>
    exact .more call (paid call work (by intro y eq; cases eq)) (ih endEq)

end Lemma.Machine.GlobalBytes
