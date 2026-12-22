module
public import Proofs.ExecutionArithmeticShape

/-! A primitive interns the final operand, or the operand rejected as a
rounding step. An amount reserves its dimension and its magnitude before
publishing a cell. Any refusal leaves the input heap unchanged. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {a : primitives.Operand} {id : Usize}

def ArithmeticValue (bound : Nat) (events : List Event) : Prop :=
  ScalarWrites bound events ∨ ∃ n ≤ measureLimit, MeasuredCost bound n events

theorem ArithmeticValue.layout {bits work bound events} (cost : ArithmeticValue bound events)
    (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 1) * 96 < 2 ^ (bits - 1)) : Addressable bits events := by
  have room := arithmetic_dimensions width
  rcases cost with scalar | ⟨len,small,measured⟩
  · cases scalar with
    | empty => simp [Addressable]
    | scalar size receipt => exact receipt.layout (by omega) (by omega)
  · exact measured.layout (by omega) (by omega)

theorem StrictHost.operand_value (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (good : a.Valid) (keys : ∀ p ∈ a.dimension.val, p.1.val < measureLimit)
    (numeric : NonText a.toValue)
    (ordinary : cells.value_of_operand h a = ok (id,out)) :
    ∃ writes, ArithmeticValue h.cells.val.length writes ∧ ∃ next,
      (cells.try_value_of_operand (cells.OperandBuffer.Blanket host) h a state =
        ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, cells.try_value_of_operand (cells.OperandBuffer.Blanket host) h a state =
        ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,_,_,_,bound,_⟩ := operandOf_toValue good.1 keys
  have noText := numeric.scalar
  have goodSc := good.1.1
  rw [primitive_value] at ordinary
  obtain ⟨sc,dim⟩ := a
  simp only at ordinary goodSc bound noText
  cases sc with
  | Text words => exact (noText words rfl).elim
  | Bool t =>
    obtain ⟨_,cost,next,call⟩ := b.magnitudes.single (bound := h.cells.val.length)
      (length := 0) (d := .Bool t) width here paid trivial room le_rfl ordinary
    refine ⟨_,.inl (.scalar (Nat.zero_le _) cost),next,?_⟩
    rcases call with ⟨okCall,alive,pass⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨by simp [cells.try_value_of_operand,cells.OperandBuffer.Blanket.boolean,
        heap.Heap.try_bool,okCall,uncurry],alive,pass⟩
    · exact .inr ⟨reason,by simp [cells.try_value_of_operand,cells.OperandBuffer.Blanket.boolean,
        heap.Heap.try_bool,denied,uncurry],stop⟩
  | Num r =>
    simp only [alloc.vec.Vec.is_empty,bind_ok] at ordinary
    simp only [cells.try_value_of_operand,alloc.vec.Vec.is_empty,bind_ok]
    split at ordinary
    · rename_i empty
      simp only [empty,ite_true,cells.value_num,number_draft_eq,bind_ok] at ordinary ⊢
      obtain ⟨_,cost,next,call⟩ := b.number width here paid valid room le_rfl goodSc ordinary
      refine ⟨_,.inl cost,next,?_⟩
      rcases call with ⟨okCall,alive,pass⟩ | ⟨reason,denied,stop⟩
      · exact .inl ⟨by simp [cells.OperandBuffer.Blanket.number,okCall,uncurry],alive,pass⟩
      · exact .inr ⟨reason,by simp [cells.OperandBuffer.Blanket.number,denied,uncurry],stop⟩
    · rename_i nonempty
      simp only [nonempty,number_draft_eq,bind_ok] at ordinary ⊢
      obtain ⟨_,cost,next,call⟩ := b.converted_value width here paid valid room goodSc dim.deref
        (.inr rfl) ordinary
      refine ⟨_,cost.elim (fun h => .inr ⟨_,by simpa using bound,h⟩) Or.inl,next,?_⟩
      rcases call with ⟨okCall,alive,pass⟩ | ⟨reason,denied,stop⟩
      · exact .inl ⟨by simp [units.AmountBuffer.Blanket.amount,okCall,uncurry],alive,pass⟩
      · exact .inr ⟨reason,by simp [units.AmountBuffer.Blanket.amount,denied,uncurry],stop⟩
  | Ratio r =>
    simp only [number_draft_eq,bind_ok] at ordinary
    obtain ⟨_,cost,next,call⟩ := b.ratio_amount width here paid valid room le_rfl goodSc ordinary
    refine ⟨_,.inl cost,next,?_⟩
    rcases call with ⟨okCall,alive,pass⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨by simp [cells.try_value_of_operand,units.AmountBuffer.Blanket.amount,
        okCall,uncurry],alive,pass⟩
    · exact .inr ⟨reason,by simp [cells.try_value_of_operand,units.AmountBuffer.Blanket.amount,
        denied,uncurry],stop⟩

end Lemma.Ir.Execution
