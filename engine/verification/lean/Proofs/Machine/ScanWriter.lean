module
public import Proofs.Machine.PlaceWriter
public import Specification.Ir.ScanStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

/-- Each successful write returns the host state for the next operation.
The bound counts heap cells, including pending elements. -/
structure ScanWriter (M : Type) (n : Nat) extends PlaceWriter M n where
  search : eval.context.SearchBuffer M
  index : ∀ {state t}, live state → eval.table.KeyTable.new = ok t →
    table.index state ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok out => live r.2 ∧ out = t ⦄
  remember : ∀ {state} {t : eval.table.KeyTable} {id added out},
    live state → t.entries.val.length ≤ n →
    eval.table.KeyTable.insert t (id,0#usize,0#usize) 0#usize = ok (added,out) →
    table.remember state t (id,0#usize,0#usize) 0#usize ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok b => live r.2.1 ∧ b = added ∧ r.2.2 = out ⦄
  store : ∀ {state} {v : alloc.vec.Vec Usize} {id out}, live state → v.val.length < n →
    alloc.vec.Vec.push v id = ok out →
    table.plantypingSlotSelfUsizeInst.store state v id ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok _ => live r.2.1 ∧ r.2.2 = out ⦄
  push : ∀ {state} {s : eval.stacks.IdStack} {id out}, live state → IdStackOk s n →
    s.top.val < n → eval.stacks.IdStack.push s id = ok out →
    search.push state s id ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok _ => live r.2.1 ∧ r.2.2 = out ⦄

variable {M : Type} {n : Nat}

def ScanWriter.Returns (w : ScanWriter M n)
    (r : core.result.Result Unit eval.storage.Stop × eval.machine.Scan × M)
    (post : eval.machine.Scan → Prop) : Prop :=
  match r.1 with
  | .Err reason => w.failed reason
  | .Ok _ => w.live r.2.2 ∧ post r.2.1

def ScanWriter.Finishes (w : ScanWriter M n)
    (r : core.result.Result eval.machine.Scan eval.storage.Stop × M)
    (post : eval.machine.Scan → Prop) : Prop :=
  match r.1 with
  | .Err reason => w.failed reason
  | .Ok out => w.live r.2 ∧ post out

open plan.occurrences.Direct.Insts in
def directScan (n : Nat) : ScanWriter Unit n where
  toPlaceWriter := directWriter n
  search := Lemma_irEvalContextSearchBuffer
  index := by
    rintro ⟨⟩ t _ call
    simp [directWriter,Lemma_irEvalTableIndexBuffer.index,call]
  remember := by
    rintro ⟨⟩ t id added out _ _ call
    simp [directWriter,Lemma_irEvalTableIndexBuffer.remember,call]
  store := by
    rintro ⟨⟩ v id out _ _ call
    simp [directWriter,Lemma_irPlanTypingSlot.store,call]
  push := by
    rintro ⟨⟩ s id out _ _ _ call
    simp [directWriter,Lemma_irEvalContextSearchBuffer.push,call]

end Lemma.Machine
