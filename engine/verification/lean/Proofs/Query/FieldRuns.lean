module
public import Proofs.Query.FieldCache
public import Proofs.Query.ConditionBoth

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom Classical

variable {M : Type}

def FieldStep (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (h : heap.Heap) (keep : Nat × Bool → Prop) (n : Nat) (g : GivenAt)
    (r : core.result.Result Bool storage.Stop × heap.Heap × table.KeyTable × M) :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      FieldCache keep r.2.2.1 (n+1) ∧ ∃ out, r.1 = .Ok out ∧ (out = true ↔ keep (fieldOf g))) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

def FieldRuns (frame : cells.FrameBuffer M) (outer : plan.premises.TableBuffer M (alloc.vec.Vec Usize))
    (word : plan.premises.TableBuffer M Usize) (bits : plan.premises.TableBuffer M Bool)
    (idx : table.IndexBuffer M) (m : Machine) (live : M → List Event → Prop)
    (ctx : context.Ctx) (h : heap.Heap) (sel : Selection) (seeds : Slice Bool)
    (keep : Nat × Bool → Prop) (limit : Nat) :=
  ∀ g t n state prior, n < limit → FieldCache keep t n → live state prior → Passed m prior →
    decide_label frame outer word bits idx ctx h sel seeds g t state ⦃ r =>
      FieldStep m live prior h keep n g r ⦄

def Filtered (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (h : heap.Heap) (keep : Nat × Bool → Prop) (gs : List GivenAt)
    (r : core.result.Result (alloc.vec.Vec GivenAt) storage.Stop × heap.Heap × M) :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ out, r.1 = .Ok out ∧ out.val = gs.filter fun g => decide (keep (fieldOf g))) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

end Lemma.Ir.Execution.Conditions
