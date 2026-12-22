module
public import Proofs.ExecutionStrict
public import Proofs.ExecutionLiteral
public import Proofs.Machine.SuppliedStep
public import Proofs.Steps.GivenReadsLeaf

/-! A matching scalar is already a heap draft in the request. The only
copies are the words of a newly interned text or large number. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {memo : outcome.Memo} {bound : Nat}

abbrev ScalarWrites (bound : Nat) :=
  SuppliedWrites bound (fun length => Collection bound length 4)

theorem ScalarWrites.layout {bits work events}
    (record : ScalarWrites bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | empty => simp [Addressable]
  | scalar size receipt => exact receipt.layout (by omega) (by omega)

/-- Literal storage at a request site starts at the state reached by
resolving the member's paths. Each hit leaves the host unchanged. -/
theorem StrictHost.scalar_call (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {d : heap.Draft} {length : Option Usize} {limit : Nat} {id : Usize}
    (kind : Literal d length limit) (size : limit ≤ max 2048 bound)
    (intern : h.intern d = ok (id,out)) :
    ∃ writes, ScalarWrites bound writes ∧ ∃ next,
      (literalCall host state h d length = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, literalCall host state h d length = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  cases kind with
  | boolean value | small value | ratio value =>
    obtain ⟨_,charge,t,success⟩ :=
      b.magnitudes.single (bound := bound) (length := 0) width here paid
        (by trivial) room small intern
    refine ⟨_,.scalar (Nat.zero_le _) charge,t,?_⟩
    rcases success with ⟨call,alive,grant⟩ | refusal
    · exact .inl ⟨call,alive,grant⟩
    · exact .inr refusal
  | words law len =>
    obtain ⟨_,charge,t,success⟩ :=
      b.magnitudes.complete (bound := bound) width here paid room small
        valid.inv.few.2.1 rfl (word_payload law) intern
    refine ⟨_,.scalar (len.trans size) charge,t,?_⟩
    rcases success with ⟨call,alive,grant⟩ | refusal
    · exact .inl ⟨call,alive,grant⟩
    · exact .inr refusal


theorem StrictHost.number (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {r : math.rationals.Rational} {id : Usize} (good : Rational.Valid r)
    (intern : h.intern (.Num (numDraft r)) = ok (id,out)) :
    ∃ writes, ScalarWrites bound writes ∧ ∃ next,
      (h.try_number host r state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_number host r state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  cases r with
  | Small x =>
    simp only [heap.Heap.try_number,number_draft_eq,bind_ok,numDraft,heap.Heap.try_numeric]
    exact b.scalar_call width here paid valid room small (.small x) (le_max_left _ _) intern
  | Large parts =>
    obtain ⟨count,sum,length,le⟩ := large_count good
    simp only [heap.Heap.try_number,number_draft_eq,bind_ok,numDraft,heap.Heap.try_numeric,sum,lift]
    exact b.scalar_call width here paid valid room small
      (.words (.number parts.negative _ _ length) le) (le_max_left _ _) intern

end Lemma.Ir.Execution
