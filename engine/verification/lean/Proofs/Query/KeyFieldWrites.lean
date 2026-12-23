module

public import Proofs.Query.KeyFields
public import Proofs.ExecutionKeyRead
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {place : Usize} {base count : Nat}

theorem SlotsAt.key_store {T : Type} (slots : SlotsAt T host m live place)
    (width : m.bits = Usize.numBits) (room : count ≤ Usize.max)
    (bytes : count * place.val < 2 ^ (m.bits - 1)) :
    KeyStore (plan.typing.Slot.Blanket T host)
      (fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
      (fun _ reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason) count := by
  rintro s ⟨xs,ax,active,grants⟩ keys p dst lt push
  obtain ⟨g,t,run⟩ := slots.write width active grants p
    (show keys.val.length < Usize.max by omega)
  have fit := Growth.push_layout g (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ lt) bytes)
  rcases run with ⟨out,write,eq,ready,pass⟩ | ⟨reason,no,stop⟩
  · cases ok_injective (eq.symm.trans push)
    exact ⟨t,.inl ⟨write,_,ax.append fit,by rwa [← List.append_assoc],
      by rwa [← List.append_assoc]⟩⟩
  · exact ⟨t,.inr ⟨reason,keys,no,_,ax.append fit,by rwa [← List.append_assoc]⟩⟩

/-- The key frame is interned before its place enters the read buffer. A refusal
    at the second write preserves the history of the first. -/
theorem StrictHost.key_fields (b : StrictHost host m live)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (ctx : context.Ctx) (inst : Usize)
    (room : base + count + 1 ≤ Usize.max)
    (cells : (base + count + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : count * place.val < 2 ^ (m.bits - 1)) :
    KeyFieldCalls (eval.cells.FrameBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
      (fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
      (fun _ reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason)
      ctx inst base count := by
  constructor
  · rintro s ⟨xs,ax,active,grants⟩ h i p out _ size call
    obtain ⟨writes,record,t,run⟩ := b.key_frame width active grants (by omega)
      (Nat.le_of_lt size) (key_frame_result call)
    have fit := record.layout cells (by rw [Nat.max_zero]; exact items)
    rcases run with ⟨frame,ready,pass⟩ | ⟨reason,no,stop⟩
    · exact ⟨t,.inl ⟨frame,_,ax.append fit,by rwa [← List.append_assoc],
        by rwa [← List.append_assoc]⟩⟩
    · exact ⟨t,.inr ⟨reason,no,_,ax.append fit,by rwa [← List.append_assoc]⟩⟩
  · exact slots.key_store width (by omega) bytes

end Lemma.Ir.Execution
