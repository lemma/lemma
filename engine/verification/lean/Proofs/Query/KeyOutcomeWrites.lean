module
public import Proofs.Query.KeyOutcomes
public import Proofs.Query.KeyFieldWrites
public import Proofs.Query.WitnessWrites
public import Proofs.Query.RustSearchLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryLists QueryTable QuerySearch
open Lemma.eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {stride entry : Usize} {count : Nat}
    {h : heap.Heap} {look : Look} {w : Late.World} {A : Annotations}
    {seen : List Place} {R : Place → ARec}

set_option maxHeartbeats 600000 in
/-- Each entry is written after constructing its first witness. Even a discarded
    alternative contributes its allocation events to the history. -/
theorem StrictHost.first_calls (b : StrictHost host m live)
    (outcomes : SlotsAt outcome.Outcome host m live stride)
    (entries : SlotsAt outcome.Entry host m live entry)
    (width : m.bits = Usize.numBits) (P : RepsAt w A look h seen R)
    (room : count ≤ Usize.max) (bytes : count * entry.val < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 5 * count) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 16 < 2 ^ (m.bits - 1))
    (sizes : ∀ r ∈ look.reps.reps.val, (3 + repLen r) * stride.val < 2 ^ (m.bits - 1)) :
    FirstCalls (WitnessBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Entry host)
      (fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
      (fun _ reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason)
      w look h R count := by
  refine ⟨?_,entries.key_store width room bytes⟩
  rintro s dst p π r k ⟨xs,ax,active,grants⟩ kept added lt fit hp hr mem
  have E := (P.mono kept).env
  have space : (dst.cells.val.length + 5) * 96 < 2 ^ (m.bits - 1) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) cells
  have inner : max 65536 dst.cells.val.length * 16 < 2 ^ (m.bits - 1) := by
    rcases Nat.le_total 65536 dst.cells.val.length with ge | le
    · rw [max_eq_right ge]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right _ 5) (by decide)) space
    · rw [max_eq_left le]; exact items
  obtain ⟨ys,ay,next,reads⟩ := b.witnesses_checked (p := p) (ρ := π) outcomes width
    active grants E.ctxRep E.wf E.delta hp.1 kept.2.2 fit space inner hr .Pass
    (by intro eq; cases eq) ((P.repLen r mem).trans (Nat.div_le_self _ _)) (sizes r mem)
  refine spec_mono reads ?_
  rintro ⟨res,out,t⟩ ⟨eq,post⟩
  dsimp only at eq post
  subst t
  cases res with
  | Ok ws =>
    obtain ⟨valid,paid,ordinary,ext,wf,small,le,represented⟩ := post
    exact .inl ⟨⟨_,ax.append ay,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,
      witness_buffer ordinary,⟨ext,wf,small⟩,le,ws,rfl,represented⟩
  | Err reason =>
    exact .inr ⟨reason,rfl,_,ax.append ay,by rw [← List.append_assoc]; exact post.2.1⟩

end Lemma.Ir.Execution
