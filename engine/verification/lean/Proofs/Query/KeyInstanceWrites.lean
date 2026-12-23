module
public import Proofs.Query.KeyFieldWrites
public import Proofs.Query.KeyInstance
public import Proofs.Query.DecisionInputs
public import Proofs.Steps.StepKeyedLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryLists QueryTable QuerySearch
open Lemma.eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {place word entry stride : Usize} {bound : Nat}
    {h : heap.Heap} {look : Look} {c : Ctx} {seen : List Place} {R : Place → ARec}

theorem MergeHost.instance_calls (b : MergeHost host m live word entry)
    (strict : StrictHost host m live) (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (width : m.bits = Usize.numBits)
    (hn : WfExprs look.ctx.program.exprs.nodes.val)
    (given : ReadRepsRep look.ctx.program.exprs.nodes.val h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (places : bound * place.val < 2 ^ (m.bits - 1))
    (bytes : c.prog.maxKey * stride.val < 2 ^ (m.bits - 1))
    {reads : Nat} (heapSize : h.cells.val.length + c.prog.maxKey ≤ bound)
    (readSize : reads + c.prog.maxKey ≤ bound) :
    InstanceCalls (eval.cells.FrameBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
      (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
      (fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
      (fun _ reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason)
      look h c seen R reads := by
  constructor
  · intro i j ps field
    have length := fields_le_max field
    exact strict.key_fields slots width _ _ (by omega)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) cells) items
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) places)
  · intro j ps field
    have length := fields_le_max field
    exact slots.key_store width (by omega)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) places)
  · rintro t ⟨xs,ax,active,grants⟩ j ps dst field kept keys pos
    have length := fields_le_max field
    obtain ⟨ys,ay,next,call⟩ := b.key_inputs reps width active grants hn kept.2.1
      (readRepsRep_mono kept.1 given) count room cells (by omega) pos
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (pos.length_eq.le.trans length)) bytes)
    refine spec_mono call ?_
    rintro ⟨r,s⟩ ⟨eq,run⟩
    cases eq
    rw [List.append_assoc] at run
    match r with
    | .Ok v =>
      obtain ⟨ready,pass,replay,ok⟩ := run
      exact .inl ⟨⟨_,ax.append ay,ready,pass⟩,replay,(fun _ e => by cases e),(fun _ e => by cases e; exact ok)⟩
    | .Err (.Need p) =>
      obtain ⟨ready,pass,replay,d,σ,mem,rep,absent,before⟩ := run
      refine .inl ⟨⟨_,ax.append ay,ready,pass⟩,replay,?_,fun _ e => by cases e⟩
      intro e same
      cases same
      exact ⟨p,d,σ,rfl,mem,rep,absent,before⟩
    | .Err (.Stop reason) =>
      exact .inr ⟨reason,rfl,_,ax.append ay,run.2.1⟩

end Lemma.Ir.Execution
