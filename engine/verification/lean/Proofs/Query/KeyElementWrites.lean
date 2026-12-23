module
public import Proofs.Query.KeyInstanceWrites
public import Proofs.Query.KeyElement
public import Proofs.ExecutionRow

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open AbsStep Lemma.eval PlanRoom QueryLists QueryTable QuerySearch
open Lemma.eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {place word entry stride : Usize} {bound : Nat}
    {h : heap.Heap} {look : Look} {c : Ctx} {seen : List Place} {R : Place → ARec}

theorem MergeHost.element_calls {cell item header size : Usize}
    (b : MergeHost host m live word entry)
    (strict : StrictHost host m live) (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits)
    (hn : WfExprs look.ctx.program.exprs.nodes.val)
    (wf : WfHeap look.ctx.program.exprs.nodes.val h)
    (given : ReadRepsRep look.ctx.program.exprs.nodes.val h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (places : bound * place.val < 2 ^ (m.bits - 1))
    (bytes : c.prog.maxKey * stride.val < 2 ^ (m.bits - 1))
    {reads cost : Nat} {v k : Usize} {x : Value} {t : Thunk} {ts : List Thunk}
    (hv : ValueRep look.ctx.program.exprs.nodes.val h v.val x)
    (hts : x.asList? = some ts) (hk : ts[k.val]? = some t)
    (two : 2 ≤ cost)
    (charge : (∀ ρ ∈ t.reads, ρ ∈ seen) →
      2 + (elemVals (repOf R) t).length * c.prog.maxKey ≤ cost)
    (heapSize : h.cells.val.length + cost ≤ bound)
    (readSize : reads + cost ≤ bound) :
    ElementCalls (eval.cells.RowBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket query.table.Rep host)
      (fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
      (fun _ reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason)
      look h c seen R v k t reads := by
  constructor
  · rintro s ⟨xs,ax,active,grants⟩ th dst pick
    obtain ⟨ys,record,next,run⟩ := rows.element (length := 0) (bound := bound)
      width active grants wf (by omega) (by omega) hv hts (List.getElem?_eq_some_iff.mp hk).1 pick
    have space := record.layout cells (by rw [Nat.max_zero]; exact items)
    rcases run with ⟨yes,valid,pass⟩ | ⟨reason,rest,no,_,_,stop⟩
    · exact ⟨next,.inl ⟨yes,_,ax.append space,by rwa [← List.append_assoc],
        by rwa [← List.append_assoc]⟩⟩
    · exact ⟨next,.inr ⟨reason,rest,no,_,ax.append space,by rwa [← List.append_assoc]⟩⟩
  · exact slots.key_store width (by omega)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) places)
  · intro ready dst n kept hc hr
    have pay := charge ready
    have one : t.reads.length ≤ 1 := by cases t <;> simp [Thunk.reads]
    exact b.instance_calls strict slots reps width hn (readRepsRep_mono kept.1 given)
      count room cells items places bytes (by omega) (by omega)

end Lemma.Ir.Execution
