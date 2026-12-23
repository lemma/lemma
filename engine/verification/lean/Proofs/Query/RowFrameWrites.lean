module
public import Proofs.Query.RustLists1Elem
public import Proofs.ExecutionUnitColumns
public import Proofs.ExecutionBodyPlace
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists QueryLists

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {header stride cell word place : Usize} {nodes : List ir.program.Node}
    {h : heap.Heap} {p : outcome.Place} {v e : Usize} {x : Value} {ts : List Thunk} {Φ : Frame}

private theorem fresh_rows (fresh : FreshHost T host m live stride)
    (width : m.bits = Usize.numBits) (s : M) (n : Usize)
    (active : ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
    (fit : n.val * stride.val < 2 ^ (m.bits - 1)) :
    ∃ next, (plan.premises.TableBuffer.Blanket.fresh T host s n =
      ok (.Ok (alloc.vec.Vec.new T), next) ∧
        ∃ xs, Addressable m.bits xs ∧ live next (prior ++ xs) ∧ Passed m (prior ++ xs)) ∨
      ∃ reason, plan.premises.TableBuffer.Blanket.fresh T host s n = ok (.Err reason,next) ∧
        ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason := by
  obtain ⟨xs,ax,here,paid⟩ := active
  have space : Addressable m.bits (freshEvents n.val stride.val) := by
    by_cases zero : n.val = 0 <;> simp [Addressable,freshEvents,zero,fit]
  obtain ⟨next,run⟩ := fresh_column fresh width here paid n
  rcases run with ⟨call,valid,pass⟩ | ⟨reason,call,stop⟩
  · exact ⟨next,.inl ⟨call,_,ax.append space,by rwa [← List.append_assoc],
      by rwa [← List.append_assoc]⟩⟩
  · exact ⟨next,.inr ⟨reason,call,_,ax.append space,by rwa [← List.append_assoc]⟩⟩

theorem Collector.row_calls (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (fresh : FreshHost outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (prior : List Event)
    (frame : FrameRep nodes h p.frame.val Φ)
    (hx : ValueRep nodes h v.val x) (hts : x.asList? = some ts)
    (slack : h.cells.val.length + 3 * ts.length + 1 ≤ Usize.max)
    (cells : (h.cells.val.length + 3 * ts.length + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (thunks : ts.length * stride.val < 2 ^ (m.bits - 1))
    (places : ts.length * place.val < 2 ^ (m.bits - 1)) (e : Usize) :
    RowCalls (steps_lists.MapBuffer.Blanket host)
      (fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs))
      (fun _ reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason)
      nodes h p v e ts := by
  constructor
  · intro s n active len
    exact fresh_rows b.fresh width s n active (by rwa [len])
  · intro s n active len
    exact fresh_rows fresh width s n active (by rwa [len])
  · rintro s dst k t h1 i q out ⟨xs,ax,here,paid⟩ lt added pick inc bound
    have le := added.2.2.1
    obtain ⟨ys,record,next,run⟩ := b.selected_frame (p := p) (e := e) (i := i) width here paid added.2.1 (by omega)
      (heapExtends_frame added.1 frame) (heapExtends_value added.1 hx) hts lt pick bound
    have budget : dst.cells.val.length + 2 ≤ h.cells.val.length + 3 * ts.length := by omega
    have space := (record.mono budget).layout cells (by rw [Nat.max_zero]; exact items)
    rcases run with ⟨done,eq,valid,pass⟩ | ⟨reason,partialHeap,fail,ext,wf,stop⟩
    · exact ⟨next,.inl ⟨done,eq,_,ax.append space,by rwa [← List.append_assoc],
        by rwa [← List.append_assoc]⟩⟩
    · exact ⟨next,.inr ⟨reason,partialHeap,fail,ext,wf,_,ax.append space,
        by rwa [← List.append_assoc]⟩⟩

theorem Collector.checked_element_places {state : M}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (fresh : FreshHost outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hn : WfExprs nodes) (room : ListRoom h)
    {op cond : Expr} (frame : FrameRep nodes h p.frame.val Φ)
    (hop : ExprRep nodes p.expr.val op) (he : ExprRep nodes e.val cond)
    (hx : ValueRep nodes h v.val x) (hts : x.asList? = some ts)
    (cells : (h.cells.val.length + 3 * ts.length + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (thunks : ts.length * stride.val < 2 ^ (m.bits - 1))
    (places : ts.length * place.val < 2 ^ (m.bits - 1)) :
    query.astep.lists.try_element_places (steps_lists.MapBuffer.Blanket host)
        h p v e state ⦃ r => ∃ xs, Addressable m.bits xs ∧
      ((live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
        ∃ tv pv, r.1 = .Ok (tv,pv) ∧ directElements h p v e = ok ((tv,pv),r.2.1) ∧
          Grew nodes h r.2.1 (3 * ts.length) ∧
          List.Forall₂ (fun (i : Usize) t => ThunkRep nodes r.2.1 i.val t) tv.val ts ∧
          List.Forall₂ (PlaceRep nodes r.2.1) pv.val (elementPlaces op Φ ts cond)) ∨
       ∃ reason, r.1 = .Err reason ∧ HeapExtends h r.2.1 ∧ WfHeap nodes r.2.1 ∧
          GrowthStop m (prior ++ xs) reason ∧ reason = .Refused ∧
          ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  have cap := room.asList_len hx hts
  have le : h.cells.val.length ≤ heapRoom := room.1
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  have calls := b.row_calls fresh width prior (p := p) frame hx hts (by omega)
    cells items thunks places e
  refine spec_mono (element_places_with_storage _ hw hn room p v e hx hts frame hop he calls
    (state := state) ⟨[],by simp [Addressable],by simpa using here,by simpa using paid⟩) ?_
  rintro r (⟨tv,pv,eq,⟨xs,ax,active,grants⟩,rest⟩ | ⟨reason,eq,ext,wf,xs,ax,stop⟩)
  · exact ⟨_,ax,.inl ⟨active,grants,tv,pv,eq,rest⟩⟩
  · exact ⟨_,ax,.inr ⟨reason,eq,ext,wf,stop,stop.denied paid ax⟩⟩

end Lemma.Ir.Execution
