module
public import Proofs.ExecutionBodyPlace
public import Proofs.Query.JoinTopChecked
public import Proofs.Query.RuleBody

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

/-- The pending operand is interned before its frame. On a hit neither
the existing heap entry nor its allocation history is replaced. -/
theorem Collector.pending_operand
    (b : Collector Usize host m live heap.Heap.ids cell item header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : bound + 2 ≤ Usize.max) (cellBytes : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (small : h.cells.val.length ≤ bound)
    (run : cells.thunk_pending h e f = ok (t,dst)) :
    ∃ xs, Addressable m.bits xs ∧ ∃ next,
      (steps.ListBuffer.Blanket.pending host state h e f = ok (.Ok t,next,dst) ∧
        live next (prior ++ xs) ∧ Passed m (prior ++ xs)) ∨
      ∃ reason, steps.ListBuffer.Blanket.pending host state h e f = ok (.Err reason,next,h) ∧
        GrowthStop m (prior ++ xs) reason := by
  obtain ⟨xs,charge,next,result⟩ :=
    b.thunk (bound := bound) (length := 0) width here paid (by omega) small run
  refine ⟨xs,charge.layout cellBytes items,next,?_⟩
  rcases result with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨by simp only [steps.ListBuffer.Blanket.pending,call,uncurry,bind_ok],active,pass⟩
  · exact .inr ⟨reason,by simp only [steps.ListBuffer.Blanket.pending,call,uncurry,bind_ok],stop⟩

theorem Collector.body_frame
    (b : Collector Usize host m live heap.Heap.ids cell item header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : bound + 2 ≤ Usize.max) (cellBytes : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (small : h.cells.val.length ≤ bound)
    {Φ : Frame} (frame : FrameRep nodes h pi.frame.val Φ)
    {position : Usize} (run : cells.frame_extend h pi.frame pi.expr t position = ok (f,dst)) :
    ∃ xs, Addressable m.bits xs ∧ ∃ next,
      (steps_lists.MapBuffer.Blanket.bind host state h pi t position = ok (.Ok f,next,dst) ∧
        live next (prior ++ xs) ∧ Passed m (prior ++ xs)) ∨
      ∃ reason, steps_lists.MapBuffer.Blanket.bind host state h pi t position =
        ok (.Err reason,next,h) ∧ GrowthStop m (prior ++ xs) reason := by
  obtain ⟨inst,owner,instanceAt,ownerAt,_⟩ := frame_instance_owner (frame := pi.frame)
    (I := Φ.instance) (bl := Φ.bound) (ol := Φ.owner) (heap := h) (nodes := nodes)
      (by cases Φ; exact frame)
  simp only [cells.frame_extend,cells.frame_parts,instanceAt,ownerAt,uncurry,bind_ok] at run
  obtain ⟨xs,charge,next,result⟩ :=
    b.single (bound := bound) (length := 0) width here paid (by trivial) (by omega) small run
  refine ⟨xs,charge.layout cellBytes items,next,?_⟩
  rcases result with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  · refine .inl ⟨?_,active,pass⟩
    simp [steps_lists.MapBuffer.Blanket.bind,cells.frame_parts,instanceAt,ownerAt,
      heap.Heap.try_extended,call,uncurry]
  · refine .inr ⟨reason,?_,stop⟩
    simp [steps_lists.MapBuffer.Blanket.bind,cells.frame_parts,instanceAt,ownerAt,
      heap.Heap.try_extended,call,uncurry]

end Lemma.Ir.Execution
