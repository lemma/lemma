module
public import Proofs.Machine.TotalRun
public import Proofs.Machine.FamilyPlaces
public import Proofs.ExecutionPathCache

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.PlanRoom Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry place cell item : Usize}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    {state : M} {prior : List Event}

theorem ExplainFailure.earlier {before : List Event} {reason : eval.storage.Stop}
    (failure : ExplainFailure m before reason) (first : prior <+: before) :
    ExplainFailure m prior reason := by
  obtain ⟨tail,rfl⟩ := first
  obtain ⟨more,cause,fail,kind⟩ := failure
  exact ⟨tail ++ more,cause,by simpa only [List.append_assoc] using fail,kind⟩

theorem ExplainFailure.growth {events : List Event} {reason : eval.storage.Stop}
    (failure : GrowthStop m (prior ++ events) reason) : ExplainFailure m prior reason := by
  cases reason <;> simp only [GrowthStop] at failure
  all_goals
    obtain ⟨bytes,cause⟩ := failure
    exact ⟨events,_,cause,trivial⟩

theorem total_instance (access : TotalStorage host m live word entry place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (room : heap.cells.val.length ≤ heapRoom) :
    eval.heap.Heap.try_instance host heap ctx.program.root 0#usize
      (Array.to_slice (Std.Array.empty eval.heap.Arg)) state ⦃ r =>
      ∃ xs, Collection heap.cells.val.length 0 16 xs ∧ match r.1 with
      | .Err reason => GrowthStop m (prior ++ xs) reason
      | .Ok inst => live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
        HeapExtends heap r.2.1 ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + 1 ∧
        WfHeap ctx.program.exprs.nodes.val r.2.1 ∧
        InstanceRep ctx.program.exprs.nodes.val r.2.1 inst.val (.mk c.prog.root [] []) ∧
        CellsSmall r.2.1 ⦄ := by
  have max : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have wf := hwf.2.2.1
  obtain ⟨id,out,made,ext,len,valid,rep,cells⟩ :=
    make_instance_small (gvInternAt_of hwf.1.1) wf (by omega) small hrep.1.2.2.1
      (show PathRep heap (0#usize).val [] from .nil wf.1)
  unfold eval.cells.make_instance at made
  obtain ⟨xs,cost,next,attempt⟩ := access.strict.arguments.complete
    (bound := heap.cells.val.length) (length := 0) width here paid (by omega) le_rfl
    wf.inv.few.2.2.2.2.1 (by simp [deref_val])
    (instance_payload ctx.program.root 0#usize (alloc.vec.Vec.new eval.heap.Arg).deref) made
  unfold eval.heap.Heap.try_instance
  rw [show Array.to_slice (Std.Array.empty eval.heap.Arg) = (alloc.vec.Vec.new eval.heap.Arg).deref from rfl]
  dsimp only
  rcases attempt with ⟨call,alive,pass⟩ | ⟨reason,call,stop⟩
  · rw [call,spec_ok]
    exact ⟨_,cost,alive,pass,ext,len,valid,rep,cells⟩
  · rw [call,spec_ok]
    exact ⟨_,cost,stop⟩

theorem total_roots (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (room : heap.cells.val.length ≤ heapRoom) (fits : c.Fits) (setup : Setup c c.ann)
    {inst : Usize} {h : eval.heap.Heap}
    (cells : h.cells.val.length ≤ heap.cells.val.length + 1)
    (wf : WfHeap ctx.program.exprs.nodes.val h)
    (rep : InstanceRep ctx.program.exprs.nodes.val h inst.val (.mk c.prog.root [] []))
    (valid : CellsSmall h) :
    ∃ raw, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Definition)
        ctx.program.definitions ctx.program.root = ok raw ∧
      eval.machine.try_family_places host h inst raw.members.deref
        (alloc.vec.Vec.new eval.outcome.Place) state ⦃ r => match r.1 with
      | .Err reason => CellStop m prior (h.cells.val.length + rootMembers c) reason
      | .Ok _ => ∃ events, prior <+: events ∧ live r.2.2.2 events ∧ Passed m events ∧
        HeapExtends h r.2.1 ∧ r.2.1.cells.val.length ≤ h.cells.val.length + rootMembers c ∧
        WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
        ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) r.2.2.1.val ps ∧
          ps.length ≤ rootMembers c ∧ ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  have root : c.prog.root < c.prog.definitions.length := setup.planned.htyped.1
  obtain ⟨D,hD⟩ : ∃ D, c.prog.definitions[c.prog.root]? = some D :=
    ⟨c.prog.definitions[c.prog.root],List.getElem?_eq_getElem root⟩
  obtain ⟨raw,atRoot,decl⟩ := scan_forall₂_get? hrep.1.1 c.prog.root D hD
  have count : rootMembers c = D.members.length := by simp [rootMembers,hD]
  refine ⟨raw,?_,?_⟩
  · simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,hrep.1.2.2.1.1,atRoot]
  have max : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have space := fits.1.items
  have members : D.members.length ≤ c.prog.memberCount :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨D,List.mem_of_getElem? hD,rfl⟩)
  have fresh : AtCapacity 0 host m live access.strict.place state prior
      (alloc.vec.Vec.new eval.outcome.Place) (D.members.length - 1) :=
    ⟨⟨0#usize,rfl,access.strict.places.layout here⟩,fun n _ => access.strict.places.grow here n⟩
  rw [count]
  refine spec_mono (family_places_room frames width here paid (gvInternAt_of hwf.1.1)
    (raw := raw.members.deref) (ms := D.members) (by simpa [deref_val] using decl.1)
    (by omega) wf rep valid rfl (by have := access.strict.placeSize; omega) fresh) ?_
  rintro ⟨decision,out,roots,next⟩ post
  cases decision with
  | Err => exact post
  | Ok =>
    obtain ⟨start,_,_,_,built⟩ := post
    obtain ⟨events,hist,alive,pass⟩ := built.continuation
    refine ⟨events,(List.prefix_append _ _).trans hist.prefix,alive,pass,built.extendsHeap,
      built.added,built.valid,built.small,_,built.ordered,by simp [memberPlaces],fun π => ?_⟩
    constructor
    · rintro ⟨D',member,atD,inside,rfl⟩
      rw [hD] at atD
      cases atD
      exact List.mem_map.mpr ⟨member,inside,rfl⟩
    · intro inside
      obtain ⟨member,mem,rfl⟩ := List.mem_map.mp inside
      exact ⟨D,member,hD,mem,rfl⟩

end Lemma.Machine
