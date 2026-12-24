module
public import Proofs.Machine.Roots
public import Proofs.Machine.Env
public import Proofs.ExecutionCells

/-! Storage for the places of a selected definition. The root vector is
cleared but keeps its capacity. Every subsequent member either reuses
its frame or asks for room for that frame and its index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {nodes : List ir.program.Node} {inst : Usize} {j : Instance}
    {raw : Slice ir.program.Member} {ms : List MemberDecl}
    {hs : eval.heap.Heap} {roots : alloc.vec.Vec eval.outcome.Place}

structure FrameHost (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (cell word : Usize) : Prop where
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  storage : ∀ {s events h inst nodes j} (label : Usize), live s events → Passed m events →
    WfHeap nodes h → InstanceRep nodes h (inst : Usize).val j →
    ∃ (g : Growth) (capacity : Nat), h.find (.FrameRoot inst (some label)) = ok none →
      g.At host m live cell s events h.cells ∧
      IndexCapacity capacity host m live word h (events ++ g.push cell.val h.cells.val.length)

variable {cell word : Usize}

/-- The frames in the prefix are exactly those for which the checked
call succeeded. The events include the actual capacity at each call. -/
inductive FrameHistory (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (cell word inst : Usize)
    (ms : List MemberDecl) (hs : eval.heap.Heap) (initial : M) (start : List Event) :
    Nat → eval.heap.Heap → M → List Event → Prop where
  | startAt : FrameHistory host m live cell word inst ms hs initial start 0 hs initial start
  | add {i h s events next out id member} (capacity : Nat) (g : Growth) (label : Usize) :
    FrameHistory host m live cell word inst ms hs initial start i h s events →
    ms[i]? = some member → NatRep label member.label →
    (h.find (.FrameRoot inst (some label)) = ok none →
      g.At host m live cell s events h.cells ∧
      IndexCapacity capacity host m live word h (events ++ g.push cell.val h.cells.val.length)) →
    eval.heap.Heap.try_frame host h inst (some label) s = ok (.Ok id,out,next) →
    FrameHistory host m live cell word inst ms hs initial start (i+1) out next
      (events ++ bareEvents capacity [] g cell word h (.FrameRoot inst (some label)))

abbrev FamilyStop (m : Execution.Machine) (prior : List Event) (hs : eval.heap.Heap)
    (ms : List MemberDecl) (reason : eval.storage.Stop) : Prop :=
  CellStop m prior (hs.cells.val.length + ms.length) reason

theorem FrameHistory.prefix {initial : M} {start : List Event} {i : Nat} {h : eval.heap.Heap}
    (hist : FrameHistory host m live cell word inst ms hs initial start i h state prior) :
    start <+: prior := by
  induction hist with
  | startAt => exact List.prefix_refl _
  | add _ _ _ _ _ _ _ _ ih => exact ih.trans (List.prefix_append _ _)

structure FamilyFrames (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (cell word inst : Usize)
    (nodes : List ir.program.Node) (j : Instance) (ms : List MemberDecl)
    (hs : eval.heap.Heap) (initial : M) (start : List Event)
    (h : eval.heap.Heap) (ps : alloc.vec.Vec eval.outcome.Place) (s : M) : Prop where
  extendsHeap : HeapExtends hs h
  added : h.cells.val.length ≤ hs.cells.val.length + ms.length
  valid : WfHeap nodes h
  small : CellsSmall h
  ordered : List.Forall₂ (PlaceRep nodes h) ps.val (memberPlaces j ms)
  continuation : ∃ events, FrameHistory host m live cell word inst ms hs initial start
    ms.length h s events ∧ live s events ∧ Passed m events

theorem family_loop (access : FrameHost host m live cell word)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (hI : GvInternAt nodes) (hdef : List.Forall₂ (MemberRep nodes) raw.val ms)
    (room : hs.cells.val.length + ms.length + 1 < Usize.max) (wf : WfHeap nodes hs)
    (hi : InstanceRep nodes hs inst.val j) (small : CellsSmall hs) (empty : roots.val = []) :
    eval.machine.try_family_places_loop host hs inst raw roots state 0#usize ⦃ r =>
      match r.1 with
      | .Err reason => FamilyStop m prior hs ms reason
      | .Ok _ => FamilyFrames host m live cell word inst nodes j ms hs state prior
          r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  have hn := List.Forall₂.length_eq hdef
  unfold eval.machine.try_family_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × M × Usize) =>
      ms.length - q.2.2.2.val)
    (inv := fun ⟨h,ps,s,k⟩ => k.val ≤ ms.length ∧ HeapExtends hs h ∧
      h.cells.val.length ≤ hs.cells.val.length + k.val ∧ WfHeap nodes h ∧ CellsSmall h ∧
      InstanceRep nodes h inst.val j ∧
      List.Forall₂ (PlaceRep nodes h) ps.val (memberPlaces j (ms.take k.val)) ∧
      ∃ events, FrameHistory host m live cell word inst ms hs state prior k.val h s events ∧
        live s events ∧ Passed m events)
  · rintro ⟨h,ps,s,k⟩ ⟨le,ext,added,valid,tiny,instanceRep,order,events,hist,alive,pass⟩
    simp only at le ext added valid tiny instanceRep order hist alive ⊢
    unfold eval.machine.try_family_places_loop.body
    by_cases done : k ≥ raw.len
    · simp only [done,ite_true,spec_ok]
      have last : k.val = ms.length := by simp at done; omega
      rw [last,List.take_length] at order
      rw [last] at hist
      exact ⟨ext,by omega,valid,tiny,order,events,hist,alive,pass⟩
    have lt : k.val < ms.length := by simp at done; omega
    let d := ms[k.val]
    have atD : ms[k.val]? = some d := List.getElem?_eq_getElem lt
    obtain ⟨mbr,read,rel⟩ := scan_forall₂_get? hdef k.val d atD
    have readAt : Slice.index_usize raw k = ok mbr := slice_index_ok read
    obtain ⟨id,out,ordinary,grows,writes,valid',rep,tiny'⟩ := make_frame_small hI valid
      (by omega) tiny instanceRep (o := some mbr.label) (ol := some d.label) rel.1
    obtain ⟨g,capacity,storage⟩ := access.storage mbr.label alive pass valid instanceRep
    obtain ⟨next,okFrame | refused⟩ := bare_same (d := .FrameRoot inst (some mbr.label))
      width alive pass trivial ordinary (fun miss => (storage miss).2) (fun miss => (storage miss).1)
    · obtain ⟨call,alive',pass'⟩ := okFrame
      change h.try_frame host inst (some mbr.label) s = ok (.Ok id,out,next) at call
      simp only [done,ite_false,readAt,bind_ok,call,core.result.Result.Insts.CoreOpsTry.branch]
      have count : ps.val.length = k.val := by
        have := List.Forall₂.length_eq order
        simp only [memberPlaces, List.length_map, List.length_take] at this
        omega
      step with alloc.vec.Vec.push_spec ps _ (by omega) as ⟨ps',placed⟩
      step as ⟨k',succ⟩
      refine ⟨by omega,heapExtends_trans ext grows,by omega,valid',tiny',
        heapExtends_instance grows instanceRep,?_,⟨_,?_,alive',pass'⟩,by omega⟩
      · have tail : memberPlaces j (ms.take k'.val) =
            memberPlaces j (ms.take k.val) ++ [⟨j.frame d.label,d.expr⟩] := by
          rw [succ,List.take_add_one,atD]
          simp [memberPlaces]
        rw [placed,tail]
        exact List.rel_append (placesMono grows order)
          (List.Forall₂.cons ⟨rep,rel.2.2.2.1⟩ List.Forall₂.nil)
      · rw [succ]
        exact .add capacity g mbr.label hist atD rel.1 storage call
    · obtain ⟨reason,call,denied⟩ := refused
      change h.try_frame host inst (some mbr.label) s = ok (.Err reason,h,next) at call
      simp [done,readAt,call,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨events,_,hist.prefix,pass,denied,?_⟩
      intro fits
      exact bare_layout (by omega) access.cellSize access.wordSize
  · simp only
    refine ⟨Nat.zero_le _,heapExtends_refl _,by simp,wf,small,hi,?_,prior,.startAt,here,passed⟩
    simp [empty,memberPlaces]

theorem family_places_room (access : FrameHost host m live cell word)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (hI : GvInternAt nodes) (hdef : List.Forall₂ (MemberRep nodes) raw.val ms)
    (room : hs.cells.val.length + ms.length + 1 < Usize.max) (wf : WfHeap nodes hs)
    (hi : InstanceRep nodes hs inst.val j) (small : CellsSmall hs) (empty : roots.val = [])
    {available : Nat} {stride : Usize} (size : stride.val ≤ 24)
    (physical : AtCapacity available host m live stride state prior roots (ms.length - 1)) :
    let start := prior ++ bufferEvents available stride.val ms.length
    eval.machine.try_family_places host hs inst raw roots state ⦃ r => match r.1 with
      | .Err reason => FamilyStop m prior hs ms reason
      | .Ok _ => ∃ next, live next start ∧ Passed m start ∧
          (∃ cap : Usize, cap.val = available ∧ Backed host state next roots ms.length cap) ∧
          FamilyFrames host m live cell word inst nodes j ms hs next start
            r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  dsimp only
  have count : raw.len.val = ms.length := by simpa using List.Forall₂.length_eq hdef
  have cap : AtCapacity available host m live stride state prior roots (raw.len.val - 1) := by
    rwa [count]
  obtain ⟨⟨decision,next,out⟩,reserve,same,status⟩ :=
    spec_imp_exists (AtCapacity.reserve_count (count := raw.len) cap here passed width)
  change out = roots at same
  subst out
  rw [count] at status
  have cleared : alloc.vec.Vec.is_empty roots = ok true := by
    simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty]
  unfold eval.machine.try_family_places
  simp only [cleared,bind_ok,massert,ite_true,reserve,uncurry]
  cases decision with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have fail := status.2 []
    rw [List.append_nil] at fail
    refine ⟨prior,_,List.prefix_refl _,passed,PlanRoom.growthStop_of status.1 fail,?_⟩
    intro fits
    have le := Nat.mul_le_mul_left ms.length size
    have ok : ms.length * stride.val < 2 ^ (m.bits - 1) := by omega
    unfold bufferEvents
    split <;> simp [Addressable,ok]
  | Ok =>
    obtain ⟨alive,pass,storage⟩ := status
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine spec_mono (family_loop access width alive pass hI hdef room wf hi small empty) ?_
    rintro ⟨res,h,ps,s⟩ result
    cases res with
    | Ok => exact ⟨next,alive,pass,storage,result⟩
    | Err reason =>
      obtain ⟨p,ev,pre,success,failure,layout⟩ := result
      exact ⟨p,ev,(List.prefix_append _ _).trans pre,success,failure,layout⟩

theorem family_places (access : FrameHost host m live cell word)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (hI : GvInternAt nodes) (hdef : List.Forall₂ (MemberRep nodes) raw.val ms)
    (input : 4 * hs.cells.val.length < 2 ^ (m.bits - 1))
    (members : 4 * ms.length < 2 ^ (m.bits - 1)) (wf : WfHeap nodes hs)
    (hi : InstanceRep nodes hs inst.val j) (small : CellsSmall hs) (empty : roots.val = [])
    {available : Nat} {stride : Usize} (size : stride.val ≤ 24)
    (physical : AtCapacity available host m live stride state prior roots (ms.length - 1)) :
    let start := prior ++ bufferEvents available stride.val ms.length
    eval.machine.try_family_places host hs inst raw roots state ⦃ r => match r.1 with
      | .Err reason => FamilyStop m prior hs ms reason
      | .Ok _ => ∃ next, live next start ∧ Passed m start ∧
          (∃ cap : Usize, cap.val = available ∧ Backed host state next roots ms.length cap) ∧
          FamilyFrames host m live cell word inst nodes j ms hs next start
            r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  dsimp only
  have room : hs.cells.val.length + ms.length + 1 < Usize.max := by
    have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
    have bits : m.bits = 32 ∨ m.bits = 64 := by
      rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    rcases bits with eq | eq <;> rw [eq] at input members lim <;> omega
  exact family_places_room access width here passed hI hdef room wf hi small empty size physical

end Lemma.Machine
