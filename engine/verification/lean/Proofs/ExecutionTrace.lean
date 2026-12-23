module
public import Proofs.Memo.Denial
public import Proofs.ExecutionMerge
public import Proofs.ExecutionWrites
public import Proofs.Steps.GivenAt
public import Proofs.Apply.Cells

/-! A trace follows decreasing heap addresses. The path is collected backwards
and reversed once. Frame positions stay in nearest-binder order. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

/-- Each visited link attempts one append. The allocator may leave arbitrary
spare capacity after every growth. A refusal terminates the prefix. -/
inductive TraceWrites (stride : Nat) : Nat → Nat → List Event → Prop where
  | empty {i} : TraceWrites stride i 0 []
  | next {i n rest} (g : Growth) (tail : TraceWrites stride (i+1) n rest) :
      TraceWrites stride i (n+1) (g.push stride i ++ rest)

theorem TraceWrites.layout {stride start count events bits}
    (writes : TraceWrites stride start count events)
    (room : (start + count) * stride < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction writes with
  | empty => simp [Addressable]
  | @next i n rest g tail ih =>
    refine Addressable.append (Growth.push_layout g ?_) (ih ?_)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room
    · rwa [show i + 1 + n = i + (n + 1) by omega]

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    {h : heap.Heap} {nodes : List ir.program.Node}

/-- A successful traversal visits all links. A stop includes the denied
write, which must be among those links. -/
def TraceResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (stride start count : Nat)
    (call : Result (core.result.Result (alloc.vec.Vec T) storage.Stop × M))
    (post : alloc.vec.Vec T → Prop) : Prop :=
  ∃ n writes, TraceWrites stride start n writes ∧ ∃ next,
    (n = count ∧ ∃ result, call = ok (.Ok result,next) ∧ post result ∧
      live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    (0 < n ∧ n ≤ count ∧ ∃ reason, call = ok (.Err reason,next) ∧
      GrowthStop m (prior ++ writes) reason)

theorem TraceResult.granted {start count bytes : Nat}
    {call : Result (core.result.Result (alloc.vec.Vec T) storage.Stop × M)}
    {post : alloc.vec.Vec T → Prop}
    (checked : TraceResult m live prior bytes start count call post)
    (paid : Passed m prior)
    (room : (start + count) * bytes < 2 ^ (m.bits - 1))
    (grant : ∀ n writes, n ≤ count → TraceWrites bytes start n writes →
      Granted (m.after prior) writes) :
    ∃ writes next result, TraceWrites bytes start count writes ∧
      call = ok (.Ok result,next) ∧ post result ∧
      live next (prior ++ writes) ∧ Passed m (prior ++ writes) := by
  obtain ⟨n,writes,log,next,⟨rfl,result,success⟩ | ⟨_,few,reason,_,stop⟩⟩ := checked
  · exact ⟨writes,next,result,log,success⟩
  · have fit := log.layout (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room)
    obtain ⟨_,before,size,after,split,denied⟩ := stop.denied paid fit
    have yes : m.grants (prior ++ before) size = true := grant n writes few log _ _ _ split
    simp [yes] at denied

theorem TraceResult.prepend {start count : Nat} {call : Result
    (core.result.Result (alloc.vec.Vec T) storage.Stop × M)} {post : alloc.vec.Vec T → Prop}
    {bytes : Nat} (g : Growth)
    (tail : TraceResult m live (prior ++ g.push bytes start) bytes (start+1) count call post) :
    TraceResult m live prior bytes start (count+1) call post := by
  obtain ⟨n,writes,log,next,finish⟩ := tail
  refine ⟨_,_,.next g log,next,?_⟩
  simp only [List.append_assoc] at finish
  rcases finish with ⟨rfl,done⟩ | ⟨_,few,failed⟩
  · exact .inl ⟨rfl,done⟩
  · exact .inr ⟨by omega,by omega,failed⟩

theorem TraceResult.denied {start count : Nat} {call : Result
    (core.result.Result (alloc.vec.Vec T) storage.Stop × M)} {post : alloc.vec.Vec T → Prop}
    {bytes : Nat} (g : Growth) {next : M} {reason : storage.Stop}
    (stop : GrowthStop m (prior ++ g.push bytes start) reason)
    (eq : call = ok (.Err reason,next)) :
    TraceResult m live prior bytes start (count+1) call post := by
  exact ⟨_,_,.next g .empty,next,.inr ⟨by omega,by omega,reason,eq,by simpa using stop⟩⟩

private theorem pathLoop (slots : SlotsAt heap.Seg host m live stride)
    (width : m.bits = Usize.numBits) (i : Nat)
    {k : Key} (rep : PathRep h i k) (p : Usize) (atCell : p.val = i)
    (acc : alloc.vec.Vec heap.Seg) (suffix : Key)
    (saved : List.Forall₂ SegRep acc.val.reverse suffix)
    (room : acc.val.length + k.length ≤ h.cells.val.length)
    (here : live state prior) (paid : Passed m prior) :
    TraceResult m live prior stride.val acc.val.length k.length
      (cells.try_path_segments_loop (plan.typing.Slot.Blanket heap.Seg host) p h state acc)
      (fun result => List.Forall₂ SegRep result.val (k ++ suffix)) := by
  induction rep generalizing state prior p acc suffix with
  | nil hc =>
    subst atCell
    refine ⟨_,_,.empty,state,.inl ⟨rfl,?_,?_,?_,by simpa using here,by simpa using paid⟩⟩
    · exact ⟨Slice.from acc.val.reverse (by simp)⟩
    · unfold cells.try_path_segments_loop
      rw [loop.eq_1]
      simp only [cells.try_path_segments_loop.body,cells.path_step,
        given_index_cell h p _ hc,bind_ok,alloc.vec.Vec.deref_mut,core.slice.Slice.reverse,lift,uncurry]
      rfl
    · simpa [alloc.vec.Vec.val,Slice.from_val] using saved
  | @push i parent seg prefixKey g hc hp hs ih =>
    subst atCell
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at room ⊢
    obtain ⟨grow,mid,⟨dst,save,push,ready,passed⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write slots (v := acc) width here paid seg
        (lt_of_lt_of_le (by omega) h.cells.property)
    case inr =>
      apply TraceResult.denied (next := mid) grow stop
      unfold cells.try_path_segments_loop
      rw [loop.eq_1]
      simp [cells.try_path_segments_loop.body,cells.path_step,given_index_cell h p _ hc,
        save,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨v,pushed,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec acc seg
      (lt_of_lt_of_le (by omega) h.cells.property))
    cases ok_injective (push.symm.trans pushed)
    have tail := ih parent rfl dst (g :: suffix)
      (by rw [grown,List.reverse_append]; exact .cons hs saved)
      (by rw [grown]; simp; omega) ready passed
    rw [show dst.val.length = acc.val.length + 1 by simp [grown]] at tail
    apply TraceResult.prepend grow
    unfold cells.try_path_segments_loop at tail ⊢
    rw [loop.eq_1]
    simpa only [cells.try_path_segments_loop.body,cells.path_step,
      given_index_cell h p _ hc,save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] using tail

theorem tracePath (slots : SlotsAt heap.Seg host m live stride)
    (width : m.bits = Usize.numBits) (valid : WfHeap nodes h) {p : Usize}
    {k : Key} (rep : PathRep h p.val k)
    (here : live state prior) (paid : Passed m prior) :
    TraceResult m live prior stride.val 0 k.length
      (cells.try_path_segments (plan.typing.Slot.Blanket heap.Seg host) h p state)
      (fun result => List.Forall₂ SegRep result.val k) := by
  have bound := pathRep_length_le valid rep
  have small := PathRep.lt rep
  simpa only [List.append_nil] using! pathLoop slots width p.val rep p rfl
    (alloc.vec.Vec.new _) [] .nil (by simp [alloc.vec.Vec.new]; omega) here paid

private theorem positionLoop (slots : SlotsAt Usize host m live stride)
    (width : m.bits = Usize.numBits) (valid : WfHeap nodes h) (i : Nat)
    {Φ : Frame} (rep : FrameRep nodes h i Φ) (p : Usize) (atCell : p.val = i)
    (acc : alloc.vec.Vec Usize) (saved : List Nat)
    (held : List.Forall₂ WordRep acc.val saved)
    (room : acc.val.length + Φ.bound.length ≤ h.cells.val.length)
    (here : live state prior) (paid : Passed m prior) :
    TraceResult m live prior stride.val acc.val.length Φ.bound.length
      (cells.try_positions_loop (plan.typing.Slot.Blanket Usize host) p h state acc)
      (fun result => List.Forall₂ WordRep result.val (saved ++ Φ.positions)) := by
  induction i using Nat.strong_induction_on generalizing state prior p acc saved Φ with
  | _ i ih =>
    subst atCell
    cases rep with
    | root hc _ _ =>
      refine ⟨_,_,.empty,state,.inl ⟨rfl,acc,?_,?_,by simpa using here,by simpa using paid⟩⟩
      · unfold cells.try_positions_loop
        rw [loop.eq_1]
        simp only [cells.try_positions_loop.body,cells.enclosing_parent,
          given_index_cell h p _ hc,bind_ok]
      · simpa [Frame.positions,Frame.bound] using held
    | @cons _ _ parent _ a I bl ol t n e hc _ _ _ hn _ hp =>
      have lt := valid.2.1 _ _ hc parent.val (by simp [cellParts])
      simp only [Frame.bound,List.length_cons] at room ⊢
      obtain ⟨grow,mid,⟨dst,save,push,ready,passed⟩ | ⟨reason,save,stop⟩⟩ :=
        SlotsAt.write slots (v := acc) width here paid a.position
          (lt_of_lt_of_le (by omega) h.cells.property)
      case inr =>
        apply TraceResult.denied (next := mid) grow stop
        unfold cells.try_positions_loop
        rw [loop.eq_1]
        simp [cells.try_positions_loop.body,cells.enclosing_parent,given_index_cell h p _ hc,
          save,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      obtain ⟨v,pushed,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec acc a.position
        (lt_of_lt_of_le (by omega) h.cells.property))
      cases ok_injective (push.symm.trans pushed)
      have tail := ih parent.val lt hp parent rfl dst (saved ++ [n])
        (by rw [grown]; exact List.rel_append held (.cons hn .nil))
        (by rw [grown]; simp [Frame.bound]; omega) ready passed
      rw [show dst.val.length = acc.val.length + 1 by simp [grown]] at tail
      apply TraceResult.prepend grow
      unfold cells.try_positions_loop at tail ⊢
      rw [loop.eq_1]
      simpa only [cells.try_positions_loop.body,cells.enclosing_parent,
        given_index_cell h p _ hc,save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Frame.positions,Frame.bound,List.map_cons,List.append_assoc,List.singleton_append] using tail

theorem tracePositions (slots : SlotsAt Usize host m live stride)
    (width : m.bits = Usize.numBits) (valid : WfHeap nodes h) {p : Usize}
    {Φ : Frame} (rep : FrameRep nodes h p.val Φ)
    (here : live state prior) (paid : Passed m prior) :
    TraceResult m live prior stride.val 0 Φ.positions.length
      (cells.try_positions (plan.typing.Slot.Blanket Usize host) h p state)
      (fun result => List.Forall₂ WordRep result.val Φ.positions) := by
  have bound := s1_frame_bound_le valid.2.1 p.val rep
  have small := FrameRep.lt rep
  simpa only [Frame.positions,List.length_map,List.nil_append] using!
    positionLoop slots width valid p.val rep p rfl (alloc.vec.Vec.new _) [] .nil
      (by simp [alloc.vec.Vec.new]; omega) here paid

end Lemma.Ir.Execution
