module
public import Proofs.ExecutionAmountCost
public import Proofs.ExecutionUnitInclude
public import Proofs.ExecutionStated
public import Proofs.ExecutionAmountSchedule
public import Proofs.Steps.PureIntern

/-! Each factor retains its own path, including a pending member
only after a successful memo lookup. The next factor starts with
the reads and the allocation history of its predecessors. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev measuredInput (A : AmIn) : given.MeasuredInput := ⟨A.ctx,A.memo,A.known,A.s⟩

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h dst : heap.Heap} {A : AmIn}
    {reads : alloc.vec.Vec outcome.Place} {r : FactorResult} {bound : Nat}
    {path : Usize} {kp : given.KnownPath} {key : Key}

theorem StrictHost.factor (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (okA : AmOk A) (program : planWork A.c.prog A.c.ann ≤ bound)
    (wellformed : A.Tm.WF A.c.prog A.I.definition)
    (ext : HeapExtends A.heap0 h) (valid : WfHeap A.nodes h)
    (room : h.cells.val.length + 4 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    (lookup : given.KnownPaths.of A.known path = ok kp)
    (known : KnownPathRep A.nodes h A.c A.M True kp key)
    (len : reads.val.length + (kp.reads.val.length + 1) ≤ stepRoom)
    (ordinary : given.read_factor A.ctx h A.memo A.known A.s path = ok (r,dst)) :
    let call := given.MeasuredInput.factor host (measuredInput A) h reads path state
    ∃ writes, FactorCost bound writes ∧ ∃ next,
      (∃ step, call = ok (.Ok step,dst,next) ∧ FactorOutcome reads r step ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap A.nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have followed := known.2.2.2 trivial
  simp only [given.read_factor,lookup,bind_ok] at ordinary
  simp only [given.MeasuredInput.factor,lookup,bind_ok]
  by_cases wrong : kp.class = .Wrong
  · have env := ga_stepEnv_ext okA.hE ext valid
    simp only [wrong,copy_ty_ok,bind_ok] at ordinary ⊢
    obtain ⟨⟨reported,dest⟩,raise,finish⟩ := (bind_eq_ok ..).mp ordinary
    simp [uncurry] at finish
    obtain ⟨rfl,rfl⟩ := finish
    obtain ⟨writes,bill,t,attempt⟩ := b.raise_single width here paid env.1 env.2.1
      (heapExtends_frame ext okA.hS.1) room
      (.shape env.2.2.2.2.1 program okA.hS.2.2.2.2.2 wellformed) raise
    refine ⟨_,.wrong ⟨_,small,bill⟩,t,?_⟩
    rcases attempt with ⟨made,active,grants⟩ | ⟨why,partialHeap,denied,grow,wf,stop⟩
    · exact .inl ⟨.Done reads reported,by simp [made,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
        ⟨reads,rfl,by simp [alloc.vec.Vec.new]⟩,active,grants⟩
    · exact .inr ⟨why,partialHeap,by simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err],grow,wf,stop⟩
  obtain ⟨j,I,hj,rep⟩ : ∃ j I, kp.instance = some j ∧ InstanceRep A.nodes h j.val I := by
    cases cls : kp.class <;> rw [cls] at followed
    · obtain ⟨j,I,_,someJ,_,rep,_⟩ := followed
      exact ⟨j,I,someJ,rep⟩
    · obtain ⟨j,_,I,_,someJ,_,_,rep,_⟩ := followed
      exact ⟨j,I,someJ,rep⟩
    · exact (wrong cls).elim
  have direct : given.path_read A.ctx h A.memo kp = ok (r,dst) := by
    cases cls : kp.class <;> simp only [cls] at ordinary <;> first | exact ordinary | exact (wrong cls).elim
  obtain ⟨cp,copy,cpeq⟩ := s1_spec_exists (copy_places_spec kp.reads.deref)
  rw [deref_val] at cpeq
  simp only [given.path_read,hj,copy,bind_ok] at direct
  obtain ⟨full,_,eq⟩ := s1_spec_exists (ga_places_loop0 reads kp.reads (by omega))
  have few : full.val.length < stepRoom := by rw [eq,List.length_append]; omega
  obtain ⟨rs,bill,t,append⟩ := SlotsAt.append_operands b.reads b.placeSize width here paid
    (row := reads) (sizes := kp.reads.deref) (i := 0#usize) (by rwa [deref_val]) few.le bound
  have spent : FactorCost bound rs := .read ⟨_,by omega,.operands bill⟩
  cases cls : kp.class
  case Wrong => exact (wrong cls).elim
  all_goals
    simp only [hj,units.append_operands]
    rcases append with ⟨saved,active,grants⟩ | ⟨reason,failure,stop⟩
    case inr =>
      exact ⟨_,spent,t,.inr ⟨reason,h,by simp [failure,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],heapExtends_refl _,valid,stop⟩⟩
    simp only [saved,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [cls] at direct
  ·
    obtain ⟨⟨id,out⟩,create,finish⟩ := (bind_eq_ok ..).mp direct
    simp [uncurry] at finish
    obtain ⟨rfl,rfl⟩ := finish
    obtain ⟨writes,charge,u,attempt⟩ := b.collect.single (length := 0)
      (d := .Inst j) width active grants trivial (by omega) small create
    refine ⟨_,spent.append (.intern charge),u,?_⟩
    rcases attempt with ⟨made,active',paid'⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨.Done full (.Val id),by simp [heap.Heap.try_inst,made,uncurry],
        ⟨full,rfl,by rw [cpeq,eq]⟩,by simpa using active',by simpa using paid'⟩
    · exact .inr ⟨reason,h,by simp [heap.Heap.try_inst,denied,uncurry,WorldId.from_err],
        heapExtends_refl _,valid,by simpa using stop⟩
  · rename_i base label
    obtain ⟨expr,member,rest⟩ := (bind_eq_ok ..).mp direct
    have info := known.2.1
    rw [cls] at info
    obtain ⟨_,l,_,_,_,nat,_⟩ := info
    obtain ⟨frame,out,create,rep',_⟩ := s1_make_frame valid (by omega) j I rep
      (some label) (some l) nat
    simp only [cells.member_place,create,bind_ok,uncurry] at rest
    obtain ⟨events,charge,u,attempt⟩ := b.collect.single (length := 0)
      (d := .FrameRoot j (some label)) width active grants trivial (by omega) small create
    have bill' : FactorCost bound (rs ++ events) := spent.append (.intern charge)
    simp only [member,bind_ok,heap.Heap.try_frame]
    rcases attempt with ⟨made,active',paid'⟩ | ⟨reason,denied,stop⟩
    case inr =>
      exact ⟨_,bill',u,.inr ⟨reason,h,by simp [denied,uncurry,WorldId.from_err],
        heapExtends_refl _,valid,by simpa using stop⟩⟩
    obtain ⟨hit,get,finish⟩ := (bind_eq_ok ..).mp rest
    simp only [made,bind_ok,uncurry,get]
    let p : outcome.Place := ⟨frame,expr⟩
    cases hit with
    | none =>
      cases ok_injective finish
      exact ⟨_,bill',u,.inl ⟨.Need p 0#usize,rfl,rfl,by simpa using active',by simpa using paid'⟩⟩
    | some o =>
      obtain ⟨saved,write,last⟩ := (bind_eq_ok ..).mp finish
      cases ok_injective last
      obtain ⟨g,v,attempt⟩ := SlotsAt.write b.reads (v := full) width active' paid' p (by omega)
      refine ⟨_,bill'.append (.read ⟨stepRoom,by omega,.operands
        (.push (g := g) b.placeSize few)⟩),v,?_⟩
      rcases attempt with ⟨after,push,add,alive,accepted⟩ | ⟨reason,push,stop⟩
      all_goals unfold p at push
      · refine .inl ⟨.Done after o,by simp [push,uncurry],⟨after,rfl,?_⟩,
          by simpa using alive,by simpa using accepted⟩
        rw [Replay.vec_push_ok_val add,Replay.vec_push_ok_val write,cpeq,eq,List.append_assoc]
      · exact .inr ⟨reason,dst,by simp [push,uncurry,WorldId.from_err],
          rep'.1,rep'.2.1,by simpa using stop⟩

end Lemma.Ir.Execution
