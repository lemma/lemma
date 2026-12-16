module
public import Proofs.Machine.BytesElementOutput
public import Proofs.Machine.BytesBuilders

/-! The successful scan finds every extended frame already in the memo. The second pass and strict values therefore use the original heap. Counts are positional throughout. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

open Lemma.Ir

abbrev readTailBody (ps : alloc.vec.Vec eval.outcome.Place) (z : RawCursor eval.outcome.Place) :=
  step_elementwise_loop.body ps z.1 z.2

def ElementArrays (n : Usize) (ts : alloc.vec.Vec Usize) (ps : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) :=
  ts.val.length = n.val ∧ ps.val.length = n.val ∧ os.val.length = n.val ∧
  PushRoom ts.val.length idBytes ∧ PushRoom ps.val.length placeBytes ∧ PushRoom os.val.length outcomeBytes

abbrev ElementCursor := eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec eval.outcome.Place × OutcomeVec × Usize

abbrev elementReadBody (m : eval.outcome.Memo) (p : eval.outcome.Place) (v n e : Usize) (z : ElementCursor) :=
  element_reads_loop.body m p v n e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def ElementReadWrites (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (v n e : Usize) (ts : alloc.vec.Vec Usize) (ps : alloc.vec.Vec eval.outcome.Place) (os : OutcomeVec) :=
  History (elementReadBody m p v n e) (fun z r => match r with
    | .done y => y.1 = z.1
    | .cont (heap,u,places,outs,j) => ∃ t q o, ElementAt z.1 p v e z.2.2.2.2 j t q heap ∧
        eval.reads.get m q = ok (some o) ∧ z.2.1.push t = ok u ∧ z.2.2.1.push q = ok places ∧
        z.2.2.2.1.push o = ok outs)
    (h,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize) (h,ts,ps,os)

theorem elementReadWrites {h m p v n e ts ps os nodes} (wf : WfHeap nodes h) (bytes : HeapBytes h)
    (call : element_reads h m p v n e = ok ((ts,ps,os),h)) :
    ElementReadWrites h m p v n e ts ps os := by
  unfold element_reads at call
  obtain ⟨⟨heap,u,places,outs⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold ElementReadWrites
  refine StoreRun.finish ?_ wf (Replay.wf_room wf) bytes
  refine StoreRun.iterate Prod.fst Prod.fst run ?_
  rintro ⟨x,a,b,c,i⟩ r body
  dsimp only [elementReadBody,element_reads_loop.body] at body
  split at body
  · obtain ⟨⟨t,h1⟩,elt,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨q,h2⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨opt,get,body⟩ := (bind_eq_ok ..).mp body
    obtain _ | o := opt
    · exact (fail_not_ok body).elim
    obtain ⟨w,out,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,thunk,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨z,place,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact (elementAt (p := p) elt inc make).map fun work => ⟨t,q,o,work,get,thunk,place,out⟩
  cases Result.ok_injective body
  exact .same rfl

def ElementDone (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (l e : Usize) (kind : eval.steps_lists.Kind) (rs : alloc.vec.Vec eval.outcome.Place)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  ∃ a head, SingleRead a head ∧
    ((list_operand h m p.frame l = ok (.Pass a o,hv) ∧ rs = head) ∨ ∃ v n ts ps os result heap,
      list_operand h m p.frame l = ok (.Elements a v n,h) ∧ n.val ≤ 2^30 ∧
      first_missing h m p ⟨v,n⟩ e 0#usize = ok (none,h) ∧ MissingScan h m p ⟨v,n⟩ e none h ∧
      element_reads h m p v n e = ok ((ts,ps,os),h) ∧ ElementReadWrites h m p v n e ts ps os ∧ ElementArrays n ts ps os ∧
      CountedPushPath (readTailBody ps) ps.val.length placeBytes head rs ∧
      rs.val = a :: ps.val ∧ eval.outcomes.strict h os.deref = ok (result,heap) ∧
      StrictSources h os.deref result heap ∧
      match result with
      | .Violation u => o = u ∧ hv = heap
      | .Values vs => heap = h ∧ ValuePath os.deref vs ∧ ElementOutput ctx h p kind ts vs o hv)

def ElementRawWork (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (l e : Usize) (kind : eval.steps_lists.Kind) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  (∀ q k, s = .Need q k → ElementNeed h m p l e q k hv) ∧
  ∀ rs o, s = .Done rs o → ElementDone ctx h m p l e kind rs o hv

theorem readTail {a head ps rs} (one : SingleRead a head) (le : ps.val.length ≤ 2^30)
    (call : step_elementwise_loop ps head 0#usize = ok rs) :
    CountedPushPath (readTailBody ps) ps.val.length placeBytes head rs ∧ rs.val = a :: ps.val := by
  have cap : head.val.length + ps.val.length ≤ 2^32 := by rw [one.2.1,List.length_singleton]; omega
  have space : 2^30 + 1 ≤ Usize.max := by scalar_tac
  have width : head.val.length + ps.val.length ≤ Usize.max := by rw [one.2.1,List.length_singleton]; omega
  refine ⟨pushPathWide cap (by decide) call ?_,?_⟩
  · intro u i r body
    dsimp only [readTailBody,step_elementwise_loop.body] at body
    split at body
    · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  · have eq := spec_at (Lists.lb_ew_loop_spec ps head width) call
    simpa [one.2.1] using eq

set_option maxHeartbeats 600000 in
theorem elementRawWork {ctx h m p l e kind s hv} (spare : hv.cells.val.length < Usize.max)
    (limit : h.cells.val.length ≤ visitCells) (ready : ElementInput ctx h m p l e kind)
    (bytes : HeapBytes hv)
    (call : step_elementwise ctx h m p ⟨l,e⟩ kind 0#usize = ok (s,hv)) :
    ElementRawWork ctx h m p l e kind s hv := by
  obtain ⟨c,L,es,Φ,op,a,b,env,place,left,right,side⟩ := ready
  obtain ⟨memo,wf,we⟩ := Lists.lb_stepEnv_parts env
  have room := Lists.listRoom_of_env env
  have pure := Lists.lb_pureEnv_self env
  refine ⟨fun _ _ eq => elementNeed wf room.2 spare bytes (eq ▸ call),?_⟩
  rintro rs o rfl
  unfold step_elementwise at call
  obtain ⟨⟨lr,h1⟩,read,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  cases lr with
  | Need => cases Result.ok_injective call
  | Pass q u =>
    obtain ⟨head,one,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨q,rs,singleRead one,.inl ⟨read,rfl⟩⟩
  | Elements q v n =>
    rcases Lists.list_operand_spec h m es p.frame l Φ a memo wf we place.1 left room with
      ⟨x,-,-,err,fail⟩ | spec
    · rw [fail] at read; simp at read
    obtain ⟨same,matchRead⟩ := spec_at spec read
    change h1 = h at same
    subst h1
    obtain ⟨x,fixed,val,items,list,count,cap⟩ : ∃ x, Memo.ofEntries es ⟨Φ,a⟩ = some (.val x) ∧
        ValueRep ctx.program.exprs.nodes.val h v.val x ∧ ∃ items, x.asList? = some items ∧
        n.val = items.length ∧ items.length ≤ 2^30 := by
      cases hx : Memo.ofEntries es ⟨Φ,a⟩ with
      | none => rw [hx] at matchRead; exact matchRead.elim
      | some u =>
        cases u with
        | violation => rw [hx] at matchRead; exact matchRead.elim
        | val x => rw [hx] at matchRead; exact ⟨x,rfl,matchRead.2⟩
    obtain ⟨⟨missing,h2⟩,scan,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    obtain _ | ⟨q',i⟩ := missing
    case some => cases Result.ok_injective call
    obtain ⟨same,all⟩ := spec_at (Lists.lb_first_missing_loop_spec h m es p ⟨v,n⟩ e Φ op b x items
      memo wf we room place.1 place.2 right val list count cap 0#usize) scan
    subst h2
    obtain ⟨⟨⟨ts,ps,os⟩,h3⟩,build,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    obtain ⟨same,thunks,places,outs,outcomes,gets⟩ := spec_at
      (Lists.lb_element_reads_spec h m es p v n e Φ op b x items memo wf we room place.1 place.2
        right val list count.le cap (fun j hj _ => all j hj (Nat.zero_le _))) build
    subst h3
    have initial := visitBytes wf room.2 (by omega)
    have scanned := missingScan wf (Replay.wf_room wf) initial scan
    have written := elementReadWrites wf initial build
    rw [count,List.take_length] at thunks
    rw [count,List.take_of_length_le (by rw [Lists.lb_elementPlaces_length])] at places gets
    have lt : ts.val.length = n.val := by simpa [ids,count] using thunks.length_eq
    have lp : ps.val.length = n.val := by simpa [Lists.lb_elementPlaces_length,count] using places.length_eq
    have lo : os.val.length = n.val := by
      rw [outcomes.length_eq,s1_gets_length gets,Lists.lb_elementPlaces_length,count]
    have arrays : ElementArrays n ts ps os := ⟨lt,lp,lo,
      pushRoom (rawRoom (by omega) (by decide)).1 (by decide),
      pushRoom (rawRoom (by omega) (by decide)).1 (by decide),
      pushRoom (rawRoom (by omega) (by decide)).1 (by decide)⟩
    obtain ⟨head,one,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨reads,tail,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨result,heap⟩,test,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    have first := singleRead one
    obtain ⟨paid,eq⟩ := readTail first (by omega) tail
    have sources := strictSources test (fun _ _ =>
      ⟨_,h,heapExtends_refl _,wf,limit.trans (by decide),.inr ⟨wf,room.2,limit,by have := room.slack; omega⟩⟩)
    cases result with
    | Violation u =>
      cases Result.ok_injective call
      exact ⟨q,head,first,.inr ⟨v,n,ts,ps,os,_,_,read,by omega,scan,scanned,build,written,arrays,paid,eq,test,sources,rfl,rfl⟩⟩
    | Values vs =>
      have same := s1_strict_values_heap test
      subst heap
      obtain ⟨-,xs,okVals,hvs⟩ := spec_at (s1_strict wf (s1_pure_room pure) os.deref
        (by rw [deref_val]; exact outcomes)) test
      have types := side x items outs xs fixed list gets okVals
      have ew : Lists.ewTail ctx h p kind ts vs reads = ok (.Done rs o,hv) := by
        cases kind <;> exact call
      obtain ⟨rfl,output⟩ := elementOutput pure place.1 (by omega) limit (Lists.lb_vals_rep hvs) types bytes ew
      exact ⟨q,head,first,.inr ⟨v,n,ts,ps,os,_,_,read,by omega,scan,scanned,build,written,arrays,paid,eq,test,sources,
        rfl,valuePath (by simp [lo,count]; exact cap) test,output⟩⟩

end Lemma.Machine.GlobalBytes
