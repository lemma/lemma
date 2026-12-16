module
public import Proofs.Machine.BytesLookupOut
public import Proofs.Machine.BytesRawUnit
public import Proofs.Machine.BytesRawGather
public import Proofs.Steps.ListsStepMap

/-! Raw operands in concrete step. The output of places_of is not a set.
A lookup appends all key positions, even those equal to earlier positions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists

namespace Lemma.Machine.GlobalBytes

def GatherFinish (h : eval.heap.Heap) (g : eval.reads.Gathered) :=
  ∀ os, g = .Got os → ∃ result hv, eval.outcomes.strict h os.deref = ok (result,hv) ∧
    StrictSources h os.deref result hv ∧ ∀ vs, result = .Values vs → ValuePath os.deref vs

def RawOperands (h : eval.heap.Heap) (m : eval.outcome.Memo) (frame : Usize) (es : Slice Usize) :=
  ∃ ps g, eval.reads.places_of frame es = ok ps ∧
    CountedPushPath (placesBody frame es) es.val.length placeBytes (alloc.vec.Vec.new _) ps ∧
    eval.reads.gather m ps.deref = ok g ∧ RawGatherPath m ps.deref g ∧ GatherFinish h g

theorem rawOperands {h nodes m frame es ps g} (space : h.cells.val.length + 2 ≤ Usize.max)
    (wf : WfHeap nodes h) (small : CellsSmall h) (limit : h.cells.val.length ≤ visitCells)
    (size : (es : Slice Usize).val.length ≤ 2^30)
    (make : eval.reads.places_of frame es = ok ps) (call : eval.reads.gather m ps.deref = ok g)
    (finish : ∀ os, g = .Got os → ∃ t, eval.outcomes.strict h os.deref = ok t) :
    RawOperands h m frame es := by
  have places := rawPlaces size make
  have len : ps.val.length = es.val.length := by simpa using places.2.1
  have gather := rawGatherPath (by simpa [len] using size) call
  refine ⟨ps,g,make,places,call,gather,?_⟩
  rintro os rfl
  obtain ⟨⟨result,hv⟩,test⟩ := finish os rfl
  have count : os.val.length = ps.val.length := by simpa using gather.2.1
  refine ⟨result,hv,test,strictSources test (fun _ _ => ⟨nodes,h,heapExtends_refl _,wf,limit.trans (by decide),.inr ⟨wf,small,limit,space⟩⟩),?_⟩
  rintro vs rfl
  exact valuePath (by simpa [count,len] using size) test

def FixedRaw (h : eval.heap.Heap) (m : eval.outcome.Memo) (frame : Usize) (make : Result (alloc.vec.Vec Usize))
    (xs : List Usize) :=
  ∃ es, make = ok es ∧ es.val = xs ∧ GraphRoom es.val.length idBytes ∧ RawOperands h m frame es.deref

def ValueFinish (h : eval.heap.Heap) (m : eval.outcome.Memo) (frame : Usize) (es : Slice Usize)
    (P : alloc.vec.Vec eval.outcome.Place → alloc.vec.Vec Usize → Prop) :=
  ∀ ps os vs h1, eval.reads.places_of frame es = ok ps → eval.reads.gather m ps.deref = ok (.Got os) →
    eval.outcomes.strict h os.deref = ok (.Values vs,h1) → P ps vs

theorem valueFinish {h m frame es ps g P}
    (size : (es : Slice Usize).val.length ≤ 2^30)
    (make : eval.reads.places_of frame es = ok ps) (get : eval.reads.gather m ps.deref = ok g)
    (finish : ∀ os vs, g = .Got os → eval.outcomes.strict h os.deref = ok (.Values vs,h) →
      vs.val.length ≤ 2^30 → P ps vs) : ValueFinish h m frame es P := by
  intro ps' os vs h1 make' get' test
  cases Result.ok_injective (make.symm.trans make')
  cases Result.ok_injective (get.symm.trans get')
  have same := s1_strict_values_heap test
  subst h1
  have count : ps.val.length = es.val.length := by simpa using (rawPlaces size make).2.1
  have len : os.val.length = ps.val.length := by
    simpa using (rawGatherPath (by simpa [count] using size) get).2.1
  have ids : vs.val.length = os.val.length := by
    simpa using (valuePath (by simpa [len,count] using size) test).2.1
  exact finish os vs rfl test (by omega)

abbrev lookupBody (ks : Slice Usize) (z : RawCursor Usize) :=
  step_lookup_loop.body ks z.1 z.2

def LookupRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (t : Usize) (ks : Slice Usize) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  ∃ head es, (alloc.vec.Vec.new _).push t = ok head ∧ GraphRoom head.val.length idBytes ∧
    step_lookup_loop ks head 0#usize = ok es ∧
    CountedPushPath (lookupBody ks) ks.val.length idBytes head es ∧ RawOperands h m p.frame es.deref ∧
    ValueFinish h m p.frame es.deref
      (fun ps vs => ∃ o, LookupPath ctx h p.frame vs.deref o hv ∧ s = .Done ps o)

theorem lookupRaw {ctx h m p t ks s hv nodes} (space : h.cells.val.length + 2 ≤ Usize.max)
    (wf : WfHeap nodes h) (small : CellsSmall h) (limit : h.cells.val.length ≤ visitCells)
    (size : (ks : Slice Usize).val.length + 1 ≤ 2^28)
    (post : ∀ v o, s = eval.outcome.Stepped.Done v o → WfHeap nodes hv ∧ hv.cells.val.length ≤ 2^56 ∧ HeapBytes hv)
    (call : step_lookup ctx h m p t ks = ok (s,hv)) : LookupRaw ctx h m p t ks s hv := by
  unfold step_lookup at call
  obtain ⟨head,put,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨es,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨ps,make,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
  have one : head.val.length = 1 := by simp [Replay.vec_push_ok_val put]
  have path : CountedPushPath (lookupBody ks) ks.val.length idBytes head es := by
    refine pushPathOf (by omega) (by decide) run ?_
    intro u i r body
    dsimp only [lookupBody,step_lookup_loop.body] at body
    split at body
    · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    · cases Result.ok_injective body
      exact ⟨by scalar_tac,rfl⟩
  have len := path.2.1
  have cap : es.deref.val.length ≤ 2^30 := by simpa using (show es.val.length ≤ 2^30 by omega)
  refine ⟨head,es,put,rawRoom (by omega) (by decide),run,path,
    rawOperands space wf small limit cap make get ?_,valueFinish cap make get ?_⟩
  · rintro os rfl
    obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨t,test⟩
  rintro os vs rfl test count
  simp only [test,bind_ok,Std.uncurry_apply_pair] at call
  obtain ⟨⟨out,hv'⟩,lookup,call⟩ := (bind_eq_ok ..).mp call
  cases out with
  | none => simp at call
  | some o =>
    cases Result.ok_injective call
    obtain ⟨wf',-,bytes⟩ := post _ _ rfl
    exact ⟨o,lookupPath wf small limit (by simpa using count) wf' bytes lookup,rfl⟩

/-- A missing list has no read vector. A missing thunk drops the singleton
already built for the list. The generated index differs for first and last. -/
def EndNeed (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (l : Usize) (first : Bool) (q : eval.outcome.Place) (k : Usize) (hv : eval.heap.Heap) :=
  k = 0#usize ∧ (list_operand h m p.frame l = ok (.Need q,hv) ∨
    ∃ a v n heap reads i t, list_operand h m p.frame l = ok (.Elements a v n,heap) ∧
      one_read a = ok reads ∧ reads.val = [a] ∧ GraphRoom reads.val.length placeBytes ∧
      n ≠ 0#usize ∧ (if first then i = 0#usize else n - 1#usize = ok i) ∧
      eval.cells.element heap v i = ok (t,hv) ∧ eval.reads.force hv m t = ok (.Need q))

theorem endNeed {ctx h m p l first q k hv}
    (call : step_end ctx h m p l first = ok (.Need q k,hv)) : EndNeed h m p l first q k hv := by
  unfold step_end at call
  obtain ⟨⟨lr,heap⟩,read,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  cases lr with
  | Need a => cases Result.ok_injective call; exact ⟨rfl,.inl read⟩
  | Pass a o =>
    obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
  | Elements a v n =>
    obtain ⟨reads,put,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨y,eq,one⟩ := spec_imp_exists (Lists.one_read_spec a)
    cases Result.ok_injective (put.symm.trans eq)
    have room := rawRoom (show reads.val.length ≤ 2^30 by simp [one]) (show placeBytes ≤ 16 by decide)
    split at call
    · obtain ⟨⟨o,heap'⟩,-,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
    rename_i nonempty
    split at call
    · rename_i yes
      obtain ⟨⟨t,heap'⟩,element,call⟩ := (bind_eq_ok ..).mp call
      simp only [Std.uncurry_apply_pair] at call
      obtain ⟨f,force,call⟩ := (bind_eq_ok ..).mp call
      cases f with
      | Got =>
        obtain ⟨w,-,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
      | Need =>
        cases Result.ok_injective call
        exact ⟨rfl,.inr ⟨a,v,n,heap,reads,_,t,read,put,one,room,nonempty,by simp [yes],element,force⟩⟩
    · rename_i no
      obtain ⟨i,sub,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨t,heap'⟩,element,call⟩ := (bind_eq_ok ..).mp call
      simp only [Std.uncurry_apply_pair] at call
      obtain ⟨f,force,call⟩ := (bind_eq_ok ..).mp call
      cases f with
      | Got =>
        obtain ⟨w,-,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
      | Need =>
        cases Result.ok_injective call
        exact ⟨rfl,.inr ⟨a,v,n,heap,reads,i,t,read,put,one,room,nonempty,by simpa [no] using sub,
          element,force⟩⟩

end Lemma.Machine.GlobalBytes
