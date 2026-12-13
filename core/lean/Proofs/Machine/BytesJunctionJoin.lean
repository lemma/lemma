module
public import Proofs.Machine.BytesFold

/-! The two junction loops. Every prefix retains the read table, each boolean
join, and each replacement of the optional violation, including abandoned ones. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists

namespace Lemma.Machine.GlobalBytes

theorem GatherBound.joinRep {nodes h g n r y} (bound : GatherBound nodes h g n)
    (word : Usize.max = 2^64-1) (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    {b} (rep : RepRep nodes h r b) (call : g.join_rep r = ok y) : GatherBound nodes h y n := by
  unfold Gathered.join_rep at call
  obtain ⟨z,join,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have next := bound.join word wf cells rep join
  exact ⟨next.rep,next.made,next.reads,next.table⟩

def BoolJoin (h : eval.heap.Heap) (b : Bool) (g : Gathered) (hv : eval.heap.Heap) (y : Gathered) :=
  ∃ id, eval.cells.value_bool h b = ok (id,hv) ∧ DraftCall h (.Bool b) id hv ∧
    g.join_rep (.Single id) = ok y ∧ GatherPoint y

theorem boolJoin (word : Usize.max = 2^64-1) {nodes h g n b id hv y}
    (wf : WfHeap nodes h) (cells : h.cells.val.length + 1 ≤ 2^55)
    (bound : GatherBound nodes h g n) (size : n ≤ graphLimit)
    (make : eval.cells.value_bool h b = ok (id,hv)) (join : g.join_rep (.Single id) = ok y) :
    BoolJoin h b g hv y ∧ Lists.Grew nodes h hv 1 ∧ GatherBound nodes hv y n := by
  obtain ⟨⟨i,u⟩,eq,grew,val⟩ := spec_imp_exists (Lists.value_bool_spec h b wf (by omega))
  cases Result.ok_injective (eq.symm.trans make)
  change Lists.Grew nodes h hv 1 at grew
  have small := grew.2.2.1.trans cells
  have next := (bound.extend grew.1).joinRep word grew.2.1 small (r := .Single id) (b := .single (.bool b)) val join
  have put : h.intern (.Bool b) = ok (id,hv) := make
  have fit : VecFits hv.cells.val.length cellBytes := by unfold VecFits cellBytes isizeMax; omega
  refine ⟨⟨id,make,⟨put,Replay.intern_ok_shape put,internPathOf put fit (.inr ?_)⟩,
    join,next.point word small size⟩,grew,next⟩
  intro before c placed step
  cases Result.ok_injective step
  rfl

abbrev RepVec := alloc.vec.Vec Rep
abbrev PlaceSlice := Slice eval.outcome.Place

inductive JunctionReads (ps : PlaceSlice) (b : Bool) (reps : RepVec) (m : Usize)
    (base : eval.heap.Heap) (start : Gathered) : eval.heap.Heap → Gathered → Usize → Prop where
  | initial : GatherPoint start → JunctionReads ps b reps m base start base start 0#usize
  | next {h g k hv y j p x} : JunctionReads ps b reps m base start h g k →
      junction_loop0_loop0.body ps b reps m h g k = ok (.cont (hv,y,j)) →
      ps.val[k.val]? = some p → g.read p = ok x → GatherPoint x →
      ((hv,y) = (h,x) ∨ BoolJoin h b x hv y) →
      JunctionReads ps b reps m base start hv y j

theorem junctionReads (word : Usize.max = 2^64-1) {nodes h g n b hv y reps m} {ps : PlaceSlice}
    (wf : WfHeap nodes h) (cells : h.cells.val.length + ps.val.length + 1 ≤ 2^55)
    (bound : GatherBound nodes h g n) (size : n + ps.val.length ≤ graphLimit)
    (call : junction_loop0_loop0 h ps b g reps m 0#usize = ok (hv,y)) :
    (∃ i, JunctionReads ps b reps m h g hv y i) ∧ WfHeap nodes hv ∧
      hv.cells.val.length + 1 ≤ 2^55 ∧ GatherBound nodes hv y (n + ps.val.length) := by
  unfold junction_loop0_loop0 at call
  refine QueryCanon.loop_ok_inv
    (fun z : eval.heap.Heap × Gathered × Usize =>
      JunctionReads ps b reps m h g z.1 z.2.1 z.2.2 ∧ WfHeap nodes z.1 ∧
      z.1.cells.val.length ≤ h.cells.val.length + z.2.2.val ∧
      GatherBound nodes z.1 z.2.1 (n + z.2.2.val) ∧ z.2.2.val ≤ ps.val.length)
    (fun z => (∃ i, JunctionReads ps b reps m h g z.1 z.2 i) ∧ WfHeap nodes z.1 ∧
      z.1.cells.val.length + 1 ≤ 2^55 ∧ GatherBound nodes z.1 z.2 (n + ps.val.length)) ?_
    ⟨.initial (bound.point word (by omega) (by omega)),wf,by simp,by simpa using bound,by simp⟩ call
  rintro ⟨a,x,k⟩ ⟨prior,valid,le,space,count⟩ out body
  change junction_loop0_loop0.body ps b reps m a x k = ok out at body
  have edge := body
  dsimp only [junction_loop0_loop0.body] at body
  dsimp only at prior valid le space count
  split at body
  · obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨r,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨hit,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨a1,x1⟩,act,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have slot := QueryCanon.slice_index_eq_ok get
    have lt := List.getElem?_eq_some_iff.mp slot |>.choose
    obtain ⟨i,add,hi⟩ := usize_add_ok (x := k) (y := 1#usize) (by scalar_tac)
    cases Result.ok_injective (inc.symm.trans add)
    have step : j.val = k.val + 1 := by simpa using hi
    have after : GatherBound nodes a u (n + j.val) := by
      simpa only [step,Nat.add_assoc] using space.read read
    have point := after.point word (by omega) (by omega)
    split at act
    · obtain ⟨⟨id,h2⟩,make,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨z,join,act⟩ := (bind_eq_ok ..).mp act
      cases Result.ok_injective act
      obtain ⟨paid,grew,next⟩ := boolJoin word valid (by omega) after (by omega) make join
      have := grew.2.2.1
      exact ⟨.next prior edge slot read point (.inr paid),grew.2.1,by dsimp only; omega,next,
        by dsimp only; omega⟩
    · cases Result.ok_injective act
      exact ⟨.next prior edge slot read point (.inl rfl),valid,by dsimp only; omega,after,
        by dsimp only; omega⟩
  · cases Result.ok_injective body
    exact ⟨⟨k,prior⟩,valid,by dsimp only; omega,space.rep,space.made,
      space.reads.trans (Nat.add_le_add_left count _),space.table.trans (Nat.add_le_add_left count _)⟩

def PaidRep (nodes : List ir.program.Node) (h : eval.heap.Heap) (r : Rep) :=
  (∃ a, RepRep nodes h r a) ∧ RepSets Retained r

theorem violationPaid (word : Usize.max = 2^64-1) {nodes h r y}
    (cells : h.cells.val.length ≤ 2^55) (call : violation_rep r = ok y) : PaidRep nodes h y := by
  unfold violation_rep at call
  obtain ⟨top,-,call⟩ := (bind_eq_ok ..).mp call
  have rep : ∃ a, RepRep nodes h y a := by
    split at call
    · obtain ⟨u,eq,rep⟩ := spec_imp_exists (QueryLists.top_rep_spec nodes h)
      cases Result.ok_injective (eq.symm.trans call)
      exact ⟨_,rep⟩
    · obtain ⟨u,eq,rep⟩ := spec_imp_exists (QueryLists.final_rep_spec nodes h)
      cases Result.ok_injective (eq.symm.trans call)
      exact ⟨_,rep⟩
  have made : RepSets Built y := by
    split at call <;> simp only [top_rep,final_rep] at call
    all_goals
      obtain ⟨parts,empty,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact Creator.emptyParts _ empty
  exact ⟨rep,retainRep word (repRoom_of_rep rep.choose_spec (cells.trans (by decide))) made⟩

def PaidOption (nodes : List ir.program.Node) (h : eval.heap.Heap) (v : Option Rep) :=
  ∀ r, v = some r → PaidRep nodes h r

def ViolationChange (nodes : List ir.program.Node) (h : eval.heap.Heap) (r : Rep)
    (v u : Option Rep) :=
  (eval.query.decide.may_violation r = ok false ∧ u = v) ∨
    (eval.query.decide.may_violation r = ok true ∧ ∃ x y,
      violation_rep r = ok x ∧ PaidRep nodes h x ∧
      (match v with | none => ok x | some z => z.join x) = ok y ∧
      (∀ s, v = some s → JoinWork s x) ∧ PaidRep nodes h y ∧ u = some y)

inductive Violations (nodes : List ir.program.Node) (h : eval.heap.Heap) (b : Bool)
    (n : Usize) (reps : RepVec) (start : Bool) : Bool → Bool → Option Rep → Usize → Prop where
  | initial : Violations nodes h b n reps start start true none 0#usize
  | next {vals v k every vals' u j r} :
      Violations nodes h b n reps start true vals v k →
      junction_loop0_loop1.body h b n reps true vals v k = ok (.cont (every,vals',u,j)) →
      reps.val[k.val]? = some r → ViolationChange nodes h r v u → PaidOption nodes h u →
      Violations nodes h b n reps start every vals' u j

theorem violations (word : Usize.max = 2^64-1) {nodes h b n reps start every vals v}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (call : junction_loop0_loop1 h b n reps start true none 0#usize = ok (every,vals,v)) :
    (∃ k, Violations nodes h b n reps start every vals v k) ∧ PaidOption nodes h v := by
  unfold junction_loop0_loop1 at call
  refine QueryCanon.loop_ok_inv
    (fun z : Bool × Bool × Option Rep × Usize =>
      Violations nodes h b n reps start z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ PaidOption nodes h z.2.2.1)
    (fun z => (∃ k, Violations nodes h b n reps start z.1 z.2.1 z.2.2 k) ∧ PaidOption nodes h z.2.2)
    ?_ ⟨.initial,by intro r eq; cases eq⟩ call
  rintro ⟨e,a,x,k⟩ ⟨path,prior⟩ out body
  change junction_loop0_loop1.body h b n reps e a x k = ok out at body
  dsimp only at path prior
  cases e with
  | false => cases Result.ok_injective body; exact ⟨⟨k,path⟩,prior⟩
  | true =>
    have edge := body
    simp only [junction_loop0_loop1.body,↓reduceIte] at body
    split at body
    · obtain ⟨r,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨go,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨vs,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨hit,test,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨u,act,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have slot := (vec_index_usize_eq_ok_iff ..).mp get
      cases hit with
      | false =>
        cases Result.ok_injective act
        exact ⟨.next path edge slot (.inl ⟨test,rfl⟩) prior,prior⟩
      | true =>
        obtain ⟨y,make,act⟩ := (bind_eq_ok ..).mp act
        obtain ⟨z,join,act⟩ := (bind_eq_ok ..).mp act
        cases Result.ok_injective act
        have first := violationPaid (nodes := nodes) word cells make
        have last : PaidRep nodes h z := by
          cases x with
          | none => cases Result.ok_injective join; exact first
          | some s =>
            have rep := joinedRep word wf cells (prior s rfl).1.choose_spec first.1.choose_spec join
            exact ⟨rep,retainRep word (repRoom_of_rep rep.choose_spec (cells.trans (by decide)))
              (Creator.joinRep _ join)⟩
        have paid : PaidOption nodes h (some z) := by intro r eq; cases eq; exact last
        have work (s) (eq : x = some s) :=
          joinWork word cells (prior s eq).1.choose_spec first.1.choose_spec
        exact ⟨.next path edge slot (.inr ⟨test,y,z,make,first,by cases x <;> exact join,
          work,last,rfl⟩) paid,paid⟩
    · cases Result.ok_injective body
      exact ⟨⟨k,path⟩,prior⟩

end Lemma.Machine.GlobalBytes
