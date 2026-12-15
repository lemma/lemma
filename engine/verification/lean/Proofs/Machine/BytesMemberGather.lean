module
public import Proofs.Machine.BytesOperands

/-! Each accepted member replaces the accumulator and performs two reads.
Keep all three intermediate states, even if the reads are duplicates. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.table
open Lemma.Link.QueryAStep Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

theorem givenMember {rr : ReadReps} {p r} (get : rr.rep p = ok (some r)) : r ∈ rr.reps.val := by
  unfold ReadReps.rep at get
  obtain ⟨o,-,get⟩ := (bind_eq_ok ..).mp get
  cases o with
  | none => cases Result.ok_injective get
  | some i =>
    obtain ⟨v,idx,get⟩ := (bind_eq_ok ..).mp get
    cases Result.ok_injective get
    exact List.mem_of_getElem? ((vec_index_usize_eq_ok_iff ..).mp idx)

structure GatherPoint (g : Gathered) : Prop where
  nested : RepSets Retained g.rep
  reads : SeenStorage g.reads g.seen

structure GatherBound (nodes : List ir.program.Node) (base : eval.heap.Heap)
    (g : Gathered) (n : Nat) : Prop where
  rep : ∃ a, RepRep nodes base g.rep a
  made : MadeGathered g
  reads : g.reads.val.length ≤ n
  table : g.seen.entries.val.length ≤ n

theorem GatherBound.fresh {nodes h g} (new : Gathered.new = ok g) :
    GatherBound nodes h g 0 := by
  obtain ⟨a,init,rep,seen,-⟩ := spec_imp_exists (gathered_new_spec nodes h)
  cases Result.ok_injective (new.symm.trans init)
  exact ⟨⟨_,rep⟩,madeNew new,seen.1.length_eq.le,seenRep_entries seen⟩

theorem GatherBound.point {nodes base g n} (bound : GatherBound nodes base g n)
    (word : Usize.max = 2^64-1) (cells : base.cells.val.length ≤ 2^55)
    (le : n ≤ graphLimit) : GatherPoint g := by
  obtain ⟨a,rep⟩ := bound.rep
  obtain ⟨first,new,ins⟩ := bound.made.2
  exact ⟨retainRep word (repRoom_of_rep rep (cells.trans (by decide))) bound.made.1,
    graphRoom (graphFit (bound.reads.trans le) (by decide)) (by decide),first,new,
    indexHistory word new ins (bound.table.trans le)⟩

theorem GatherBound.read {nodes base g n p y} (bound : GatherBound nodes base g n)
    (call : g.read p = ok y) : GatherBound nodes base y (n+1) := by
  obtain ⟨same,path,-,len,count⟩ := readGrowth call
  refine ⟨by rw [same]; exact bound.rep,⟨?_,bound.made.2.more path⟩,
    len.trans (Nat.succ_le_succ bound.reads),count.trans (Nat.succ_le_succ bound.table)⟩
  rw [same]
  exact bound.made.1

theorem joinedRep {nodes base x r y a b} (word : Usize.max = 2^64-1)
    (wf : WfHeap nodes base) (cells : base.cells.val.length ≤ 2^55)
    (left : RepRep nodes base x a) (rep : RepRep nodes base r b) (call : Rep.join x r = ok y) :
    ∃ c, RepRep nodes base y c := by
  have room : a.size + b.size + 2 ≤ Usize.max := by
    have := repRep_size_le_cells rep
    have := repRep_size_le_cells left
    omega
  obtain ⟨z,eq,c,hc,-⟩ := spec_imp_exists (QueryTable.rep_join_spec_wf wf left rep room)
  cases Result.ok_injective (call.symm.trans eq)
  exact ⟨c,hc⟩

theorem GatherBound.join {nodes base g n r y} (bound : GatherBound nodes base g n)
    (word : Usize.max = 2^64-1) (wf : WfHeap nodes base) (cells : base.cells.val.length ≤ 2^55)
    {b} (rep : RepRep nodes base r b) (call : g.rep.join r = ok y) :
    GatherBound nodes base {g with rep := y} n := by
  obtain ⟨a,left⟩ := bound.rep
  obtain ⟨c,hc⟩ := joinedRep word wf cells left rep call
  exact ⟨⟨c,hc⟩,⟨Creator.joinRep _ call,bound.made.2⟩,bound.reads,bound.table⟩

inductive MemberVisits (rr : ReadReps) (f e : Usize) (ps : ReadVec) : Gathered → Usize → Prop where
  | start {g} : Gathered.new = ok g → GatherPoint g → MemberVisits rr f e ps g 0#usize
  | next {g i y j} : MemberVisits rr f e ps g i →
      abstract_member_loop2.body rr f e ps g i = ok (.cont (y,j)) →
      (y = g ∨ ∃ p r z x, rr.rep p = ok (some r) ∧ g.rep.join r = ok z ∧
        GatherPoint {g with rep := z} ∧ Gathered.read {g with rep := z} ⟨f,e⟩ = ok x ∧
        GatherPoint x ∧ x.read p = ok y) →
      GatherPoint y → MemberVisits rr f e ps y j

theorem memberVisits (word : Usize.max = 2^64-1) {nodes base rr places R f e ps g y}
    (wf : WfHeap nodes base) (cells : base.cells.val.length ≤ 2^55)
    (link : ReadRepsRep nodes base rr places R) (len : ps.val.length ≤ 2^55)
    (new : Gathered.new = ok g) (scan : abstract_member_loop2 rr f e ps g 0#usize = ok y) :
    ∃ i, MemberVisits rr f e ps y i ∧ GatherPoint y ∧
      (∃ a, RepRep nodes base y.rep a) ∧ y.reads.val.length ≤ 2^56 := by
  have first : GatherBound nodes base g 0 := GatherBound.fresh new
  unfold abstract_member_loop2 at scan
  refine QueryCanon.loop_ok_inv
    (fun z : Gathered × Usize => MemberVisits rr f e ps z.1 z.2 ∧
      GatherBound nodes base z.1 (2 * z.2.val) ∧ z.2.val ≤ ps.val.length)
    (fun x => ∃ i, MemberVisits rr f e ps x i ∧ GatherPoint x ∧
      (∃ a, RepRep nodes base x.rep a) ∧ x.reads.val.length ≤ 2^56) ?_
    ⟨.start new (first.point word cells (by decide)),by simpa using first,by simp⟩ scan
  rintro ⟨x,i⟩ ⟨prior,bound,le⟩ out body
  change abstract_member_loop2.body rr f e ps x i = ok out at body
  have edge := body
  dsimp only [abstract_member_loop2.body] at body
  dsimp only at prior bound le
  split at body
  · have lt : i.val < ps.val.length := by scalar_tac
    obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨opt,get,body⟩ := (bind_eq_ok ..).mp body
    cases opt with
    | none => exact (fail_not_ok body).elim
    | some r =>
      obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨u,add,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      obtain ⟨k,eq,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      cases Result.ok_injective (inc.symm.trans eq)
      have next : j.val = i.val + 1 := by simpa using hk
      have lim : 2*j.val ≤ graphLimit := by unfold graphLimit; omega
      split at add
      · cases Result.ok_injective add
        have same : GatherBound nodes base x (2*j.val) :=
          ⟨bound.rep,bound.made,bound.reads.trans (by omega),bound.table.trans (by omega)⟩
        exact ⟨.next prior edge (.inl rfl) (same.point word cells lim),same,by dsimp only; omega⟩
      obtain ⟨z,join,add⟩ := (bind_eq_ok ..).mp add
      obtain ⟨v,read,add⟩ := (bind_eq_ok ..).mp add
      obtain ⟨π,-,rep⟩ := QuerySearch.forall₂_mem_left link.2 (givenMember get)
      have joined := bound.join word wf cells rep join
      have one := joined.read read
      have two := one.read add
      rw [show 2*i.val+1+1 = 2*j.val by omega] at two
      exact ⟨.next prior edge (.inr ⟨p,r,z,v,get,join,joined.point word cells (by omega),read,
        one.point word cells (by omega),add⟩) (two.point word cells lim),two,by dsimp only; omega⟩
  · cases Result.ok_injective body
    exact ⟨i,prior,bound.point word cells (by unfold graphLimit; omega),
      bound.rep,bound.reads.trans (by omega)⟩

end Lemma.Machine.GlobalBytes
