module
public import Proofs.Machine.BytesChild
public import Proofs.Query.RoomLedgerOrdinary
public import Proofs.Query.RoomCountCloseMeets
public import Proofs.Room.U5SiteEdges

/-! Storage along the actual writes of close. Every work push grows
the total number of ids retained across contexts by one. A pop leaves
that total unchanged. It therefore pays for the work allocation even
when the returned work list is empty. -/

@[expose] public section

open Lemma.Link.HeapSpec
open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.QueryClose Lemma.Link.QueryTop Lemma.Link.QueryWorld
open Lemma.eval.query.machine Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

variable {m n : Machine}

structure Progress (m n : Machine) : Prop where
  nodes : Inserts m.nodes n.nodes
  classes : Inserts m.classes n.classes
  edges : Inserts m.edge_index n.edge_index
  contexts : m.out.contexts.val.length ≤ n.out.contexts.val.length
  places : m.out.places.val.length ≤ n.out.places.val.length
  triples : m.out.edges.val.length ≤ n.out.edges.val.length
  givens : m.out.givens.val.length ≤ n.out.givens.val.length
  count : rcount m ≤ rcount n
  work : m.work.val.length ≤ rcount m → n.work.val.length ≤ rcount n

theorem meetCount {node c : Usize} {s t : IdSet} {b work}
    (slot : m.out.places.val[node.val]? = some s) (insert : s.insert c = ok (b,t))
    (push : (if b then m.work.push (node,c) else ok m.work) = ok work) :
    Progress m {m with work, out := {m.out with places := m.out.places.set node t}} := by
  let n : Machine := {m with work, out := {m.out with places := m.out.places.set node t}}
  suffices rcount m ≤ rcount n ∧ (m.work.val.length ≤ rcount m → work.val.length ≤ rcount n) from
    ⟨.refl,.refl,.refl,le_rfl,by simp [alloc.vec.Vec.set_val_eq],le_rfl,le_rfl,this.1,this.2⟩
  unfold n
  unfold IdSet.insert at insert
  obtain ⟨⟨added,kt⟩,_,result⟩ := (bind_eq_ok ..).mp insert
  cases added with
  | true =>
    obtain ⟨items,call,result⟩ := (bind_eq_ok ..).mp result
    cases Result.ok_injective result
    have grow := Replay.vec_push_ok_val call
    have pushed := Replay.vec_push_ok_val (show m.work.push (node,c) = ok work from push)
    have count := RoomUnit.sum_set_succ (fun x : IdSet => x.items.val.length)
      _ _ _ (⟨items,kt⟩ : IdSet) slot (by simp [grow])
    simp only [rcount,alloc.vec.Vec.set_val_eq,count,pushed,List.length_append,List.length_singleton]
    omega
  | false =>
    cases Result.ok_injective result
    cases Result.ok_injective (show ok m.work = ok work from push)
    have same : ((m.out.places.val.set node.val {s with index := kt}).map
        fun x => x.items.val.length) = m.out.places.val.map (fun x => x.items.val.length) := by
      rw [List.map_set]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_set]
      split
      · rename_i eq
        subst i
        rw [List.getElem?_map,slot]
        simp [(List.getElem?_eq_some_iff.mp slot).1]
      · rfl
    simp [rcount,alloc.vec.Vec.set_val_eq,same]

theorem progress (path : Writes m n) : Progress m n := by
  induction path with
  | refl => exact ⟨.refl,.refl,.refl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,id⟩
  | trans _ _ a b =>
    exact ⟨a.nodes.trans b.nodes,a.classes.trans b.classes,a.edges.trans b.edges,
      a.contexts.trans b.contexts,a.places.trans b.places,a.triples.trans b.triples,
      a.givens.trans b.givens,a.count.trans b.count,b.work ∘ a.work⟩
  | pop split _ =>
    exact ⟨.refl,.refl,.refl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
      fun h => by rw [split,List.length_append] at h; exact (Nat.le_add_right ..).trans h⟩
  | meet slot insert push => exact meetCount slot insert push
  | contexts call =>
    exact ⟨.refl,.refl,.refl,by simp [Replay.vec_push_ok_val call],le_rfl,le_rfl,le_rfl,le_rfl,id⟩
  | places new call =>
    obtain ⟨s,eq,rep⟩ := spec_imp_exists QueryTable.idSet_new_spec
    cases Result.ok_injective (eq.symm.trans new)
    have empty := QueryTable.idSetRep_length rep
    exact ⟨.refl,.refl,.refl,le_rfl,by simp [Replay.vec_push_ok_val call],le_rfl,le_rfl,
      by simp [rcount,Replay.vec_push_ok_val call,empty],
      by simp [rcount,Replay.vec_push_ok_val call,empty]⟩
  | node call => exact ⟨.step .refl call,.refl,.refl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,id⟩
  | classRoot call => exact ⟨.refl,.step .refl call,.refl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,id⟩
  | edge call eq =>
    exact ⟨.refl,.refl,.step .refl call,le_rfl,le_rfl,by simp only [eq]; split <;> simp,le_rfl,le_rfl,id⟩
  | given call =>
    exact ⟨.refl,.refl,.refl,le_rfl,le_rfl,le_rfl,by simp [Replay.vec_push_ok_val call],le_rfl,id⟩

def MemberStarts (m : Machine) : Prop :=
  ∀ s ∈ m.out.places.val, Built s ∧ ∃ xs, IdSetRep s xs

theorem memberSize {s : IdSet} (mem : s ∈ m.out.places.val) :
    s.items.val.length ≤ rcount m :=
  List.le_sum_of_mem (List.mem_map_of_mem mem)

theorem memberStarts (word : Usize.max = 2^64-1) (path : Writes m n) (start : MemberStarts m)
    (cap : rcount n ≤ 2^55) : MemberStarts n := by
  induction path with
  | trans _ right a b => exact b (a start ((progress right).count.trans cap)) cap
  | @places m s pl new call =>
    intro x mem
    rw [Replay.vec_push_ok_val call] at mem
    rcases List.mem_append.mp mem with old | hit
    · exact start _ old
    cases List.mem_singleton.mp hit
    obtain ⟨u,eq,rep⟩ := spec_imp_exists QueryTable.idSet_new_spec
    cases Result.ok_injective (eq.symm.trans new)
    exact ⟨builtNew new,[],rep⟩
  | @meet m node c s t b work slot insert push =>
    obtain ⟨built,xs,rep⟩ := start _ (List.mem_of_getElem? slot)
    have small := (memberSize (m := m) (List.mem_of_getElem? slot)).trans
      ((meetCount slot insert push).count.trans cap)
    rw [QueryTable.idSetRep_length rep] at small
    obtain ⟨r,eq,_,after⟩ := spec_imp_exists (QueryTable.idSet_insert_spec rep c (by omega))
    cases Result.ok_injective (eq.symm.trans insert)
    intro x mem
    rw [alloc.vec.Vec.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact start _ old
    exact ⟨built.more (single insert),_,after⟩
  | _ => exact start

/-- Counts of the returned closure used to pay for all smaller prefixes. -/
structure CloseLimits (cl : Closed) : Prop where
  nodes : cl.contexts.val.length ≤ 2^61 / 48
  edges : cl.edges.val.length ≤ 2^56
  givens : cl.givens.val.length ≤ 2^55
  total : (cl.places.val.map fun s => s.items.val.length).sum ≤ 2^55

structure MachineStorage (first : KeyTable) (high : Nat) (m : Machine) : Prop where
  nodes : IndexHistory first m.nodes
  classes : IndexHistory first m.classes
  edgeIndex : IndexHistory first m.edge_index
  contexts : GraphRoom m.out.contexts.val.length bContext
  places : GraphRoom m.out.places.val.length bIdSet
  members : ∀ s ∈ m.out.places.val, Retained s
  edges : GraphRoom m.out.edges.val.length bEdge
  givens : GraphRoom m.out.givens.val.length bGivenAt
  work : m.work.val.length ≤ high
  retained : GraphRoom high pairBytes

/-- Each cut between writes includes the allocation retained across all
previous pops. The same high water applies before and after each resize. -/
structure LoopStorage (first : KeyTable) (initial last : Machine) : Prop where
  fresh : KeyTable.new = ok first
  path : Writes initial last
  high : rcount last ≤ 2^55
  finish : MachineStorage first (rcount last) last
  during : ∀ x, Writes initial x → Writes x last → MachineStorage first (rcount last) x

theorem loopStorage {first vals h ps a} (word : Usize.max = 2^64-1)
    (fresh : KeyTable.new = ok first) (nodes : m.nodes = first) (classes : m.classes = first)
    (edgeIndex : m.edge_index = first) (empty : m.work.val = []) (start : MemberStarts m)
    (path : Writes m n) (rep : MachRep vals h ps n a) (limit : CloseLimits n.out) :
    LoopStorage first m n := by
  have total : rcount n ≤ 2^55 := limit.total
  have all (x) (pre : Writes m x) (post : Writes x n) : MachineStorage first (rcount n) x := by
    have old := progress pre
    have later := progress post
    have small := later.count.trans total
    have ns := limit.nodes
    have edges := limit.edges
    have cs := later.contexts.trans ns
    have pl := later.places
    rw [rep.out.placesLen,← rep.out.nodes] at pl
    have hs := memberStarts word pre start small
    have ln : a.nodes ≤ graphLimit := by rw [← rep.out.nodes]; exact ns.trans (by decide)
    refine ⟨indexHistory word fresh (nodes ▸ old.nodes)
        (later.nodes.length.trans ((RoomCount.nodes_entries_le rep).trans ln)),
      indexHistory word fresh (classes ▸ old.classes)
        (later.classes.length.trans ((RoomCount.classes_entries_le rep).trans ln)),
      indexHistory word fresh (edgeIndex ▸ old.edges)
        (later.edges.length.trans ((RoomCount.edge_index_entries_le rep).trans (edges.trans (by decide)))),
      graphRoomWide (by unfold VecFits bContext isizeMax; omega) (by decide),
      graphRoomWide (by unfold VecFits bIdSet isizeMax; omega) (by decide),?_,
      graphRoom (graphFit (later.triples.trans (edges.trans (by decide))) (by decide)) (by decide),
      wideRoomOf (later.givens.trans limit.givens) (by decide),
      (old.work (by simp [empty])).trans later.count,wideRoomOf total (by decide)⟩
    intro s mem
    obtain ⟨⟨t,new,ins⟩,xs,set⟩ := hs s mem
    have len := (memberSize (m := x) mem).trans small
    rw [QueryTable.idSetRep_length set] at len
    exact ⟨setSpace set (len.trans (by decide)),t,new,indexHistory word new ins
      ((QueryTable.idSetRep_entries set).trans (len.trans (by decide)))⟩
  exact ⟨fresh,path,total,all n path .refl,all⟩

theorem turnWrites {keep W h node id result calls}
    (turn : VisitTurn m W h node id result calls keep) : Writes m result.1 := by
  obtain ⟨p,r,V,hv,N,h1,P,X,hx,_,_,_,_,given,_,_,scan,branch⟩ := turn
  have before := given.1.trans scan.writes
  split at branch
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,global,_⟩ := branch
    exact before.trans global.writes
  · rw [branch.2]
    exact before

theorem prefixWrites {keep W h X hx calls}
    (path : ClosePrefix keep W h m X hx n calls) : Writes m n := by
  induction path with
  | start => exact .refl
  | next _ _ _ _ resize pop _ turn ih =>
    exact (ih.trans (.pop pop resize)).trans (turnWrites turn)

abbrev emptyMachine (kind : Closure) (first : KeyTable) : Machine :=
  { out := { closure := kind, contexts := alloc.vec.Vec.new _, places := alloc.vec.Vec.new _,
             edges := alloc.vec.Vec.new _, givens := alloc.vec.Vec.new _ },
    nodes := first, classes := first, edge_index := first, work := alloc.vec.Vec.new _ }

theorem launchWrites {keep W h raw k V hv} (launch : CloseLoopEntry W h raw k V hv m keep) :
    ∃ first, KeyTable.new = ok first ∧ Writes (emptyMachine k first) m := by
  obtain ⟨cs,ids,pl,kt,b,W1,h1,push,new,init,key,_,_,_,route⟩ := launch
  have start := (Writes.contexts (m := emptyMachine k kt) push).trans (.places new init)
  refine ⟨kt,key,?_⟩
  dsimp only at route
  split at route
  · exact start.trans route.2.1
  · rw [route.1]
    exact start

end Lemma.Machine.GlobalBytes
