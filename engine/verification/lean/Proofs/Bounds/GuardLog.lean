module
public import Proofs.Bounds.GuardStorage
public import Proofs.Veto.ScalarScheduleLog
public import Proofs.Veto.ScalarScheduleSize
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Every recorded guard occurrence spends an active choice row.
Uniqueness of the terminal guard makes these charges disjoint. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Aeneas.Std Lemma.Size Lemma.eval ScalarSchedule

variable {c : Ctx} {es : List Entry} {d : Region c} {n : Nat} {log : List Nat}

theorem Authentic.length_le (law : TotalLaw c es) (auth : Authentic d es n log) :
    log.length ≤ (es.filter fun e => decide (d.active e.place)).length := by
  choose rows unique count valid using auth
  have distinct : (log.dedup.flatMap rows).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun k _ => unique k,(List.nodup_dedup log).imp ?_⟩
    intro k j diff i one two
    obtain ⟨x,g,atX,_,atG,term,use⟩ := (valid k i one).2
    obtain ⟨y,h,atY,_,atH,last,used⟩ := (valid j i two).2
    cases Option.some.inj (atX.symm.trans atY)
    cases use.unique used term last
    exact diff ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atG).1
      law.1.1).mp (atG.trans atH.symm))
  let active := es.zipIdx.filter fun p => decide (d.active p.1.place)
  have sub : log.dedup.flatMap rows ⊆ active.map Prod.snd := by
    intro i mem
    obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,_,get,on,_⟩ := (valid k i hit).2
    rw [List.getElem?_map] at get
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp get
    exact List.mem_map.mpr ⟨(e,i),List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr he,decide_eq_true on⟩,rfl⟩
  have bound := distinct.length_le_of_subset sub
  rw [List.length_flatMap,List.length_map] at bound
  simp only [count,List.sum_map_count_dedup_eq_length] at bound
  have eq : active.map Prod.fst = es.filter fun e => decide (d.active e.place) := by
    rw [← List.zipIdx_map_fst 0 es,List.filter_map]
    rfl
  rw [← eq,List.length_map]
  exact bound

theorem GuardRoom.log_capacity {initial : Nat} {π : Place} {h : heap.Heap} {ms : query.machine.Requireds}
    (room : GuardRoom initial d es π h ms) (law : TotalLaw c es)
    (cost : requiredCost c π ≤ Usize.max / 64) (n : Nat) (log : List Nat)
    (auth : Authentic d es n log) : log.length + 2 ≤ Usize.max := by
  have charge : ∀ l : List Place, l.length ≤ Conditions.traffic l := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      change xs.length + 1 ≤ allowance x + Conditions.traffic xs
      rw [Nat.add_comm xs.length]
      exact Nat.add_le_add (by unfold allowance; omega) ih
  have sub := charge ((es.map Entry.place).filter fun y => decide (d.active y))
  have traffic := room.traffic
  unfold activeTraffic at traffic
  have enough := sub.trans traffic
  rw [List.filter_map,List.length_map] at enough
  have uses := (auth.length_le law).trans enough
  have big : 16 ≤ Usize.max := by scalar_tac
  omega

end Lemma.Ir.Execution.Conditions
