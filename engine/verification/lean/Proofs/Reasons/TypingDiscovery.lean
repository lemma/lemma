module
public import Proofs.Reasons.Discovery
public import Proofs.Plan.BinderRoom
public import Proofs.Reasons.TypingWalk
public import Proofs.Reasons.TypingNoTypeName

@[expose] public section

open Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link

open Classical DiscoveryWrite

/-- The leaves of the first `next` items of the queue, with the flag of each. -/
noncomputable def leafPaths (P : Program) (L : List (TItem × List Nat)) (next : Nat) :
    List (List Nat × Bool) :=
  ((L.take next).filter (fun x => decide (x.1.kids P = []))).map fun x => (x.2, x.1.flag P)

theorem kidItems_eq_nil_iff (P : Program) (x : TItem × List Nat) :
    TItem.kidItems P x = [] ↔ x.1.kids P = [] := by
  unfold TItem.kidItems
  simp

/-- The order of writes is determined by the processed prefix. A node
with children enqueues those children. A leaf transfers its path. -/
noncomputable def typingWrites (P : Program) (processed : List (TItem × List Nat)) :
    List DiscoveryWrite :=
  processed.flatMap fun x => if x.1.kids P = [] then [.found]
    else (TItem.kidItems P x).map fun child => .enqueue child.2.length 0 ⟨x.1.Γ.binders,child.1.Γ.binders.length⟩

theorem typing_counts (P : Program) (xs : List (TItem × List Nat)) :
    pendingCount (typingWrites P xs) = (xs.flatMap (TItem.kidItems P)).length ∧
    failureCount (typingWrites P xs) = (xs.filter fun x => decide (x.1.kids P = [])).length := by
  induction xs with
  | nil => simp [typingWrites,pendingCount,failureCount]
  | cons x xs ih =>
    unfold typingWrites at ih ⊢
    rw [List.flatMap_cons,List.flatMap_cons,List.filter_cons]
    by_cases leaf : x.1.kids P = []
    · have h := (kidItems_eq_nil_iff P x).mpr leaf
      simp only [leaf,decide_true,ite_true,h,List.cons_append,List.nil_append,
        pendingCount,failureCount,List.length_cons,ih.1,ih.2,true_and]
    · have noFailure := failure_enqueue (fun child : TItem × List Nat => child.2.length) (fun _ => 0)
        (fun child => ⟨x.1.Γ.binders,child.1.Γ.binders.length⟩) (TItem.kidItems P x)
      simp only [leaf,decide_false,Bool.false_eq_true,ite_false,List.length_append,
        failure_append,noFailure,pending_enqueue (ops := fun _ => 0) (scope := fun child : TItem × List Nat => ⟨x.1.Γ.binders,child.1.Γ.binders.length⟩),ih.1,ih.2,true_and]
      omega

theorem typing_prefix_counts {P : Program} {root : TItem} {L : List (TItem × List Nat)}
    {next : Nat} (inv : TBInv P root L next) :
    let writes := enqueue 0 :: typingWrites P (L.take next)
    pendingCount writes = L.length ∧ failureCount writes =
      (leafPaths P L next).length := by
  have length := congrArg List.length inv.eq
  obtain ⟨enqueued,total⟩ := typing_counts P (L.take next)
  simp only [List.length_cons] at length
  simp only [pendingCount,failureCount,leafPaths,List.length_map,enqueued,total]
  exact ⟨length.symm,True.intro⟩

theorem typing_depth {P : Program} (counted : P.Counted) (s : DiscoveryStorage) {root : TItem} {L : List (TItem × List Nat)}
    {next : Nat} (valid : TRootOk P root) (inv : TBInv P root L next) {depth ops : Nat} {request : BinderRequest}
    (small : root.a.size < nodeLimit) (mem : enqueue depth ops request ∈ typingWrites P (L.take next)) : depth ≤ root.a.size ∧ ops = 0 ∧ Addressable 64 (request.events s.binders) := by
  obtain ⟨parent,inside,child⟩ := List.mem_flatMap.mp mem
  split at child
  · simp at child
  obtain ⟨item,hit,eq⟩ := List.mem_map.mp child
  have itemIn : item ∈ L := by
    rw [inv.eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨parent,inside,hit⟩)
  have ok := (walkTheory P).ok root L next valid inv item itemIn
  have wf := ((walkTheory P).ok root L next valid inv parent (List.mem_of_mem_take inside)).1
  have size := ok.2.2.2.1
  have len := ok.2.2.1
  have bound : root.a.size < 4294967296 := lt_of_lt_of_le small (min_le_left _ _)
  cases eq
  exact ⟨by omega,rfl,s.binders.scope (count := item.1.Γ.binders.length) counted wf (by unfold nameLimit; omega)⟩

theorem typing_layout64 {P : Program} (counted : P.Counted) {root : TItem} {L : List (TItem × List Nat)}
    {next : Nat} (valid : TRootOk P root) (inv : TBInv P root L next)
    (small : root.a.size < nodeLimit) (s : DiscoveryStorage)
    (word : s.word ≤ 8) (pending : s.entry ≤ 128) (failures : s.failure ≤ 128) :
    Addressable 64 (events s 0 0 (enqueue 0 :: typingWrites P (L.take next))) := by
  have bound : root.a.size < 4294967296 := lt_of_lt_of_le small (min_le_left _ _)
  have fits : ∀ n stride, n ≤ root.a.size → stride ≤ 128 → n * stride < 2 ^ (64 - 1 : Nat) :=
    fun n stride count width => lt_of_le_of_lt (Nat.mul_le_mul (count.trans bound.le) width) (by decide)
  have len : L.length ≤ root.a.size := by
    rcases inv.le.eq_or_lt with eq | more
    · subst next; exact tbinv_length inv
    · exact le_trans (Nat.le_add_right _ _) (tbinv_room inv (List.getElem?_eq_getElem more))
  have count := typing_prefix_counts inv
  apply DiscoveryWrite.layout
  · intro n ops req h
    rcases List.mem_cons.mp h with eq | inside
    · cases eq; simp [Addressable]
    · obtain ⟨hn,rfl,sc⟩ := typing_depth counted s valid inv small inside
      exact ⟨sc,fits _ _ hn (by omega),by simp⟩
  · intro req mem
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq
    obtain ⟨parent,_,child⟩ := List.mem_flatMap.mp inside
    split at child <;> simp at child
  · rw [Nat.zero_add,count.1]
    exact fits _ _ len pending
  · rw [Nat.zero_add,count.2]
    apply fits _ _ _ failures
    unfold leafPaths
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans ((List.length_take_le _ _).trans (inv.le.trans len))

end Lemma.Link
