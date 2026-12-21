module
public import Proofs.Reasons.Discovery
public import Proofs.Plan.BinderRoom
public import Proofs.Reasons.RankingFound

@[expose] public section

open Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link

open DiscoveryWrite

/-- Each real child obtains a path and queue slot. Only after inspecting
the appended suffix can the parent transfer its own path to a failure. -/
noncomputable def rankingWrites (P : Program) (A : Annotations) (processed : List RPos) :
    List DiscoveryWrite :=
  processed.flatMap fun x => ((rkKidList P x).map fun child => .enqueue (x.path.length + 1) child.ops.length ⟨x.Γ.binders,child.Γ.binders.length⟩) ++
    (rkFound P A x).toList.map fun _ => .found

theorem ranking_counts (P : Program) (A : Annotations) (xs : List RPos) :
    pendingCount (rankingWrites P A xs) = (xs.flatMap (rkKidList P)).length ∧
    failureCount (rankingWrites P A xs) = (xs.filterMap (rkFound P A)).length := by
  induction xs with
  | nil => simp [rankingWrites,pendingCount,failureCount]
  | cons x xs ih =>
    have queued := pending_enqueue (fun _ : RPos => x.path.length + 1) (fun child => child.ops.length) (fun child => ⟨x.Γ.binders,child.Γ.binders.length⟩) (rkKidList P x) []
    simp only [List.append_nil,pendingCount,Nat.add_zero] at queued
    have noFailure := failure_enqueue (fun _ : RPos => x.path.length + 1) (fun child => child.ops.length)
      (fun child => ⟨x.Γ.binders,child.Γ.binders.length⟩) (rkKidList P x)
    simp only [rankingWrites] at ih ⊢
    cases h : rkFound P A x <;>
      simp only [List.flatMap_cons,List.filterMap_cons,h,Option.toList_none,Option.toList_some,
        List.map_nil,List.map_cons,pending_append,queued,pendingCount,failure_append,noFailure,failureCount,
        List.length_cons,List.length_append,ih.1,ih.2] <;> omega

theorem ranking_prefix_counts (A : Annotations) {P : Program} {root : RPos} {L : List RPos}
    {next : Nat} (inv : RBInv P root L next) :
    let writes := enqueue 0 :: rankingWrites P A (L.take next)
    pendingCount writes = L.length ∧ failureCount writes =
      ((L.take next).filterMap (rkFound P A)).length := by
  have length := congrArg List.length inv.eq
  obtain ⟨enqueued,total⟩ := ranking_counts P A (L.take next)
  simp only [List.length_cons] at length
  simp only [pendingCount,failureCount,enqueued,total]
  exact ⟨length.symm,True.intro⟩

theorem ranking_layout64 (A : Annotations) {P : Program} {root : RPos} {L : List RPos}
    {next : Nat} (inv : RBInv P root L next) (small : root.t.size < nodeLimit)
    (counted : P.Counted) (valid : RItemOk P root) (within : root.Within root.t.size)
    (s : DiscoveryStorage) (word : s.word ≤ 8) (pending : s.entry ≤ 128) (failures : s.failure ≤ 128) :
    Addressable 64 (events s 0 0 (enqueue 0 :: rankingWrites P A (L.take next))) := by
  have bound : root.t.size < 4294967296 := lt_of_lt_of_le small (min_le_left _ _)
  have fits : ∀ n stride, n ≤ root.t.size → stride ≤ 128 → n * stride < 2 ^ (64 - 1 : Nat) :=
    fun n stride count width => lt_of_le_of_lt (Nat.mul_le_mul (count.trans bound.le) width) (by decide)
  have len : L.length ≤ root.t.size := by
    rcases inv.le.eq_or_lt with eq | more
    · subst next; exact rbinv_length inv
    · exact le_trans (Nat.le_add_right _ _) (rbinv_room inv (List.getElem?_eq_getElem more))
  have count := ranking_prefix_counts A inv
  apply DiscoveryWrite.layout
  · intro n ops req mem
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq; simp [Addressable]
    obtain ⟨x,hx,step⟩ := List.mem_flatMap.mp inside
    rcases List.mem_append.mp step with child | failure
    · obtain ⟨kid,hk,eq⟩ := List.mem_map.mp child
      cases eq
      have parent := (RReach.within valid within (rbinv_sound inv x (List.mem_of_mem_take hx))).2.2
      have member : kid ∈ L := by
        rw [inv.eq]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
      obtain ⟨nested,operators,_⟩ := RReach.within valid within (rbinv_sound inv kid member)
      have wf := (RReach.ok valid (rbinv_sound inv x (List.mem_of_mem_take hx))).1.1
      have := Lemma.Ir.Typing.Ann.size_pos x.t
      exact ⟨s.binders.scope (count := kid.Γ.binders.length) counted wf (by unfold nameLimit; omega),fits _ _ (by omega) (by omega),fits _ _ (by omega) (by omega)⟩
    · simp at failure
  · intro req mem
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq
    obtain ⟨x,_,step⟩ := List.mem_flatMap.mp inside
    simp at step
  · rw [Nat.zero_add,count.1]
    exact fits _ _ len pending
  · rw [Nat.zero_add,count.2]
    exact fits _ _ ((List.length_filterMap_le _ _).trans
      ((List.length_take_le _ _).trans (inv.le.trans len))) failures

end Lemma.Link
