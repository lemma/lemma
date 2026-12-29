module
public import Proofs.Query.SizeJoin
public import Proofs.Query.SizeWide
public import Proofs.Query.RequiredState

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size

open eval.query.machine plan.occurrences.Direct.Insts

theorem direct_key_writes (a : KeySet) : Post (a.try_copy directIds ()) Writes := by
  cases a with
  | All => exact post_ok.mpr ⟨_,rfl⟩
  | Keys s =>
    unfold KeySet.try_copy
    refine written (direct_copy_writes s) fun _ => ?_
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,post_ok,Writes]

theorem direct_none_writes : Post (KeySet.try_none directIds ()) Writes := by
  simp only [KeySet.try_none,direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨_,rfl⟩

theorem direct_meet_writes (x y : eval.query.table.IdSet) :
    Post (try_meet directIds x y ()) Writes := by
  simp only [try_meet,direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun s _ => ?_
  unfold try_meet_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩,t,i⟩ _
  simp only [try_meet_loop.body,direct_insert_id,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  exact ⟨_,rfl⟩

theorem direct_key_union_writes (a b : KeySet) : Post (KeySet.try_union directIds a b ()) Writes := by
  cases a with
  | All => exact post_ok.mpr ⟨_,rfl⟩
  | Keys x =>
    cases b with
    | All => exact post_ok.mpr ⟨_,rfl⟩
    | Keys y =>
      unfold KeySet.try_union
      refine post_bind (post_true _) fun empty _ => ?_
      cases empty
      · refine post_bind (direct_insert_writes x y) ?_
        rintro ⟨r,s,⟨⟩⟩ ⟨flag,eq⟩
        change r = _ at eq
        subst r
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,post_ok,Writes]
      · exact post_ok.mpr ⟨_,rfl⟩

theorem direct_key_inter_writes (a b : KeySet) : Post (KeySet.try_inter directIds a b ()) Writes := by
  cases a with
  | All => exact direct_key_writes b
  | Keys x =>
    cases b with
    | All => exact direct_key_writes (.Keys x)
    | Keys y =>
      unfold KeySet.try_inter
      refine written (direct_meet_writes x y) fun _ => ?_
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,post_ok,Writes]

theorem direct_hold_writes (ms : Requireds) (i : Usize) :
    Post (ms.try_hold (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) i ())
      fun r => r.1 = .Ok () := by
  unfold Requireds.try_hold Requireds.try_hold_loop
  refine post_bind (P := fun r => r.1 = .Ok ()) ?_ ?_
  · refine post_loop (fun _ => True) trivial ?_
    rintro ⟨s,⟨⟩⟩ _
    simp only [Requireds.try_hold_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    split
    · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
        post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
          post_bind (post_true _) fun _ _ => post_ok.mpr trivial
    · exact post_ok.mpr rfl
  · rintro ⟨r,_,_,_,_,_,_,_,_,⟨⟩⟩ h
    exact post_ok.mpr h

theorem direct_get_read (ms : Requireds) (w : eval.query.world.World) (q : eval.outcome.Place) :
    Post (ms.try_get directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w q ())
      fun r => OnStop r.1 False := by
  unfold Requireds.try_get
  refine post_bind (post_true _) fun o _ => ?_
  cases o with
  | none =>
    exact post_ok.mpr (stopOf_need.mpr trivial)
  | some i =>
  refine post_bind (direct_hold_writes ms i) ?_
  rintro ⟨r,s,⟨⟩⟩ h
  change r = _ at h
  subst r
  simp only [uncurry]
  refine post_bind (post_true _) fun _ _ => ?_
  split
  · refine post_bind (post_true _) fun a _ => written (direct_key_writes a) fun _ => ?_
    exact post_ok.mpr trivial
  refine post_bind (post_true _) fun _ _ => ?_
  split
  · refine post_bind (post_true _) fun _ _ => ?_
    split
    · refine post_bind (post_true _) fun ⟨_,_⟩ _ => post_bind (post_true _) fun a _ =>
        written (direct_key_writes a) fun _ => ?_
      exact post_ok.mpr trivial
    · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
        post_bind (post_true _) fun _ _ => post_fail
  · exact post_ok.mpr (stopOf_need.mpr trivial)

/-- Looking up a set allocates neither a place nor a frame. -/
theorem get_read (ms : Requireds) (w : eval.query.world.World) (q : eval.outcome.Place) :
    Post (Link.RequiredLoop.directLookup ms w q) fun r => OnStop r.1 False ∧ r.2.2 = w := by
  unfold Link.RequiredLoop.directLookup
  refine post_bind (direct_get_read ms w q) ?_
  rintro ⟨r,s,⟨⟩⟩ h
  exact post_ok.mpr ⟨h,rfl⟩

end Lemma.Size
