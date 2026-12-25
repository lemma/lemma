module
public import Proofs.Query.SizeRequiredKeys
public import Proofs.Query.RequiredFoldStep
public import Proofs.Query.RequiredBranchLoop

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size

open eval.query.machine plan.occurrences.Direct.Insts Lemma.Ir.Execution
open Lemma.Link.HeapSpec

variable {w : eval.query.world.World} {qs : Slice eval.outcome.Place}

theorem direct_fold_read (inter : Bool) (ms : Requireds) (a : KeySet) (j : Usize) :
    Post (keyFold inter Lemma_irEvalQueryMachineRequiredBuffer ms w qs () a none j)
      fun r => OnStop r.1 False := by
  by_cases lt : j < Slice.len qs
  case neg => rw [keyFold_end lt]; exact post_ok.mpr trivial
  have inside : j.val < qs.val.length := lt
  obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : k.val = j.val + 1 := by simpa using kv
  rw [keyFold_step lt (List.getElem?_eq_getElem inside) inc]
  refine post_bind (direct_get_read _ _ _) ?_
  rintro ⟨r,t,⟨⟩⟩ h
  cases r
  case Err => exact post_ok.mpr h
  case Ok b =>
  have merge : Post (keyMerge inter directIds a b ()) Writes := by
    cases inter
    · exact direct_key_union_writes _ _
    · exact direct_key_inter_writes _ _
  refine post_bind merge ?_
  rintro ⟨result,⟨⟩⟩ ⟨out,eq⟩
  dsimp only at eq
  subst result
  exact direct_fold_read inter t out k
termination_by qs.val.length - j.val
decreasing_by omega

theorem direct_inter_read (ms : Requireds) (w : eval.query.world.World) (qs : Slice eval.outcome.Place) :
    Post (ms.try_inter_of Lemma_irEvalQueryMachineRequiredBuffer w qs ())
      fun r => OnStop r.1 False ∧ r.2.2.1 = w := by
  unfold Requireds.try_inter_of
  refine post_bind (direct_fold_read (w := w) (qs := qs) true ms .All 0#usize) ?_
  rintro ⟨r,t,⟨⟩⟩ h
  exact post_ok.mpr ⟨h,rfl⟩

theorem direct_union_read (ms : Requireds) (w : eval.query.world.World) (qs : Slice eval.outcome.Place) :
    Post (ms.try_union_of Lemma_irEvalQueryMachineRequiredBuffer w qs ())
      fun r => OnStop r.1 False ∧ r.2.2.1 = w := by
  unfold Requireds.try_union_of
  refine post_bind direct_none_writes ?_
  rintro ⟨result,⟨⟩⟩ ⟨a,eq⟩
  dsimp only at eq
  subst result
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (direct_fold_read (w := w) (qs := qs) false ms a 0#usize) ?_
  rintro ⟨r,t,⟨⟩⟩ h
  exact post_ok.mpr ⟨h,rfl⟩

theorem direct_lacking_read (ms : Requireds) (w : eval.query.world.World) (qs : Slice eval.outcome.Place) :
    Post (ms.try_lacking Lemma_irEvalQueryMachineRequiredBuffer w qs ())
      fun r => OnStop r.1 False ∧ r.2.2.1 = w ∧ OnOk r.1 (fun v => v.val.length ≤ qs.val.length) := by
  unfold Requireds.try_lacking Requireds.try_lacking_loop
  refine post_bind (P := fun r => OnStop r.1 False ∧ OnOk r.1 (fun v => v.val.length ≤ qs.val.length)) ?_ ?_
  · refine post_loop (fun x => x.2.2.1.val.length ≤ x.2.2.2.val ∧ x.2.2.2.val ≤ qs.val.length) ⟨Nat.zero_le _,Nat.zero_le _⟩ ?_
    rintro ⟨u,⟨⟩,out,j⟩ ⟨size,le⟩
    dsimp only at size le
    unfold Requireds.try_lacking_loop.body
    dsimp only
    split
    · rename_i hin
      have inside : j.val < qs.val.length := hin
      refine post_bind (post_true _) fun _ _ => post_bind (direct_get_read _ _ _) ?_
      rintro ⟨r,_,⟨⟩⟩ h
      cases r
      case Ok =>
        refine post_bind (post_spec (Usize.add_spec (by scalar_tac))) fun k inc => post_ok.mpr ?_
        dsimp only
        scalar_tac
      case Err e =>
      cases e
      case Stop => exact post_ok.mpr ⟨h,trivial⟩
      case Need =>
      simp only [uncurry,Lemma_irPlanTypingSlot.store,Std.bind_assoc,eval.query.astep.lists.allocated,
        bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v hv =>
        post_bind (post_spec (Usize.add_spec (by scalar_tac))) fun k inc => post_ok.mpr ?_
      dsimp only
      rw [hv,List.length_append,List.length_singleton]
      scalar_tac
    · exact post_ok.mpr ⟨trivial,size.trans le⟩
  · rintro ⟨r,t,⟨⟩⟩ h
    exact post_ok.mpr ⟨h.1,rfl,h.2⟩

end Lemma.Size
