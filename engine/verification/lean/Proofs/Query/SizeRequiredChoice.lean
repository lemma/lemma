module
public import Proofs.Query.SizeRequiredRead

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size

open eval.query.machine plan.occurrences.Direct.Insts Lemma.Ir.Execution
open Lemma.Link.HeapSpec

open Lemma.Link.WorldEnsure

theorem direct_branch_read (ms : Requireds) (w : eval.query.world.World) (f : Usize)
    (b : ir.program.Branch) (rest : KeySet) :
    Post (ms.try_branch_set Lemma_irEvalQueryMachineRequiredBuffer w f b rest ())
      fun r => OnStop r.1 False ∧ r.2.2.1 = w := by
  unfold Requireds.try_branch_set
  refine post_bind (direct_get_read _ _ _) ?_
  rintro ⟨r,t,⟨⟩⟩ h
  cases r
  case Err =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt]
    exact post_ok.mpr ⟨h,rfl⟩
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine post_bind (direct_get_read _ _ _) ?_
  rintro ⟨r,u,⟨⟩⟩ h1
  cases r
  case Err =>
    simp only [uncurry,bind_ok,from_halt]
    exact post_ok.mpr ⟨h1,rfl⟩
  simp only [uncurry,bind_ok]
  refine post_bind (direct_key_inter_writes _ _) ?_
  rintro ⟨res,⟨⟩⟩ ⟨a,eq⟩
  dsimp only at eq
  subst res
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
  refine post_bind (direct_key_union_writes _ _) ?_
  rintro ⟨res,⟨⟩⟩ ⟨a,eq⟩
  dsimp only at eq
  subst res
  simp only [uncurry,bind_ok]
  exact post_ok.mpr ⟨trivial,rfl⟩

theorem direct_choose_loop (f : Usize) (bs : Slice ir.program.Branch) (ms : Requireds) (a : KeySet) (j : Usize) :
    Post (branchLoop Lemma_irEvalQueryMachineRequiredBuffer ms w f bs () a none j)
      fun r => OnStop r.1 False ∧ r.2.2.1 = w := by
  by_cases lt : j < Slice.len bs
  case neg => rw [branchLoop_end lt]; exact post_ok.mpr ⟨trivial,rfl⟩
  have inside : j.val < bs.val.length := lt
  obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : k.val = j.val + 1 := by simpa using kv
  rw [branchLoop_step lt (List.getElem?_eq_getElem inside) inc]
  refine post_bind (direct_branch_read _ _ _ _ _) ?_
  rintro ⟨r,t,u,⟨⟩⟩ ⟨h,eq⟩
  dsimp only at eq
  subst u
  cases r
  case Err => exact post_ok.mpr ⟨h,rfl⟩
  case Ok b => exact direct_choose_loop f bs t b k
termination_by bs.val.length - j.val
decreasing_by omega

theorem direct_choose_read (ms : Requireds) (w : eval.query.world.World) (f d : Usize) (bs : Slice ir.program.Branch) :
    Post (ms.try_choose_set Lemma_irEvalQueryMachineRequiredBuffer w f d bs ())
      fun r => OnStop r.1 False ∧ r.2.2.1 = w := by
  unfold Requireds.try_choose_set
  refine post_bind (direct_get_read _ _ _) ?_
  rintro ⟨r,t,⟨⟩⟩ h
  cases r
  case Err =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt]
    exact post_ok.mpr ⟨h,rfl⟩
  case Ok a =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    exact direct_choose_loop f bs t a 0#usize

end Lemma.Size
