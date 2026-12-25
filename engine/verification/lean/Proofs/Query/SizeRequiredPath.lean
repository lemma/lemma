module
public import Proofs.Query.SizeRequiredChoice

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size

open eval.paths plan.occurrences.Direct.Insts

theorem direct_ascend_writes (heap : eval.heap.Heap) (idx : PathIndex) (i p : Usize) :
    Post (ascend_to_known Lemma_irEvalPathsPathBuffer heap idx i p ()) Writes := by
  unfold ascend_to_known ascend_to_known_loop
  refine post_bind (post_true _) fun _ _ => ?_
  refine post_bind (P := fun r => ∃ j, r.2.2 = .Ok j) ?_ ?_
  · refine post_loop (fun q => ∃ j, q.1 = .Ok j) ⟨_,rfl⟩ ?_
    rintro ⟨r,⟨⟩,above,current⟩ ⟨j,eq⟩
    dsimp only at eq
    subst r
    unfold ascend_to_known_loop.body
    cases j
    case some => exact post_ok.mpr ⟨_,rfl⟩
    refine post_bind (post_true _) fun c _ => ?_
    cases c with
    | PathPush =>
      simp only [Lemma_irEvalPathsPathBuffer.ascend,Std.bind_assoc,uncurry,bind_ok]
      exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr ⟨_,rfl⟩
    | _ => exact post_fail
  · rintro ⟨⟨⟩,above,r⟩ ⟨j,eq⟩
    dsimp only at eq
    subst r
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases j
    · exact post_fail
    · exact post_ok.mpr ⟨_,rfl⟩

theorem direct_path_writes (paths : Paths) (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (p : Usize) :
    Post (paths.read_path Lemma_irEvalPathsPathBuffer ctx heap p ()) Writes := by
  unfold Paths.read_path
  split
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨_,rfl⟩
  refine post_bind (post_true _) fun _ _ => ?_
  split
  case' isTrue =>
    simp only [Lemma_irEvalPathsPathBuffer.remember,Std.bind_assoc,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun ⟨_,_⟩ _ =>
      post_bind (post_true _) fun _ _ => ?_
  all_goals
    refine written (direct_ascend_writes _ _ _ _) ?_
    rintro ⟨k,steps⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    first | unfold Paths.read_path_loop0 | unfold Paths.read_path_loop1
    refine post_bind (P := fun r => r.2.2.2 = .Ok ()) ?_ ?_
    · refine post_loop (fun q => q.2.2.2.2 = .Ok ()) rfl ?_
      rintro ⟨ps,⟨⟩,x,i,r⟩ eq
      dsimp only at eq
      subst r
      first | unfold Paths.read_path_loop0.body | unfold Paths.read_path_loop1.body
      dsimp only
      split
      · simp only [uncurry,bind_ok,↓reduceIte,Lemma_irEvalPathsPathBuffer.remember,Std.bind_assoc]
        exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun ⟨_,_,_⟩ _ =>
          post_bind (post_true _) fun _ _ => post_bind (post_true _) fun ⟨_,_⟩ _ =>
            post_bind (post_true _) fun _ _ => post_ok.mpr rfl
      · exact post_ok.mpr rfl
    · rintro ⟨ps,⟨⟩,x,r⟩ eq
      dsimp only at eq
      subst r
      simp only [uncurry,bind_ok]
      exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨_,rfl⟩

end Lemma.Size
