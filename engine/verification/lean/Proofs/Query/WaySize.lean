module
public import Proofs.Query.WalkDirect

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QueryTable eval.query.ways eval.query.table

theorem try_places_direct (ws : Ways) (of into : IdSet) :
    Post (ws.try_places directIds of into ()) fun r => r.1 = .Ok () := by
  unfold Ways.try_places
  rw [WorldStorage.try_copy_eq,Std.bind_assoc]
  refine post_bind (post_true _) fun met _ => ?_
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  unfold Ways.try_places_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨v,⟨⟩,s,i⟩ _
  unfold Ways.try_places_loop.body
  dsimp only
  split
  · exact post_ok.mpr rfl
  refine post_bind (post_true _) fun k _ => post_bind (post_true _) fun way _ => ?_
  refine post_bind (insert_all_direct v way.own) ?_
  rintro ⟨r,t,⟨⟩⟩ ⟨⟨flag,hr⟩,-⟩
  change r = _ at hr
  subst r
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (insert_all_direct s way.before) ?_
  rintro ⟨r,u,⟨⟩⟩ ⟨⟨changed,hr⟩,-⟩
  change r = _ at hr
  subst r
  simp only [uncurry,bind_ok]
  exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial

theorem try_places_eq (ws : Ways) (of into : IdSet) :
    ws.try_places directIds of into () = (do
      let s ← ws.places of into
      ok (.Ok (),s,())) := by
  have h := try_places_direct ws of into
  unfold Ways.places
  cases eq : ws.try_places directIds of into () with
  | ret a =>
    rw [eq] at h
    obtain ⟨r,t,⟨⟩⟩ := a
    have he := post_ok.mp h
    change r = .Ok () at he
    subst r
    simp [uncurry,plan.types.copied]
  | div => simp
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp

theorem try_insert_all_eq (a b : IdSet) :
    a.try_insert_all directIds b () = (do
      let (f,s) ← a.insert_all b
      ok (.Ok f,s,())) := by
  have h := insert_all_direct a b
  unfold IdSet.insert_all
  cases eq : a.try_insert_all directIds b () with
  | ret z =>
    rw [eq] at h
    obtain ⟨r,t,⟨⟩⟩ := z
    obtain ⟨⟨flag,he⟩,-⟩ := post_ok.mp h
    change r = .Ok flag at he
    subst r
    simp [uncurry,plan.types.copied]
  | div => simp
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp

end Lemma.Size
