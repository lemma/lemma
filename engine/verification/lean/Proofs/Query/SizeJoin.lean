module

public import Proofs.Query.SizeWorld
public import Proofs.Query.SizeStep

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size
open eval.query.table

/-- A direct table write has no storage refusal branch. -/
def Writes {α β : Type} (r : core.result.Result α eval.storage.Stop × β) : Prop :=
  ∃ x, r.1 = .Ok x

theorem direct_insert_writes (a b : IdSet) :
    Post (IdSet.try_insert_all directIds a b ()) Writes := by
  unfold IdSet.try_insert_all IdSet.try_insert_all_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨s,⟨⟩,added,i⟩ _
  simp only [IdSet.try_insert_all_loop.body,direct_insert_id,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  exact ⟨_,rfl⟩

theorem direct_copy_writes (a : IdSet) : Post (IdSet.try_copy directIds a ()) Writes := by
  simp only [IdSet.try_copy,direct_sized_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun t _ => ?_
  refine post_bind (direct_insert_writes t a) ?_
  rintro ⟨r,s,⟨⟩⟩ ⟨x,h⟩
  change r = _ at h
  subst r
  simp [uncurry,post_ok,Writes]

theorem direct_union_writes (a b : IdSet) : Post (IdSet.try_union directIds a b ()) Writes := by
  unfold IdSet.try_union
  refine post_bind (direct_copy_writes a) ?_
  rintro ⟨r,⟨⟩⟩ ⟨t,h⟩
  change r = _ at h
  subst r
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine post_bind (direct_insert_writes t b) ?_
  rintro ⟨r,s,⟨⟩⟩ ⟨x,h⟩
  change r = _ at h
  subst r
  simp [uncurry,post_ok,Writes]

theorem written {α β : Type} {x : Result (core.result.Result α eval.storage.Stop × Unit)}
    {k : core.result.Result α eval.storage.Stop × Unit → Result β} {Q : β → Prop}
    (ok : Post x Writes) (rest : ∀ a, Post (k (.Ok a,())) Q) : Post (Std.bind x k) Q := by
  refine post_bind ok ?_
  rintro ⟨r,⟨⟩⟩ ⟨a,h⟩
  change r = _ at h
  subst r
  exact rest a

theorem direct_top_writes (p : Parts) : Post (Parts.at_top directIds p ()) Writes := by
  simp only [Parts.at_top,direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun _ _ => ?_
  refine written (direct_copy_writes _) fun _ => ?_
  simp only [uncurry,bind_ok]
  refine written (direct_copy_writes _) fun _ => ?_
  simp [uncurry,post_ok,Writes]

theorem direct_parts_writes (p q : Parts) (t : Bool) :
    Post (Parts.join directIds p q t ()) Writes := by
  cases t <;> simp only [Parts.join,direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte]
  case' false =>
    refine written (direct_union_writes _ _) fun _ => ?_
    simp only [uncurry,bind_ok]
  case' true => refine post_bind (post_true _) fun _ _ => ?_
  all_goals
    refine written (direct_union_writes _ _) fun _ => ?_
    simp only [uncurry,bind_ok]
    refine written (direct_union_writes _ _) fun _ => ?_
    simp [uncurry,post_ok,Writes]

theorem direct_join_writes (p q : Rep) : Post (Rep.try_join directIds p q ()) Writes := by
  cases p <;> cases q <;> simp only [Rep.try_join.eq_def,direct_empty_parts,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  all_goals
    repeat' first
      | refine written (direct_parts_writes _ _ _) fun _ => ?_
      | refine written (direct_top_writes _) fun _ => ?_
      | simp [uncurry,post_ok,Writes]
      | split
      | refine post_bind (post_true _) fun _ _ => ?_
end Lemma.Size
