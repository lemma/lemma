module
public import Proofs.Query.SizeListRows
public import Proofs.Query.SizeJoin

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link.QueryTable Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

/-- Neither the representative union nor the following read scan can
    encounter a refusal on the direct host. -/
theorem direct_merge (g : Gathered) (r : AResult) :
    Gathered.try_join directIds (Lemma_irPlanTypingSlot eval.outcome.Place) g r () = (do
      let g1 ← directMerge g r
      ok (.Ok (),g1,())) := by
  have work := Lemma.Size.direct_join_writes g.rep r.rep
  unfold directMerge Gathered.try_join
  unfold Lemma.Link.QueryTable.directIds at *
  generalize eval.query.table.Rep.try_join _ g.rep r.rep () = x at *
  cases x with
  | ret a =>
    obtain ⟨rep,eq⟩ := post_ok.mp work
    rcases a with ⟨res,⟨⟩⟩
    change res = _ at eq
    subst res
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw [Lemma.Size.direct_body_reads]
    simp only [Std.bind_assoc,uncurry,bind_ok,plan.types.copied]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

end Lemma.Link.QueryLists
