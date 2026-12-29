module
public import Proofs.Query.WalkRowPlace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p : outcome.Place} {ρ : Place}

theorem rule_growth (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p ρ)
    {out : eval.query.world.World} {i : Usize} (call : W.rule_id p = ok (.Ok i,out)) :
    out.finished.val.length ≤ ps.length + 1 := by
  obtain ⟨⟨r,w1⟩,run,ps1,n,⟨few,-⟩,_,len,current,_⟩ :=
    spec_imp_exists (WorldId.world_id_growth inv hp)
  rw [rule_eq,run,bind_ok] at call
  cases r
  · cases ok_injective call
    rw [current.finishedLen,len]
    omega
  · cases ok_injective call

theorem recall_growth (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p ρ)
    {out : eval.query.world.World} {r : eval.query.table.Record}
    (call : Lemma.Link.WorldStorage.directRecall W p = ok (.Ok r,out)) : out.finished.val.length ≤ ps.length + 1 := by
  rw [recall_eq] at call
  obtain ⟨⟨decision,t⟩,rule,rest⟩ := (bind_eq_ok ..).mp call
  cases decision <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok,from_halt] at rest
  · obtain ⟨b,_,check⟩ := (bind_eq_ok ..).mp rest
    cases b
    · cases ok_injective check
    obtain ⟨src,_,copy⟩ := (bind_eq_ok ..).mp check
    obtain ⟨_,_,copy⟩ := (bind_eq_ok ..).mp copy
    obtain ⟨dst,_,last⟩ := (bind_eq_ok ..).mp copy
    cases ok_injective last
    exact rule_growth inv hp rule
  · cases ok_injective rest

end Lemma.Ir.Execution
