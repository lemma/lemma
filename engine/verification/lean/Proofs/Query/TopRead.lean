module
public import Proofs.Query.WorldRecall
public import Proofs.Query.DependencyProjection

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure
open Lemma.Ir HeapSpec QueryTable eval.query.table eval.query.world plan.occurrences.Direct.Insts
variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
  {R E : Place → ARec} {pi p : eval.outcome.Place} {π ρ : Place} {id : Nat}

/-- The top-only consumers observe the same result as checking a reconstructed
record, without allocating its elements when the result is already fixed. -/
theorem top_read (A : At nodes c w R E id π pi W heap ps) (hp : PlaceRep nodes heap p ρ) :
    W.try_top_record Lemma_irEvalQueryWorldRecordBuffer p () = (do
      let (r,t) ← WorldStorage.directRecall W p
      match r with
      | .Err e => ok (.Err e,t,())
      | .Ok x =>
        let top ← x.rep.is_top
        ok (.Ok (if top then some x else none),t,())) := by
  have rule : W.try_rule_id Lemma_irEvalQueryWorldRecordBuffer p () = (do
      let (r,t) ← W.rule_id p
      ok (r,t,())) := WorldStorage.restore_pair _
  obtain ⟨⟨r,t⟩,call,post⟩ := spec_imp_exists (rule_id_spec A hp)
  simp only [eval.query.world.World.try_top_record,rule,call,WorldStorage.recall_eq,uncurry,bind_ok]
  cases r
  case Err => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry]
  case Ok i =>
    obtain ⟨ps1,n,M,K,hi⟩ := post
    dsimp only at K hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have hf : i.val < t.finished.val.length := by rw [K.core.finishedLen]; exact hil
    have flag := List.getElem?_eq_getElem hf
    cases val : t.finished.val[i.val] with
    | false =>
      rw [val] at flag
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]; rw [vec_index_ok flag]; simp
    | true =>
      rw [val] at flag
      obtain ⟨src,read,get⟩ := spec_imp_exists (placeTable_record_spec K.core.table hil)
      obtain ⟨full,res,rep⟩ := K.recs _ _ _ hi flag get
      obtain ⟨copy,copied,-⟩ := spec_imp_exists (record_copy_spec rep.1 rep.2.2.2)
      have top := (copy_dependencies copied).1
      rw [res.fields.1] at top
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      simp only [vec_index_ok flag]
      simp only [bind_ok,↓reduceIte,read,res.material,copied,uncurry,← top]
      obtain ⟨b,hb,-⟩ := spec_imp_exists (rep_is_top_spec rep.1.1)
      rw [res.fields.1] at hb
      cases b
      · simp [hb]
      · have localCopy : full = src := by
          rcases res with h | ⟨_,_,_,_,_,_,_,_,nonTop,_⟩
          · exact h.2
          exact Bool.noConfusion (Eq.mp ok.injEq (hb.symm.trans nonTop))
        subst full
        simp [hb,Lemma_irEvalQueryWorldRecordBuffer.duplicate,copied,eval.query.astep.lists.allocated]

end Lemma.Link.WorldEnsure
