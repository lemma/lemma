module
public import Proofs.Query.OpenChecked
public import Proofs.Query.RecordSpace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open WorldId plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row : Usize} {bound n : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
    {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    {p : outcome.Place} {π : Place} {state : M} {prior : List Event}

/-- Returning a record copies its four sets and abstract representation
    even on a cache hit. The copy starts at the end of the ensure history. -/
theorem RecordHost.return_record (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust)
    (inv : WorldRep nodes c w W h ps) (calm : Calm c n w (WorldEnsure.Done W ps))
    (wf : WfHeap nodes h) (atKey : PlaceRep nodes h p π) (good : Late.GoodP w c.ann π)
    (paid : Passed m prior)
    (budget : ∀ i t g, W.ensure h p = ok (.Ok i,t,g) → 4 * Lemma.Size.held t g ≤ bound)
    (checked : W.try_ensure (RoundBuffer.Blanket host) h p state ⦃ r =>
      WorldEnded m live prior id (W.ensure h p) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄) :
    W.try_record (RoundBuffer.Blanket host) h p state ⦃ r =>
      WorldEnded m live prior id (W.record h p) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold eval.query.world.World.try_record
  refine spec_bind checked ?_
  rintro ⟨r,t,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨active,pass,run⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_err,spec_ok,id]
    exact .stopped paid ax stop rfl
  rw [record_eq,run,bind_ok]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_err,spec_ok]
    exact .granted ax active pass rfl
  | Ok i =>
    have spec := ensure_spec stage fits precision inv calm wf atKey good
    rw [run,spec_ok] at spec
    obtain ⟨w',ps',-, -,inv',-, -,ix,fin⟩ := spec
    obtain ⟨r,get,stored⟩ := spec_imp_exists (placeTable_record_spec inv'.table
      (List.getElem?_eq_some_iff.mp ix).1)
    obtain ⟨full,res,a,rep⟩ := inv'.records i.val π r ix fin stored
    obtain ⟨ys,bill,u,result⟩ := b.merge.copy_sized b.width rep.1
      ((stored_record_space inv'.toWorldCore rep).trans (budget i t g run)) layout.room active pass
    refine WorldEnded.after_writes ax paid ?_
    rcases result with ⟨dst,write,alive,through,base⟩ | ⟨reason,write,stop⟩
    all_goals
      simp only [get,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,
        res.checked host _ get,res.material,write,spec_ok]
    · refine .granted (bill.layout layout.cells layout.start) alive through ?_
      unfold Record.copy
      simp only [base,uncurry,bind_ok,plan.types.copied]
    · exact .stopped pass (bill.layout layout.cells layout.start) stop rfl

end Lemma.Ir.Execution
