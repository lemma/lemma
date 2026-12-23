module
public import Proofs.Query.StableRowRoom
public import Proofs.Query.RowLink
public import Proofs.PlanRoom

/-! The previous widening allowance cannot guarantee return for the
implementation that builds the entire accepting world on a pending root. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs
namespace Lemma.Ir.RowFork
open Lemma.Link Lemma.Link.QueryContract Lemma.Size

theorem stopped_work (bits : Usize.numBits = 64) {W : Works} (correct : QueryRefines W) :
    2^64 ≤ 64 * W.query (context 62) (context 62).ann (place 62) := by
  obtain ⟨d,prep,ctx,memo,heap,p,es,final,data,init,create,make,run,hin,stop⟩ := query_stop bits
  obtain ⟨r,create',prepared⟩ := Encode.newRefines_of roomRefines d (context 62) data
    hin.representable.representable hin.setup.planned.1
  rw [create,ok.injEq] at create'
  cases create'
  obtain ⟨-,ctx',make',hctx,wf⟩ := prepared
  rw [make,ok.injEq] at make'
  cases make'
  obtain ⟨r,out,call,post⟩ := correct _ _ _ _ _ _ _ _ hctx wf init hin.representable
    hin.precision hin.setup run hin.wf.2.2.1 hin.memo hin.place hin.entry
  rw [stop] at call
  simp only [ok.injEq,Prod.mk.injEq] at call
  obtain ⟨rfl,rfl⟩ := call
  refine Nat.le_of_not_gt fun small => ?_
  obtain ⟨g,bad⟩ := post.2 (by rw [bits]; exact small)
  cases bad

theorem old_refines_impossible (bits : Usize.numBits = 64) (W : Works)
    (old : W.query (context 62) (context 62).ann (place 62) ≤
      totalWork (context 62) + wideningCost (context 62) (place 62)) :
    ¬ QueryRefines W := by
  intro correct
  exact Nat.not_lt_of_ge (stopped_work bits correct)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 64 old) (old_room le_rfl))

end Lemma.Ir.RowFork
