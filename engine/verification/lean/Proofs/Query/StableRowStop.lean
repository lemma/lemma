module
public import Proofs.Query.StableRowRoom
public import Proofs.Query.RowLink
public import Proofs.PlanRoom

public import Proofs.Query.QueryWork

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs
namespace Lemma.Ir.RowFork
open Lemma.Link Lemma.Link.QueryContract Lemma.Size

/-- The widening solver returns on the admitted row fork even though
the corresponding unrestricted accepting search exhausts its indices. -/
theorem query_returns (bits : Usize.numBits = 64) (W : Works) :
    ∃ d : CtxData, ∃ prep ctx memo heap p es final graphs,
      CtxDataRep d (context 62) ∧ InitialHeap (context 62) d.heap ∧
      eval.context.Prepared.new d.program d.annotations = .ok (.Ok prep) ∧
      eval.context.Ctx.new prep d.request = .ok ctx ∧
      eval.total ctx d.heap = .ok (.Ok memo,heap) ∧
      QueryInputs ctx heap (context 62) memo es p (place 62) ∧
      eval.query ctx heap memo p = .ok (.Ok graphs,final) := by
  have target : ∀ es, TotalLaw (context 62) es → HasEntry es (place 62) :=
    fun es h => h.2.1 _ (.root ⟨root 62,entry 62,root_at 62,by simp [root],rfl⟩)
  obtain ⟨d,prep,ctx,memo,heap,p,es,data,init,create,make,run,hin⟩ :=
    prepared_entry bits (fits le_rfl) (setup 62) rfl target (by have := total_cost 62; omega)
  have correct := queryRefines_widening W
  obtain ⟨r,create',prepared⟩ := Encode.newRefines_of roomRefines d (context 62) data
    hin.representable.representable hin.setup.planned.1
  rw [create,ok.injEq] at create'
  cases create'
  obtain ⟨-,ctx',make',hctx,wf⟩ := prepared
  rw [make,ok.injEq] at make'
  cases make'
  obtain ⟨r,out,call,post⟩ := correct _ _ _ _ _ _ _ _ hctx wf init hin.representable
    hin.precision hin.setup run hin.wf.2.2.1 hin.memo hin.place hin.entry
  obtain ⟨graphs,rfl⟩ := post.2 (by rw [bits]; exact old_room le_rfl)
  exact ⟨d,prep,ctx,memo,heap,p,es,out,graphs,data,init,create,make,run,hin,call⟩

end Lemma.Ir.RowFork
