module
public import Proofs.Query.UnitCandidateTables

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit TableSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry stride : Usize} {bound : Nat}
    {P : Program} {A : Annotations} {d l : Nat} {ctx : context.Ctx} {rank : Usize}

theorem CandidateHost.scan_defs (b : CandidateHost host m live word entry stride bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (E : UEnv ctx P A d l rank) (sites : Slice Bool)
    (len : sites.val.length = ctx.program.definitions.val.length)
    (scan : UnitScan) (i : Usize) (S : List (Nat × Nat × Nat))
    (seen : UInv (nq P A d l) S scan.units.val scan.seen)
    (space : S.length + defRowsFrom ctx.program.definitions.val i.val ≤ bound) :
    scan_units_loop (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      ctx.program ctx.annotations ctx.tables ctx.request rank sites state scan i ⦃ r =>
    WorldEnded m live prior id
      (scan_units_loop Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
        ctx.program ctx.annotations ctx.tables ctx.request rank sites () scan i) (r.1,(),r.2) ⦄ := by
  unfold scan_units_loop
  rw [loop.eq_1]
  conv in (loop _ ((),scan,i)) => rw [loop.eq_1]
  dsimp only
  rw [scan_units_loop.body,scan_units_loop.body]
  by_cases lt : i < alloc.vec.Vec.len ctx.program.definitions
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi := (vec_len_lt ctx.program.definitions i).mp lt
  have hn := ctx.program.definitions.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  obtain ⟨D,pick⟩ : ∃ D, ctx.program.definitions.val[i.val]? = some D :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  have count : defRowsFrom ctx.program.definitions.val i.val =
      rowsOf D + defRowsFrom ctx.program.definitions.val j.val := by
    simp only [defRowsFrom,hj,List.drop_eq_getElem_cons hi,
      (List.getElem?_eq_some_iff.mp pick).2,List.map_cons,List.sum_cons]
  obtain ⟨flag,atSite⟩ : ∃ flag, sites.val[i.val]? = some flag :=
    ⟨_,List.getElem?_eq_getElem (by omega)⟩
  simp only [lt,ite_true,slice_index_ok atSite,bind_ok]
  cases flag
  case false =>
    simp only [Bool.false_eq_true,ite_false,inc,bind_ok]
    exact b.scan_defs here paid E sites len scan j S seen (by omega)
  have all : tabRows true D.tables.val 0 = rowsOf D := by simp [tabRows,rowsOf]
  have room := b.room
  simp only [ite_true,Std.bind_assoc,UnitScan.candidate_tables]
  refine spec_bind (b.scan_tables here paid E i D pick scan 0#usize S seen (by simp; omega)) ?_
  rintro ⟨r,out,mid⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨res,after,⟨⟩⟩,run,ok,hI⟩ := spec_imp_exists
    (tables_loop_spec E i D pick scan.units scan.seen S 0#usize (by simp) seen (by simp; omega))
  dsimp only at ok hI
  subst res
  rw [run,bind_ok] at same
  cases ok_injective same
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
  refine spec_mono (b.scan_defs active pass E sites len out j _ hI ?_) ?_
  · simp only [List.length_append,tabUnits,ite_true,show (0#usize : Usize).val = 0 from rfl,List.drop_zero,
      flatMap_rowUnits_length]
    omega
  · exact fun _ h => WorldEnded.prepend h ax paid
termination_by ctx.program.definitions.val.length - i.val
decreasing_by all_goals omega

/-- Start with a fresh index and retain every grant from site discovery. -/
theorem CandidateHost.scan (b : CandidateHost host m live word entry stride bound)
    (here : live state prior) (paid : Passed m prior)
    (E : UEnv ctx P A d l rank) (sites : Slice Bool)
    (len : sites.val.length = ctx.program.definitions.val.length)
    (space : defRowsFrom ctx.program.definitions.val 0 ≤ bound) :
    scan_units (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      ctx rank sites state ⦃ r =>
    WorldEnded m live prior id
      (scan_units Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _) ctx rank sites ())
      (r.1,(),r.2) ⦄ := by
  obtain ⟨index,init,empty,wf⟩ := spec_imp_exists TableSpec.new_spec
  have fit := (MergeWrites.start (bound := bound) b.index.wordSize).layout b.cells b.start
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.index.slots here paid b.width init
  case inr =>
    simp only [scan_units,table.IndexBuffer.Blanket.index,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    refine WorldEnded.stopped paid fit (reason := reason) ?_ rfl
    rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  simp only [scan_units,table.IndexBuffer.Blanket.index,Lemma_irEvalTableIndexBuffer.index,
    call,init,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_mono (b.scan_defs active pass E sites len ⟨index,alloc.vec.Vec.new _⟩ 0#usize []
    (uinv_init _ index init empty wf) (by simpa using space)) ?_
  exact fun _ h => WorldEnded.prepend h fit paid

end Lemma.Ir.Execution
