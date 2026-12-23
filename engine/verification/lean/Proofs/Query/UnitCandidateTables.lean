module
public import Proofs.Query.UnitCandidateRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit TableSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry stride : Usize} {bound : Nat}
    {P : Program} {A : Annotations} {d l : Nat} {ctx : context.Ctx} {rank : Usize}

theorem CandidateHost.scan_tables (b : CandidateHost host m live word entry stride bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (E : UEnv ctx P A d l rank) (dd : Usize) (D : ir.program.Definition)
    (hD : ctx.program.definitions.val[dd.val]? = some D)
    (scan : UnitScan) (i : Usize) (S : List (Nat × Nat × Nat))
    (seen : UInv (nq P A d l) S scan.units.val scan.seen)
    (space : S.length + tabRows true D.tables.val i.val ≤ bound) :
    UnitScan.candidate_tables_loop (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      scan ctx.program ctx.annotations ctx.tables ctx.request rank dd state i ⦃ r =>
    WorldEnded m live prior id (do
      let (res,dst,_) ← UnitScan.candidate_tables_loop Lemma_irEvalTableIndexBuffer
        (Lemma_irPlanTypingSlot _) scan ctx.program ctx.annotations ctx.tables ctx.request rank dd () i
      ok (res,dst)) r ⦄ := by
  unfold UnitScan.candidate_tables_loop
  rw [loop.eq_1]
  conv in (loop _ (scan,(),i)) => rw [loop.eq_1]
  dsimp only
  rw [UnitScan.candidate_tables_loop.body,UnitScan.candidate_tables_loop.body]
  simp only [vec_index_ok hD,bind_ok]
  by_cases lt : i < alloc.vec.Vec.len D.tables
  case neg =>
    simp only [lt,ite_false,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi := (vec_len_lt D.tables i).mp lt
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; have := D.tables.property; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  obtain ⟨tb,pick⟩ : ∃ tb, D.tables.val[i.val]? = some tb := ⟨_,List.getElem?_eq_getElem hi⟩
  have count : tabRows true D.tables.val i.val =
      tb.rows.val.length + tabRows true D.tables.val j.val := by
    simp only [tabRows,ite_true,hj,List.drop_eq_getElem_cons hi,
      (List.getElem?_eq_some_iff.mp pick).2,List.map_cons,List.sum_cons]
  have len := congrArg List.length seen.2.1
  rw [List.length_map] at len
  have cap := seen.2.2.2.1
  have room := b.room
  simp only [lt,ite_true,Std.bind_assoc,UnitScan.candidate_rows,vec_index_ok hD,vec_index_ok pick,bind_ok]
  refine spec_bind (b.scan_rows here paid E dd tb scan 0#usize seen.2.2.1
    (by simp; omega) (by simp; omega)) ?_
  rintro ⟨r,out,mid⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨res,after,⟨⟩⟩,run,ok,hI⟩ := spec_imp_exists
    (rows_loop_spec E dd tb scan.units scan.seen S 0#usize (by simp) seen (by simp; omega))
  dsimp only at ok hI
  subst res
  rw [run,bind_ok] at same
  cases ok_injective same
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
  refine spec_mono (b.scan_tables active pass E dd D hD out j (S ++ rowUnits dd.val tb)
    (by simpa using hI) (by rw [List.length_append,rowUnits_length]; omega)) ?_
  exact fun _ h => WorldEnded.prepend h ax paid
termination_by D.tables.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
