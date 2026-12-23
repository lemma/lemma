module
public import Proofs.Sites.U11Units
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit TableSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry stride : Usize} {bound : Nat}
    {P : Program} {A : Annotations} {d l : Nat} {ctx : context.Ctx} {rank : Usize}

structure CandidateHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry stride : Usize) (bound : Nat) : Prop where
  width : m.bits = Usize.numBits
  index : MergeHost host m live word entry
  units : SlotsAt (Usize × Usize × Usize) host m live stride
  cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  start : 16 * 8 < 2 ^ (m.bits - 1)
  room : bound + 2 ≤ Usize.max
  rows : bound * stride.val < 2 ^ (m.bits - 1)

/-- The scan charges the index first. A duplicate keeps the original
    entry, so it needs no further slot in the ordered vector. -/
theorem CandidateHost.scan_rows (b : CandidateHost host m live word entry stride bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (E : UEnv ctx P A d l rank) (dd : Usize) (tb : ir.program.Table) (scan : UnitScan)
    (i : Usize) (wf : WfKeyTable scan.seen)
    (space : scan.seen.entries.val.length + (tb.rows.val.length - i.val) ≤ bound)
    (rows : scan.units.val.length + (tb.rows.val.length - i.val) ≤ bound) :
    UnitScan.candidate_rows_loop (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      scan ctx.program.exprs ctx.program.definitions ctx.program.measures ctx.program.root
      ctx.annotations ctx.tables ctx.request rank dd state tb i ⦃ r =>
    WorldEnded m live prior id (do
      let (res,dst,_) ← UnitScan.candidate_rows_loop Lemma_irEvalTableIndexBuffer
        (Lemma_irPlanTypingSlot _) scan ctx.program.exprs ctx.program.definitions ctx.program.measures
        ctx.program.root ctx.annotations ctx.tables ctx.request rank dd () tb i
      ok (res,dst)) r ⦄ := by
  unfold UnitScan.candidate_rows_loop
  rw [loop.eq_1]
  conv in (loop _ (scan,(),i)) => rw [loop.eq_1]
  simp only [UnitScan.candidate_rows_loop.body]
  by_cases lt : i < alloc.vec.Vec.len tb.rows
  case neg =>
    simp only [lt,ite_false,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi := (vec_len_lt tb.rows i).mp lt
  have room := b.room
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; have := tb.rows.property; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  obtain ⟨ur,pick⟩ : ∃ ur, tb.rows.val[i.val]? = some ur := ⟨_,List.getElem?_eq_getElem hi⟩
  simp only [lt,ite_true,vec_index_ok pick,bind_ok]
  rw [ctx_eta]
  obtain ⟨o,atSize,present⟩ := spec_imp_exists (size_row_plan E.prog E.tables dd tb.measure ur.name)
  simp only [atSize,bind_ok,core.option.Option.is_some]
  by_cases existsSize : o.isSome = true
  case neg =>
    simp only [existsSize,Bool.false_eq_true,ite_false,inc,bind_ok]
    exact b.scan_rows here paid E dd tb scan j wf (by omega) (by omega)
  have has := present.mp existsSize
  obtain ⟨n,atRank,-⟩ := spec_imp_exists (unit_rank_plan E.ann E.tables dd tb.measure ur.name has)
  simp only [existsSize,ite_true,atRank,bind_ok]
  by_cases lower : n < rank
  case neg =>
    simp only [lower,ite_false,inc,bind_ok]
    exact b.scan_rows here paid E dd tb scan j wf (by omega) (by omega)
  let key := (dd,tb.measure,ur.name)
  obtain ⟨⟨added,t⟩,ins,hins,valid⟩ := spec_imp_exists
    (insert_spec' scan.seen key 0#usize wf (by intro; omega))
  obtain ⟨xs,bill,mid,result⟩ := b.index.mark b.width here paid
    (show scan.seen.entries.val.length < bound by omega) ins
  have cx := bill.layout b.cells b.start
  rcases result with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [lower,ite_true,table.IndexBuffer.Blanket.remember,← show key = (dd,tb.measure,ur.name) from rfl,call,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid cx stop rfl
  simp only [lower,ite_true,table.IndexBuffer.Blanket.remember,Lemma_irEvalTableIndexBuffer.remember,
    ← show key = (dd,tb.measure,ur.name) from rfl,call,ins,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases hins with ⟨rfl,-,next⟩ | ⟨rfl,-,same⟩
  · obtain ⟨ys,cy,last,status⟩ := SlotsAt.write_bounded b.units b.width active pass (v := scan.units)
      key (by omega) room b.rows
    rcases status with ⟨dst,wrote,push,alive,through⟩ | ⟨reason,wrote,stop⟩
    case inr =>
      simp only [ite_true,wrote,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
    obtain ⟨v,eq,len⟩ := gv_push_ok scan.units key (by omega)
    rw [push,ok.injEq] at eq
    cases eq
    simp only [ite_true,wrote,Lemma_irPlanTypingSlot.store,push,inc,uncurry,bind_ok]
    refine spec_mono (b.scan_rows alive through E dd tb ⟨t,dst⟩ j valid
      (by simp only [next,List.length_append,List.length_singleton]; omega)
      (by simp only [len,List.length_append,List.length_singleton]; omega)) ?_
    exact fun _ h => WorldEnded.prepend (WorldEnded.prepend h cy pass) cx paid
  · subst t
    simp only [Bool.false_eq_true,ite_false,inc,bind_ok]
    refine spec_mono (b.scan_rows active pass E dd tb scan j wf (by omega) (by omega)) ?_
    exact fun _ h => WorldEnded.prepend h cx paid
termination_by tb.rows.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
