module

public import Proofs.Query.FindAfterWrites
public import Proofs.Query.QuantifierChecked
public import Proofs.Machine.Env

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

private theorem find_layout {n k r B cap limit : Nat}
    (space : 6 * (n + 3 * k + 3) ≤ B) (few : r + 1 + 2 * k ≤ B)
    (room : B + 2 ≤ limit) (cells : (B + 4) * 96 < cap)
    (items : max 65536 B * 16 < cap) :
    k ≤ B ∧ (n + 3 * k + 1) * 96 < cap ∧ 65536 * 8 < cap ∧
    r + 2 * k + 3 ≤ limit ∧ ∀ j ≤ n + 3 * k, 6 * (j + 3) ≤ B := by
  have it := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_max_left 65536 B) (by decide : 8 ≤ 16)) items
  clear items
  refine ⟨?_,?_,it,?_,?_⟩
  · omega
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 (by omega)) cells
  · omega
  · intros; omega

set_option maxHeartbeats 850000 in
/-- Checked search over one list, from row creation to the final result.
    A missing read preserves the ordinary suspension. An allocation refusal
    records the first denied request, including writes earlier in that row. -/
theorem StrictHost.checked_find (b : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8)
    (fresh : FreshHost outcome.Place host m live place)
    (merge : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (flags : SlotsAt Bool host m live flag) (candidates : SlotsAt Candidate host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : ListAt w A a h seen R Φ (.find l e) l vI v ts)
    (he : ExprRep a.look.ctx.program.exprs.nodes.val eI.val e)
    (hg : GatheredRep a.look.ctx.program.exprs.nodes.val h g Ag rs any)
    (hAg : Exact (Clo T) Ag)
    (space : 6 * (h.cells.val.length + 3 * ts.length + 3) ≤ bound)
    (few : rs.length + 1 + 2 * ts.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (thunks : ts.length * thunk.val < 2 ^ (m.bits - 1))
    (payload : ts.length * stride.val < 2 ^ (m.bits - 1))
    (bf : ts.length * flag.val < 2 ^ (m.bits - 1))
    (bi : ts.length * item.val < 2 ^ (m.bits - 1))
    (more : alloc.vec.Vec outcome.Place) {lI : Usize}
    (node : a.look.ctx.program.exprs.nodes.val[a.place.expr.val]? = some (.Find lI eI)) :
    lists.try_find (steps_lists.FindBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host) h a vI eI g state ⦃
      ListEnded m live prior fun r =>
        Lemma.Size.directOver h a vI g more = ok (r.1,r.2.1,r.2.2,more) ∧
        OverPost a.look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,.find l e⟩ rs T more
          (r.1,r.2.1,r.2.2,more) ⦄ := by
  have hn := P.reps.env.wf.1.1
  have hw := P.reps.env.wf.2.2.1
  obtain ⟨short,rowCells,rowItems,readRoom,atHeap⟩ := find_layout space few room cells items
  have fit := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right place.val short) bytes
  obtain ⟨⟨out,h1,s⟩,call,xs,ax,step⟩ := spec_imp_exists
    (rows.checked_element_places fresh width here paid hw hn P.room (p := a.place)
      P.place.rep.1 P.place.rep.2 he P.val P.elems rowCells rowItems thunks fit)
  unfold lists.try_find
  dsimp only at step
  rcases step with ⟨active,grants,tv,pv,eq,rowsEq,grow,th,positions⟩ | ⟨reason,eq,_,_,stop,witness⟩
  case inr =>
    subst out
    simp only [call,uncurry,lists.allocated,bind_ok,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact ⟨_,ax,.inr ⟨reason,rfl,stop,witness⟩⟩
  subst out
  simp only [call,uncurry,lists.allocated,bind_ok,QueryWorld.branch_ok']
  have len := elementPlaces_length (Φ := Φ) (cond := e) (.find l e) ts
  have heap1 : h1.cells.val.length ≤ h.cells.val.length + 3 * ts.length := grow.2.2.1
  have ctx : CtxRep a.ctx h1 w.ctx := by
    rw [P.ctx]
    exact Lemma.Machine.ctxRep_mono grow.1 P.reps.env.wf P.reps.env.ctxRep
  have wf : WfCtx a.ctx h1 := by
    rw [P.ctx]
    exact Lemma.Machine.wfCtx_mono grow.1 grow.2.1 P.reps.env.wf
  have same : a.look.ctx.program.exprs.nodes.val = a.ctx.program.exprs.nodes.val := by rw [P.ctx]
  have spec := after_find_spec same hn P.room P.raise P.reps.reps P.reps.recs P.place.rep.1 P.rho
    P.val P.elems P.pin P.fix hg hAg readRoom grow th positions
  have frame := heapExtends_frame grow.1 P.place.rep.1
  have current := gatheredRep_mono grow.1 hg
  have rho := placeRep_mono (nodesMono_refl _) grow.1 P.rho
  have given := readRepsRep_mono grow.1 P.reps.reps
  rw [same] at frame current rho given th positions
  refine spec_mono (b.find_after merge slots reps flags candidates width active grants ctx wf
    P.reps.env.delta frame (grow.2.2.2 P.room.2) current rho given (atHeap _ heap1) room cells items
    bytes positions th len payload bf bi few) ?_
  rintro ⟨r,h2,g1,t⟩ result
  refine ListEnded.prepend (xs := xs) ?_ ax paid
  obtain ⟨ys,ay,⟨live2,pass2,direct⟩ | stopped⟩ := result
  · refine ⟨ys,ay,.inl ⟨live2,pass2,?_⟩⟩
    dsimp only at direct
    rw [direct,spec_ok] at spec
    refine ⟨?_,over_find_result P spec.1 spec.2.1⟩
    rw [over_list_find _ _ _ (by rw [P.ctx]; exact node : a.ctx.program.exprs.nodes.val[a.place.expr.val]? = some (.Find lI eI))]
    unfold lists.try_find
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsFindBuffer.no_match,
      Lemma.Size.direct_rows,rowsEq,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok']
    change Std.bind (directAfter h1 a tv pv g ()) (fun z => ok (z.1,z.2.1,z.2.2.1,more)) = _
    rw [direct,bind_ok]
  · exact ⟨ys,ay,.inr stopped⟩

end Lemma.Ir.Execution
