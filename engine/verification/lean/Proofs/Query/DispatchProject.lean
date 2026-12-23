module
public import Proofs.Query.DispatchHost
public import Proofs.Query.ProjectChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry : Usize}

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {N W L C U : Nat}
    {more : alloc.vec.Vec outcome.Place}

open Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin Classical

set_option maxHeartbeats 1500000 in
/-- The project search, member walk and merge share one sequence of grants.
    The member walk can add at most one frame per instance in the search heap. -/
theorem StepAt.dispatch_project {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat} {ty : Ty}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,.project e lab ds ty⟩ N W L C)
    (b : DispatchHost host m live word place dense witness entry ⟨Φ,.project e lab ds ty⟩)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (slots : SlotsAt outcome.Place host m live place)
    (limits : SearchLimits w.ctx ⟨Φ,.project e lab ds ty⟩ m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (here : live state prior) (paid : Passed m prior) (hmore : more.val.length ≤ heapRoom)
    {bound : Nat} (space : 12 * U ≤ bound) (reads : gv.length + 2 * U ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (pending : (more.val.length + 2 * U) * b.strict.place.val < 2 ^ (m.bits - 1))
    (hcut : ¬ w.CutAt Φ e) (hie : is_element ctx h loc = ok false)
    {j label : Usize} {defs : alloc.vec.Vec Usize} {kind : ir.syntax.Ty}
    (hnode : ctx.program.exprs.nodes.val[loc.expr.val]? = some (.Project j label defs kind)) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧
       AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,.project e lab ds ty⟩ more r) ⦄ := by
  have P := H.reps
  have Q := H.place
  have hps : SufficientAt w R ⟨Φ,.project e lab ds ty⟩ := H.world.sufficient _ _ trivial
  have hn := P.env.wf.1.1
  have Sr := searchAt_plain (mode := .Pass) P Q trivial (fun _ _ => by simp) rfl
  have seen : Searched w w₀ A S ⟨Φ,.project e lab ds ty⟩ (modeOf' .Pass) gv [] :=
    ⟨H.seen,(fun h => nomatch h),H.sets,by simp⟩
  have fit := H.bounds.search_space Sr seen H.made (more := more) limits
  unfold hostDispatch try_abstract_step
  rw [hie,bind_ok]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [s1_node_index ctx loc _ hnode,bind_ok]
  simp only [try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',lift]
  refine spec_bind (b.choices.checked_search b.strict b.merge b.entries b.width here paid Sr
    _ more rfl hmore fit b.physical b.retains) ?_
  rintro ⟨res,heap1,more1,s⟩ ⟨xs,ax,⟨alive,grants,replay,growth,post⟩ | ⟨reason,no,stop,_⟩⟩
  all_goals simp only [Std.uncurry_apply_pair]
  case inr =>
    subst res
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ax paid stop
  have search : directSearch h ⟨ctx,rr⟩ loc .Pass (Array.to_slice (Std.Array.empty outcome.Entry))
      more = ok (res,heap1,more1) := by
    unfold directSearch
    change try_search _ _ h ⟨ctx,rr⟩ loc .Pass _ more () = _ at replay
    rw [replay,bind_ok]
    rfl
  generalize normal : abstract_step ctx h rr loc more = answer
  simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,bind_ok,
    s1_node_index ctx loc _ hnode,try_fold_operands,Std.uncurry_apply_pair,
    plan.types.copied,nodeAnswer,projectAnswer,lift,search] at normal
  have part := search_part_of_post Sr trivial
    (throughOk_of_not_cut (throughs_project hcut) (by simp [Expr.bodyOp?])) rfl hps
    (pinnedF_nil _ _ _) more (call := ok (res,heap1,more1)) ((spec_ok _).mpr post)
  rw [spec_ok] at part
  obtain ⟨hK1,herr,hok⟩ := part
  dsimp only at hK1 herr hok
  refine spec_mono ?_ (fun _ res => OperatorEnded.prepend res ax paid)
  cases res with
  | Err err =>
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at normal
    exact OperatorEnded.now alive grants ⟨normal.symm,hK1,fun e he => by cases he; exact herr err rfl,
      fun res hres => by cases hres⟩
  | Ok g =>
  simp only [QueryWorld.branch_ok',bind_ok]
  obtain ⟨rfl,hfit,hgs,hA1,sv,rds,hg1,hex1,hrd1⟩ := hok g rfl
  have cap : heap1.cells.val.length ≤ U := by
    obtain ⟨finite,cost⟩ := H.bounds.runs (seen.seen.made H.made) (fixed_trial Sr seen)
    have tree := (treeCost_le Sr seen finite).trans cost
    have size := (growth g rfl _ (node_grow Sr seen)).size
    change heap1.cells.val.length ≤ h.cells.val.length + _ at size
    exact size.trans ((Nat.add_le_add_left tree _).trans ((Nat.le_add_right _ _).trans limits.capacity))
  have P1 := P.mono hK1
  have Q1 := Q.mono hK1.1
  have items : 65536 * 8 < 2 ^ (m.bits - 1) := by have := limits.items; omega
  refine spec_bind (b.strict.checked_projection fresh b.width alive grants hn P1.env.ctxRep.1
    P1.env.wf.2.2.2.2 (Lemma.Machine.gvInternAt_of hn) hK1.2.1 hK1.2.2 P1.reps P1.recs Q1.rep
    more1 (fun j hj => project_member P.env.fam Q.good hj) hfit hmore (by omega) items
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) pending)) ?_
  rintro ⟨res2,heap2,more2,t⟩ ⟨ys,ay,⟨ready,pass,memberEq,hK2,hneed,hstop,hok2⟩ | ⟨reason,no,stop,_⟩⟩
  all_goals simp only [Std.uncurry_apply_pair]
  case inr =>
    dsimp only at no
    subst res2
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ay grants stop
  refine spec_mono ?_ (fun _ res => OperatorEnded.prepend res ay grants)
  dsimp only at hK2 hneed hstop hok2
  dsimp only at memberEq
  simp only [QueryWorld.branch_ok',bind_ok,memberEq,Std.uncurry_apply_pair] at normal
  have hK := hK1.trans hK2
  cases res2 with
  | Err err =>
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at normal
    refine OperatorEnded.now ready pass ⟨normal.symm,hK,fun e he => ?_,fun res hres => by cases hres⟩
    cases he
    cases err with
    | Stop s => exact hstop s rfl
    | Need q =>
      refine askErr_member P.env.fam hcut P.recs (fun hin => ?_) Q.good (hneed q rfl)
      obtain ⟨r, -, hr⟩ := Lemma.Ir.FFold.forall₂_right_mem P.reps.2 hin
      exact memberPlaces_nodup P.env.wf.2.2.1 ⟨r, hr⟩
  | Ok mres =>
  simp only [QueryWorld.branch_ok',bind_ok]
  obtain ⟨hm2,_,Cm,rsm,hCm,hexm,hrsm,_,hrdm,_,small,extent⟩ := hok2 mres rfl
  have hg2 := gatheredRep_mono hK2.1 hg1
  have hs1 := Lemma.Link.WorldEnsure.repRep_size hg2.1
  have hs2 := Lemma.Link.WorldEnsure.repRep_size hCm
  have hrds1 : rds.length ≤ gv.length := by
    refine (hg1.2.1.2.1.subperm fun ρ hρ => ?_).length_le
    obtain ⟨M, rs, o, hs, -, hV, hmr⟩ :=
      ((stepPart_facts P.env.fam.hyp (by trivial)
        (fun x hx => throughs_project hcut x (Or.inl hx)) hps.full hA1).2.2.2 ρ).mp ((hrd1 ρ).mp hρ)
    simpa using hgs M rs o hs hV ρ hmr
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  obtain ⟨zs,az,u,⟨dst,call,final,paid3,direct⟩ | ⟨reason,discard,no,stop⟩⟩ :=
    b.merge.gather_join slots b.width ready pass hn hK2.2.1 hg2 hCm hrsm (by omega)
      (by omega) room cells start bytes
  case inr =>
    simp only [no,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused az pass stop
  have join := gathered_join_spec hn hK2.2.1 hg2 hCm hrsm (by omega) (by omega)
  rw [direct,spec_ok] at join
  obtain ⟨C',hg3,hCs⟩ := join
  simp only [call,uncurry,bind_ok,QueryWorld.branch_ok']
  obtain ⟨a,result,ha1,ha2⟩ := spec_imp_exists (gathered_into_result_spec dst)
  rw [result,bind_ok,spec_ok]
  simp only [QueryWorld.branch_ok',bind_ok,direct,result] at normal
  refine ⟨zs,az,.inl ⟨final,paid3,normal.symm,?_⟩⟩
  have heqv : ∀ r s : Value, r.Rigid → s.Rigid →
      ((fun x y => @decide (x = y) (Classical.propDecidable _)) r s = true ↔ r = s) :=
    fun r s _ _ => by simp
  obtain ⟨hst, hmay, hout, hrds⟩ := project_exact P.env.fam.hyp hcut hps.full hA1 heqv hex1 hexm
  refine ⟨hK, fun e he => (by cases he), fun r hr => ?_⟩
  simp only [core.result.Result.Ok.injEq] at hr
  subst hr
  refine ⟨hm2, C', readsAdd rds rsm, by rw [ha1]; exact hg3.1, by rw [ha2]; exact hg3.2.1.1,
    hg3.2.1.2.1, Or.inl ⟨_, exact_same (Lemma.Ir.ARep.Same.symm' hCs) hst, hmay, hout, fun ρ => ?_⟩⟩
  rw [mem_readsAdd, hrd1, hrdm]
  exact hrds ρ

end Lemma.Size
