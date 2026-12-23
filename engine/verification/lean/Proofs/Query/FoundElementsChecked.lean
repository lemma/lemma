module
public import Proofs.Query.WalkRowStep
public import Proofs.Query.ConditionsLoopChecked
public import Proofs.Query.FoundLoopChecked
public import Proofs.Query.EachListChecked
public import Proofs.Query.SizeElements
public import Proofs.Query.BodyFrameChecked
public import Proofs.ExecutionRow
public import Proofs.Query.RuleFind
public import Proofs.Query.SizeWorld
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

variable {cell item header size : Usize}

open Record RecordJoin
variable {stride : Usize}

set_option maxHeartbeats 2400000 in
theorem RecordHost.found_elements (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {Φ : Frame} {l e : Expr}
    (A : WorldEnsure.At nodes c w R E id.val ⟨Φ,.find l e⟩ pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {i : Usize} {v : Value} {ts : List Thunk}
    (hnp : ¬ Late.MayBePresent w ⟨Φ,l⟩) (hm : Late.MayOut w ⟨Φ,l⟩ (.val v))
    (hv : ValueRep nodes h i.val v) (hts : v.asList? = some ts)
    {ue : Usize} (hue : ExprRep nodes ue.val e)
    (fit : WorldEnsure.Fit h 64) (sizeList : listLen h.cells.val i.val ≤ C.len)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 6 * C.len) ≤ bound) :
    W.found_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (steps_lists.MapBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h pi i ue el state ⦃ r => ElementCheck m live prior
        (W.found_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h pi i ue el ()) r ⦄ := by
  obtain ⟨n,hn,hnl⟩ := list_len_some hv hts
  have nlen := (eval_cells_list_len h i).out hn n rfl
  have scan := b.conditions_loop rows slots here paid hS A layout items bytes budget caps hnp hm
    hv hts hue hnl (us := alloc.vec.Vec.new Usize) (rs := alloc.vec.Vec.new Rep)
    (fs := alloc.vec.Vec.new Bool) rfl rfl (by omega) (by simp [alloc.vec.Vec.new]; omega) true
  unfold ElementCheck eval.query.world.World.found_elements
  have checked : W.conditions (RecordBuffer.Blanket host) (steps_lists.MapBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) h pi i ue state ⦃ r =>
        ReadEnded m live prior (W.conditions Lemma_irEvalQueryWorldRecordBuffer
          Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
          h pi i ue ()) r ⦄ := by
    unfold eval.query.world.World.conditions
    simp only [hn,bind_ok,core.option.Option.expect,ofOption]
    exact scan
  refine spec_bind checked ?_
  rintro ⟨result,t,g,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g',⟨⟩⟩,call,post⟩ := spec_imp_exists (conditions_spec hS A fit hnp hm hv hts hue)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok cs =>
  obtain ⟨ps1,j,move,known,fit1,num,hc,-⟩ := post
  dsimp only at move known fit1 hc
  have cap := (eval_query_world_World_conditions caps _ _ _ sizeList).out call
  have cost := cap.1.2.size
  dsimp only at cost
  have hml := hc.le
  have hrl : cs.reps.val.length = num := by
    rw [hc.reps.length_eq,List.length_take]; simp [findReps]; omega
  have hul : cs.ts.val.length = cs.reps.val.length := by
    rw [hc.thunks.length_eq,List.length_take]; omega
  have reps : List.Forall₂ (RepRep nodes g) (alloc.vec.Vec.deref cs.reps).val
      ((findReps R ⟨Φ,.find l e⟩ e ts).take num) := by rw [deref_val]; exact hc.reps
  have flen : (alloc.vec.Vec.deref cs.forced).val.length =
      ((findReps R ⟨Φ,.find l e⟩ e ts).take num).length := by
    rw [deref_val,hc.len,← hc.reps.length_eq,hrl]
  obtain ⟨reads,run,count⟩ := spec_imp_exists (QueryDecide.find_reads_spec
    (alloc.vec.Vec.deref cs.reps) (alloc.vec.Vec.deref cs.forced) reps flen)
  simp only [run,bind_ok,Std.bind_assoc]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.found_loop active pass (A.next move known) (fit1.mono (by omega))
    layout (budget.move A.known.core move) cap.1.2.caps (us := cs.ts) (rs := cs.reps) (fs := cs.forced) hc.thunks hul
    (reads := reads) ?_ ?_ (hel.mono move.step.heap move.step.places)
    (k := 0#usize) (by simp; omega)) ?_
  · intro k
    obtain ⟨hit,test,-⟩ := spec_imp_exists (QueryDecide.found_at_spec
      (alloc.vec.Vec.deref cs.reps) (alloc.vec.Vec.deref cs.forced) reps flen reads k count)
    exact ⟨hit,test⟩
  · intro x Ψ mem
    exact below_listed hS.fam.ranked A.good (x := .find l e) rfl
      (fun _ hc => hnp (hS.fam.changes _ hc)) hm hts (List.mem_of_mem_take mem)
  rintro ⟨res,t2,d,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live2,pass2,eq⟩ | ⟨reason,rfl,stop,-⟩
  · have link := restore_three (t.found_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      g el () cs.ts cs.reps cs.forced reads 0#usize)
    rw [eq,bind_ok] at link
    simp only [link,uncurry,bind_ok,spec_ok]
    exact .granted ay live2 pass2 rfl
  · simp only [uncurry,spec_ok]
    exact .stopped pass ay stop rfl

end Lemma.Ir.Execution
