module
public import Proofs.Query.WalkRowStep
public import Proofs.Query.ConditionChecked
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

variable {stride : Usize}

set_option maxHeartbeats 2400000 in
theorem RecordHost.conditions_loop (b : RecordHost host m live word entry place flag record row)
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
    {ue : Usize} (hue : ExprRep nodes ue.val e) {n : Usize} (len : n.val = ts.length)
    {us : alloc.vec.Vec Usize} {rs : alloc.vec.Vec eval.query.table.Rep} {fs : alloc.vec.Vec Bool}
    (hu : us.val.length = rs.val.length) (hf : fs.val.length = rs.val.length)
    (enough : ts.length ≤ bound) (space : held W h + 5 * (ts.length - rs.val.length) ≤ bound)
    (go : Bool) :
    W.conditions_loop (RecordBuffer.Blanket host) (steps_lists.MapBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        h pi i ue state n us rs fs go ⦃ r => ReadEnded m live prior
        (W.conditions_loop Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h pi i ue () n us rs fs go) r ⦄ := by
  unfold ReadEnded eval.query.world.World.conditions_loop
  conv in (loop _ (W,h,(),us,rs,fs,go)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.conditions_loop.body]
  cases go
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  by_cases lt : alloc.vec.Vec.len rs < n
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : rs.val.length < ts.length := by simpa [len] using lt
  have hk : (alloc.vec.Vec.len rs).val < ts.length := by simpa using inside
  simp only [lt,↓reduceIte,uncurry,Std.bind_assoc]
  refine spec_bind (b.condition rows here paid hS A layout items budget caps hnp hm hv hts hue hk
    (by omega)) ?_
  rintro ⟨result,t,g,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g',⟨⟩⟩,call,post⟩ := spec_imp_exists (condition_spec hS A hnp hm hv hts hue hk)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok x =>
  obtain ⟨thunk,rep,forced⟩ := x
  obtain ⟨ps1,j,move,known,-,-,hr,-⟩ := post
  dsimp only at move known hr
  have cap := (eval_query_world_World_condition caps _ _ _ _).out call
  have cost := cap.2.size
  dsimp only at cost
  obtain ⟨again,test,-⟩ := spec_imp_exists (QueryDecide.may_bool_spec hr false)
  simp only [test,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  have words : bound * word.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ bound)
      (b.merge.wordSize.trans (by decide))) layout.cells
  obtain ⟨ys,ay,s2,out1⟩ := SlotsAt.write_bounded b.merge.ids b.width active pass (v := us)
    thunk (by omega) layout.room words
  rcases out1 with ⟨us1,wt,pt,live2,pass2⟩ | ⟨reason,fail,stop⟩
  case inr =>
    simp only [fail,uncurry,eval.query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [wt,Lemma_irPlanTypingSlot.store,pt,uncurry,eval.query.astep.lists.allocated,bind_ok]
  refine WorldEnded.after_writes ay pass ?_
  obtain ⟨zs,az,s3,out2⟩ := SlotsAt.write_bounded slots b.width live2 pass2 (v := rs)
    rep (by omega) layout.room bytes
  rcases out2 with ⟨rs1,wr,pr,live3,pass3⟩ | ⟨reason,fail,stop⟩
  case inr =>
    simp only [fail,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass2 az stop rfl
  simp only [wr,pr,uncurry,bind_ok]
  refine WorldEnded.after_writes az pass2 ?_
  obtain ⟨ws,aw,s4,out3⟩ := SlotsAt.write_bounded b.flags b.width live3 pass3 (v := fs)
    forced (by omega) layout.room layout.flags
  rcases out3 with ⟨fs1,wf,pf,live4,pass4⟩ | ⟨reason,fail,stop⟩
  case inr =>
    simp only [fail,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass3 aw stop rfl
  simp only [wf,pf,uncurry,bind_ok]
  refine WorldEnded.after_writes aw pass3 ?_
  have room := layout.room
  obtain ⟨_,pu,lu⟩ := Lemma.Link.gv_push_ok us thunk (by omega)
  obtain ⟨_,pv,lv⟩ := Lemma.Link.gv_push_ok rs rep (by omega)
  obtain ⟨_,pw,lw⟩ := Lemma.Link.gv_push_ok fs forced (by omega)
  rw [pt] at pu
  rw [pr] at pv
  rw [pf] at pw
  cases ok_injective pu
  cases ok_injective pv
  cases ok_injective pw
  have succ : rs1.val.length = rs.val.length + 1 := by simp [lv]
  exact b.conditions_loop rows slots live4 pass4 hS (A.next move known) layout items bytes
    (budget.move A.known.core move) cap.2.caps hnp hm (heapExtends_value move.step.heap hv) hts
    hue len (by simp [lu,hu,succ]) (by simp [lw,hf,succ]) enough (by omega) again
termination_by ts.length - rs.val.length

end Lemma.Ir.Execution
