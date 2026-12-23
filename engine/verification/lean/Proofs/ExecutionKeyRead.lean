module
public import Proofs.ExecutionGiven
public import Proofs.ExecutionUnitFrame
public import Proofs.Steps.StepKeyedLoop

/-! Storage of one row during the two scans of a keyed list. The forced
element contributes at most one place. A missing key stops at its frame,
before either buffer grows. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {memo : outcome.Memo} {bound count : Nat}

abbrev KeyReadCost (bound count : Nat) := KeyReadWrites count (Collection bound 0 8)

theorem KeyReadCost.layout {bits events}
    (record : KeyReadCost bound count events)
    (room : (count + 1) * 16 < 2 ^ (bits - 1))
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (items : 65536 * 8 < 2 ^ (bits - 1)) : Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | member cost => exact cost.layout cells (by omega)
  | place size len =>
    exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul (Nat.succ_le_succ len) size) room)
  | result size len =>
    exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul (Nat.succ_le_succ len.le) size) room)
  | append _ _ left right => exact left.append right

theorem OperandWrites.key {writes : List Event} (cost : OperandWrites writes) :
    KeyReadCost bound count writes := by
  cases cost with
  | empty => exact .empty
  | @read g _ size => exact .place (g := g) size (Nat.zero_le _)

theorem StrictHost.key_frame (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {i j : Usize} {p : outcome.Place}
    (ordinary : keyed.try_key_place directFrames ctx h i j () = ok (.Ok p,out,())) :
    ∃ writes, Collection bound 0 8 writes ∧ ∃ next,
      (keyed.try_key_place (cells.FrameBuffer.Blanket host) ctx h i j state = ok (.Ok p,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, keyed.try_key_place (cells.FrameBuffer.Blanket host) ctx h i j state =
        ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold keyed.try_key_place at ordinary ⊢
  obtain ⟨d,get,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨opt,defn,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  cases opt with
  | none => simp at ordinary
  | some defn' =>
    obtain ⟨label,pick,ordinary⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨expr,body,ordinary⟩ := (bind_eq_ok ..).mp ordinary
    cases expr with
    | none => simp at ordinary
    | some e =>
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
        Std.bind_assoc] at ordinary
      obtain ⟨⟨frame,dst⟩,create,after⟩ := (bind_eq_ok ..).mp ordinary
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at after
      cases ok_injective after
      obtain ⟨events,cost,next,attempt⟩ := b.collect.single (length := 0)
        (d := .FrameRoot i (some label)) width here paid trivial room small create
      refine ⟨_,cost,next,?_⟩
      rcases attempt with ⟨made,live',passed⟩ | ⟨reason,failed,stop⟩
      · exact .inl ⟨by simp only [bind_ok,get,defn,pick,body,cells.FrameBuffer.Blanket.frame,
          heap.Heap.try_frame,made,uncurry,core.result.Result.Insts.CoreOpsTry.branch],live',passed⟩
      · exact .inr ⟨reason,by simp only [bind_ok,get,defn,pick,body,cells.FrameBuffer.Blanket.frame,
          heap.Heap.try_frame,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,bind_tc_ok],stop⟩

private theorem key_loop {state : M} {prior : List Event} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {c : Ctx} {es : List Entry} (env : StepEnv ctx h c memo es)
    (small : h.cells.val.length ≤ bound)
    {i n j : Usize} {I : Instance} {D : Definition}
    (inst : InstanceRep ctx.program.exprs.nodes.val h i.val I)
    (defn : c.prog.definitions[I.definition]? = some D) (len : n.val = D.key.length)
    {pl : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome} {pp : List Place}
    (hist : KeyPrefix I D j.val pp)
    (related : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) pl.val pp)
    (size : os.val.length = j.val)
    {answer : core.result.Result steps_lists.KeyRead storage.Stop}
    (ordinary : steps_lists.key_read_loop directKeyFrames directKeyPlaces directKeyValues
      ctx.program ctx.annotations ctx.tables ctx.request h memo i pl () n os j =
      ok (answer,out,())) :
    ∃ writes, KeyReadCost bound n.val writes ∧ ∃ next,
      (steps_lists.key_read_loop (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket outcome.Outcome host)
        ctx.program ctx.annotations ctx.tables ctx.request h memo i pl state n os j =
          ok (answer,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps_lists.key_read_loop (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket outcome.Outcome host)
        ctx.program ctx.annotations ctx.tables ctx.request h memo i pl state n os j =
          ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.key_read_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [steps_lists.key_read_loop.body] at ordinary
  simp only [steps_lists.key_read_loop.body]
  by_cases more : j < n
  case neg =>
    simp [more] at ordinary
    exact ⟨[],.empty,state,.inl ⟨by simp [more,ordinary],by simpa using here,by simpa using paid⟩⟩
  have lt : j.val < n.val := by scalar_tac
  have key : j.val < D.key.length := by omega
  have pureCtx : PureEnv ctx h c :=
    ⟨env.1.1,env.2.1.1,env.2.1.2.2.1,env.2.2.2.1,env.2.2.2.2.2.2.2.1,env.2.2.2.2.2.2.2.2,
      env.2.1.2.2.2.2⟩
  simp only [more,ite_true,directKeyFrames,directKeyPlaces,directKeyValues] at ordinary ⊢
  rcases key_place_direct ctx h c i j I D pureCtx inst defn key with ⟨_,e,err⟩ | placed
  · simp [err] at ordinary
  obtain ⟨_,place,⟨q,h1⟩,rfl,md,found,_,same,rep⟩ := spec_imp_exists placed
  have room := (listRoom_of_env env).slack
  obtain ⟨frames,cost,s1,⟨made,ready,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
    b.key_frame width here paid (by omega) small place
  case inr =>
    refine ⟨_,.member cost,s1,.inr ⟨reason,?_,stop⟩⟩
    simp [failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [place,made,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
  have mem := (stepEnv_parts env).1
  obtain ⟨opt,fetch,hit⟩ := spec_imp_exists (get_found memo q mem.1.2)
  simp only [fetch,bind_ok] at ordinary ⊢
  cases opt with
  | none =>
    simp at ordinary
    exact ⟨_,.member cost,s1,.inl ⟨by simp [ordinary],ready,pass⟩⟩
  | some value =>
    obtain ⟨e,he,eq,_⟩ := hit value rfl
    have old := memo_frame_lt mem he
    rw [eq] at old
    have stable : h1 = h := by
      rcases same with eq | ⟨_,frame⟩
      · exact eq
      · change q.frame.val = h.cells.val.length at frame
        omega
    subst h1
    have nd := (env.2.2.2.2.1.planned.htyped.2.2 I.definition D defn).1.2.2.2.1
    have fit := hist.fit nd related
    have few : pl.val.length ≤ n.val := by
      obtain ⟨initial,ps,concat,limit,mapEq⟩ := hist
      have l := congrArg List.length mapEq
      simp only [List.length_map,List.length_take] at l
      rw [related.length_eq,concat,List.length_append]
      omega
    obtain ⟨g,s2,⟨pl',save,push,ready2,pass2⟩ | ⟨reason,failed,stop⟩⟩ :=
      SlotsAt.write b.reads (v := pl) width ready pass q (by omega)
    case inr =>
      refine ⟨_,.append (.member cost) (.place (g := g) b.placeSize few),s2,.inr ⟨reason,?_,?_⟩⟩
      · simp [failed,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rwa [← List.append_assoc]
    have first : KeyReadCost bound n.val (frames ++ g.push b.place.val pl.val.length) :=
      .append (.member cost) (.place b.placeSize few)
    have fits : n.val ≤ Usize.max := by scalar_tac
    obtain ⟨g',s3,⟨os',save',push',ready3,pass3⟩ | ⟨reason,failed,stop⟩⟩ :=
      SlotsAt.write b.outcomes (v := os) width ready2 pass2 value (by omega)
    case inr =>
      refine ⟨_,.append first (.result (g := g') b.valueSize (size.trans_lt lt)),s3,
        .inr ⟨reason,?_,?_⟩⟩
      · simp [save,failed,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rwa [← List.append_assoc,← List.append_assoc]
    have all : KeyReadCost bound n.val
        ((frames ++ g.push b.place.val pl.val.length) ++ g'.push b.value.val os.val.length) :=
      .append first (.result b.valueSize (size.trans_lt lt))
    obtain ⟨_,hp,hpl⟩ := spec_imp_exists (alloc.vec.Vec.push_spec pl q (by omega))
    obtain ⟨_,ho,hos⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os value (by omega))
    cases ok_injective (hp.symm.trans push)
    cases ok_injective (ho.symm.trans push')
    obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have hj : j'.val = j.val + 1 := by simpa using step
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, hp,ho,inc,save,save',
      bind_ok,uncurry] at ordinary ⊢
    have nextHist : KeyPrefix I D j'.val (pp ++ [⟨I.frame D.key[j.val],md.expr⟩]) := by
      rw [hj]
      exact hist.next (List.getElem?_eq_getElem key) (by simp [KdKeyPlace, found])
    obtain ⟨later,laterCost,next,run⟩ := key_loop b width ready3 pass3 env small inst defn len nextHist
      (by rw [hpl]; exact List.rel_append related (.cons rep .nil))
      (by rw [hos]; simp [size,hj]) ordinary
    refine ⟨_,.append all laterCost,next,?_⟩
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
    exact run
termination_by n.val - j.val
decreasing_by omega

theorem KeyReadCost.widen {writes limit} (cost : KeyReadCost bound count writes)
    (le : count ≤ limit) : KeyReadCost bound limit writes := by
  induction cost with
  | empty => exact .empty
  | member cost => exact .member cost
  | @place g _ _ size len => exact .place (g := g) size (len.trans le)
  | @result g _ _ size len => exact .result (g := g) size (len.trans_le le)
  | append _ _ left right => exact left.append right

theorem StrictHost.key_read (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {c : Ctx} {es : List Entry} (env : StepEnv ctx h c memo es)
    (small : h.cells.val.length ≤ bound)
    {i : Usize} {I : Instance} (inst : InstanceRep ctx.program.exprs.nodes.val h i.val I)
    {pl : alloc.vec.Vec outcome.Place} {pp : List Place}
    (related : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) pl.val pp)
    (few : pp.length ≤ 1) {kr : steps_lists.KeyRead}
    (ordinary : steps_lists.key_read directKeyFrames directKeyPlaces directKeyValues
      ctx h memo i pl () = ok (.Ok kr,out,())) :
    ∃ writes, KeyReadCost bound c.prog.maxKey writes ∧ ∃ next,
      (steps_lists.key_read (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket outcome.Outcome host)
        ctx h memo i pl state = ok (.Ok kr,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps_lists.key_read (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket outcome.Outcome host)
        ctx h memo i pl state = ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.key_read at ordinary ⊢
  rcases key_len_char ctx h c.prog env.1.1 i I inst with ⟨_,_,fail⟩ | ⟨D,defn,check⟩
  · simp [fail] at ordinary
  obtain ⟨n,read,len⟩ := spec_imp_exists check
  simp only [read,bind_ok] at ordinary ⊢
  have hist : KeyPrefix I D 0#usize.val pp := ⟨pp,[],by simp,few,by simp⟩
  obtain ⟨writes,cost,rest⟩ := key_loop b width here paid env small inst defn len hist
    related (by simp [alloc.vec.Vec.new]) ordinary
  exact ⟨writes,cost.widen (by rw [len]; exact QueryLists.key_le_kappa defn),rest⟩

theorem StrictHost.force_key (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {t : Usize} {f : reads.Forced} (ordinary : reads.force h memo t = ok f) :
    ∃ writes, OperandWrites writes ∧ ∃ next,
      (steps_lists.KeyBuffer.Blanket.force_key host state h memo t = ok (.Ok f,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps_lists.KeyBuffer.Blanket.force_key host state h memo t =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨writes,cost,next,run⟩ := b.argument_read width here paid ordinary
  refine ⟨_,cost,next,?_⟩
  rcases run with ⟨done,alive,pass⟩ | ⟨reason,fail,stop⟩
  · refine .inl ⟨?_,alive,pass⟩
    cases f <;> simp [steps_lists.KeyBuffer.Blanket.force_key,done,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  · exact .inr ⟨reason,by simp [steps_lists.KeyBuffer.Blanket.force_key,fail,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],stop⟩

theorem StrictHost.element_read (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {c : Ctx} {es : List Entry} (env : StepEnv ctx h c memo es)
    (small : h.cells.val.length ≤ bound)
    {v k : Usize} {x : Value} {ts : List Ir.Thunk}
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (rows : x.asList? = some ts) (index : k.val < ts.length)
    {er : steps_lists.ElementRead}
    (ordinary : steps_lists.try_element_read directElement ctx h memo v k () = ok (.Ok er,out,())) :
    ∃ writes, KeyReadCost bound c.prog.maxKey writes ∧ ∃ next,
      (steps_lists.try_element_read (steps_lists.KeyBuffer.Blanket host)
        ctx h memo v k state = ok (.Ok er,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps_lists.try_element_read (steps_lists.KeyBuffer.Blanket host)
        ctx h memo v k state = ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨source,read,kind⟩ := spec_imp_exists (element_source_char h v k x ts value rows index)
  unfold steps_lists.try_element_read at ordinary
  unfold steps_lists.try_element_read
  rcases kind with ⟨t,rfl,thunk⟩ | ⟨i,I,rfl,inst,_⟩
  · obtain ⟨got,_,_,⟨f,force⟩,_⟩ := helper_force ctx h c memo es t _ env.core thunk
    obtain ⟨first,cost,s1,⟨success,alive,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
      b.force_key width here paid force
    case inr =>
      refine ⟨_,cost.key,s1,.inr ⟨reason,?_,stop⟩⟩
      simp [read,failed,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [read,plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsKeyBuffer.force_key,
      force,success,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
    cases f with
    | Need p =>
      cases ok_injective ordinary
      exact ⟨_,cost.key,s1,.inl ⟨rfl,alive,pass⟩⟩
    | Got pl o =>
      obtain ⟨pp,o',rep,forces⟩ := got pl o force
      cases o with
      | Violation w =>
        cases ok_injective ordinary
        exact ⟨_,cost.key,s1,.inl ⟨rfl,alive,pass⟩⟩
      | Val id =>
        cases rep.2 with
        | @val _ y valRep =>
          by_cases isInst : ∃ I, y = .inst I
          case neg =>
            obtain ⟨_,get,rfl⟩ := spec_imp_exists
              (kd_instance_of_value_other h id y valRep (fun I eq => isInst ⟨I,eq⟩))
            simp [get] at ordinary
          obtain ⟨I,rfl⟩ := isInst
          obtain ⟨_,get,i,rfl,inst⟩ := spec_imp_exists (kd_instance_of_value_inst h id I valRep)
          have few := Forces.length_le forces
          rcases key_read_char env i I inst pl pp rep.1 few with ⟨_,_,fail⟩ | result
          · simp [get,fail] at ordinary
          obtain ⟨_,call,kr,dst,rfl,_⟩ := spec_imp_exists result
          obtain ⟨more,charge,next,attempt⟩ := b.key_read width alive pass env small inst rep.1 few call
          refine ⟨_,.append cost.key charge,next,?_⟩
          rw [← List.append_assoc]
          rcases attempt with ⟨made,ready,passed⟩ | ⟨reason,failed,stop⟩
          · cases kr <;>
              simp only [get,call,made,bind_ok,uncurry]
                at ordinary ⊢ <;>
              cases ok_injective ordinary <;> exact .inl ⟨rfl,ready,passed⟩
          · exact .inr ⟨reason,by simp [get,failed,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from],stop⟩
  · rcases key_read_char env i I inst (alloc.vec.Vec.new _) [] .nil (by simp) with
      ⟨_,_,fail⟩ | result
    · simp [read,fail] at ordinary
    obtain ⟨_,call,kr,dst,rfl,_⟩ := spec_imp_exists result
    obtain ⟨more,charge,next,attempt⟩ :=
      b.key_read width here paid env small inst (pp := []) .nil (by simp) call
    refine ⟨_,charge,next,?_⟩
    rcases attempt with ⟨made,ready,passed⟩ | ⟨reason,failed,stop⟩
    · cases kr <;>
        simp only [read,call,made,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          at ordinary ⊢ <;>
        cases ok_injective ordinary <;> exact .inl ⟨rfl,ready,passed⟩
    · exact .inr ⟨reason,by simp [read,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩

end Lemma.Ir.Execution
