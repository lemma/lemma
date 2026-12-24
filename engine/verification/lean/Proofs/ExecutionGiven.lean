module
public import Proofs.ExecutionStated
public import Proofs.ExecutionRatioRange
public import Proofs.ExecutionAmounts
public import Proofs.ExecutionPathCache
public import Proofs.ExecutionMeasuredInput
public import Proofs.Machine.Supplied
public import Proofs.Machine.NamedProof
public import Proofs.Machine.Env
public import Proofs.Steps.GivenOps
public import Proofs.TypeSound.P_TypedWF

/-! A bound argument bypasses request lookup. An unbound member can add
its key before it forwards a fallback or records a missing input. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {p : outcome.Place} {memo : outcome.Memo} {s : outcome.Stepped}
    {π : Place} {bound : Nat}

inductive GivenWrites (bound : Nat) : List Event → Prop where
  | empty : GivenWrites bound []
  | read {g : Growth} {stride : Nat} : stride ≤ 16 → GivenWrites bound (g.push stride 0)
  | key {writes} : Collection bound 0 8 writes → GivenWrites bound writes
  | present {n writes} : n ≤ bound + 1 → StrictWrites n 0 writes → GivenWrites bound writes
  | append {xs ys} : GivenWrites bound xs → GivenWrites bound ys → GivenWrites bound (xs ++ ys)

theorem GivenWrites.layout {bits events work}
    (record : GivenWrites bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | @read g stride size =>
    have r : JunctionWrites bound 1 (g.push stride 0) := .push size (by decide)
    exact r.layout le (by omega) (by omega) (by omega)
  | key charge => exact charge.layout (by omega) (by omega)
  | present few charge => exact charge.layout (work := work + 1) (by omega) (by omega) cells items
  | append _ _ x y => exact Addressable.append x y

inductive InputWrites (bound limit bits : Nat) : List Event → Prop where
  | localInput {writes} : GivenWrites bound writes → InputWrites bound limit bits writes
  | tree {writes} : TreeWrites limit writes → InputWrites bound limit bits writes
  | named {before after} : TreeWrites limit before → PathWrites (bound + 1) after →
      InputWrites bound limit bits (before ++ after)
  | shape {initial checks} : InputWrites bound limit bits initial → Addressable bits checks →
      InputWrites bound limit bits (initial ++ checks)
  | wrong {initial reported} : InputWrites bound limit bits initial →
      StrictWrites bound (6 * limit) reported → InputWrites bound limit bits (initial ++ reported)
  | supplied {initial delivery} : InputWrites bound limit bits initial → InputListCost limit delivery →
      InputWrites bound limit bits (initial ++ delivery)
  | ratio {initial delivery n} : InputWrites bound limit bits initial → n ≤ limit →
      RatioCost n delivery → InputWrites bound limit bits (initial ++ delivery)
  | measured {initial delivery} : InputWrites bound limit bits initial → bits = Usize.numBits →
      SuppliedUnitCost bits limit delivery → InputWrites bound limit bits (initial ++ delivery)
  | ratioRange {initial delivery} : InputWrites bound limit bits initial →
      RatioRangeCost limit delivery → InputWrites bound limit bits (initial ++ delivery)
  | rows {initial delivery} : InputWrites bound limit bits initial → RowCost limit delivery →
      InputWrites bound limit bits (initial ++ delivery)
  | route {initial visits} : InputWrites bound limit bits initial → RouteWrites limit (Collection limit 0 16) visits →
      InputWrites bound limit bits (initial ++ visits)

theorem InputWrites.layout {bits limit events work}
    (record : InputWrites bound limit bits events) (le : bound ≤ work) (fit : limit ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | shape _ checked previous => exact previous.append checked
  | wrong _ charge previous =>
    exact previous.append (charge.layout (work := work) le (by omega) (by omega) (by omega))
  | supplied _ charge previous => exact previous.append (input_list_layout charge fit cells items)
  | ratio _ few charge previous => exact previous.append (charge.layout (few.trans fit) cells items)
  | measured _ width charge previous =>
    exact previous.append (SuppliedUnitCost.layout charge width fit cells items)
  | ratioRange _ charge previous => exact previous.append (charge.layout fit cells items)
  | rows _ charge previous => exact previous.append (row_layout charge fit cells items)
  | route _ charge previous => exact previous.append (charge.layout fit cells items)
  | localInput charge => exact charge.layout le cells items
  | tree charge => exact charge.layout fit (by omega)
  | named charge more =>
    exact Addressable.append (charge.layout fit (by omega))
      (more.layout (work := work + 1) (by omega) cells)

inductive OperandWrites : List Event → Prop where
  | empty : OperandWrites []
  | read {g : Growth} {stride : Nat} : stride ≤ 16 → OperandWrites (g.push stride 0)

theorem OperandWrites.given {writes : List Event} (cost : OperandWrites writes) :
    GivenWrites bound writes := by
  cases cost with
  | empty => exact .empty
  | @read g _ size => exact .read (g := g) size

def Forwarded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (attempt : Result (core.result.Result outcome.Stepped storage.Stop × M))
    (s : outcome.Stepped) : Prop :=
  ∃ writes, OperandWrites writes ∧ ∃ next,
    (attempt = ok (.Ok s,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason, attempt = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason

private theorem pass_read (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (call : reads.pass memo p = ok s) :
    Forwarded m live prior (steps.try_pass host memo p true state) s := by
  unfold reads.pass reads.pass_with_reads at call
  obtain ⟨o,get,call⟩ := (bind_eq_ok ..).mp call
  simp only [steps.try_pass,reads.pass_with_reads,get,bind_ok,Bool.false_eq_true,ite_false]
  cases o with
  | none =>
    cases ok_injective call
    exact ⟨_,.empty,state,.inl ⟨by simp,by simpa using here,by simpa⟩⟩
  | some value =>
    simp only [ite_true] at call ⊢
    obtain ⟨reads,put,call⟩ := (bind_eq_ok ..).mp call
    cases ok_injective call
    change (alloc.vec.Vec.new _).push p = ok reads at put
    obtain ⟨g,observed⟩ := b.reads (alloc.vec.Vec.new _) here
    obtain ⟨⟨decision,next,row⟩,append,status⟩ :=
      spec_imp_exists (Growth.append_checked observed p here paid width (by
        change 0 < Usize.max
        scalar_tac))
    refine ⟨_,.read (g := g) b.placeSize,next,?_⟩
    dsimp only at status
    cases decision with
    | Ok i =>
      obtain ⟨_,pushed,alive,pass,_⟩ := status
      rw [put] at pushed
      cases ok_injective pushed
      exact .inl ⟨by simp [append,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩
    | Err reason =>
      obtain ⟨kind,rfl,failed⟩ := status
      have denial := failed []
      rw [List.append_nil] at denial
      exact .inr ⟨reason,by simp [append,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],growthStop_of kind denial⟩

theorem StrictHost.argument_read (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {t : Usize} {f : reads.Forced} (force : reads.force h memo t = ok f) :
    Forwarded m live prior (steps.try_force host h memo t state)
      (match f with | .Got v o => .Done v o | .Need q => .Need q 0#usize) := by
  unfold reads.force at force
  obtain ⟨r,read,force⟩ := (bind_eq_ok ..).mp force
  simp only [steps.try_force,read,bind_ok]
  cases r with
  | Ok value =>
    cases ok_injective force
    exact ⟨_,.empty,state,.inl ⟨rfl,by simpa using here,by simpa⟩⟩
  | Err operand =>
    apply pass_read b width here paid
    obtain ⟨o,get,force⟩ := (bind_eq_ok ..).mp force
    simp only [reads.pass,reads.pass_with_reads,get,bind_ok,ite_true]
    cases o with
    | none => cases ok_injective force; rfl
    | some o =>
      obtain ⟨v,push,force⟩ := (bind_eq_ok ..).mp force
      cases ok_injective force
      simp only [push,bind_ok]

variable {l : Nat} {lu : Usize} {fb : Option Usize}

private abbrev checkedInput (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap)
    (p : outcome.Place) (lu : Usize) (fb : Option Usize) (state : M) :=
  given.input (given.InputKey.Blanket host) ctx h p (lu,fb) state

private abbrev directInput (ctx : context.Ctx) (h : heap.Heap)
    (p : outcome.Place) (lu : Usize) (fb : Option Usize) :=
  given.input plan.occurrences.Direct.Insts.Lemma_irEvalGivenInputKey ctx h p (lu,fb) ()

/-- A supplied value already has its key in the heap. It enters the path
walk on the original heap, with no change to the host history. -/
theorem supplied_key (host : storage.Storage M) {rv : Usize}
    (found : paths.supplied_value ctx h p lu = ok (some rv)) :
    ∃ inst, given.input (given.InputKey.Blanket host) ctx h p (lu,fb) state = ok (.Ok (.Supplied inst rv),h,state) := by
  unfold paths.supplied_value at found
  obtain ⟨inst,read,found⟩ := (bind_eq_ok ..).mp found
  obtain ⟨arg,argument,found⟩ := (bind_eq_ok ..).mp found
  cases arg with
  | some t => simp [core.option.Option.is_some] at found
  | none =>
    simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at found
    obtain ⟨base,path,found⟩ := (bind_eq_ok ..).mp found
    obtain ⟨hit,find,found⟩ := (bind_eq_ok ..).mp found
    cases hit with
    | none => simp at found
    | some key =>
      change ctx.request.lookup key = ok (some rv) at found
      have reuse : h.try_path_push host base (.Label lu) state = ok (.Ok key,h,state) := by
        unfold heap.Heap.try_path_push heap.Heap.try_bare
        rw [find,bind_ok]
      exact ⟨inst,by simp [given.input,read,argument,path,
        given.InputKey.Blanket.member_key,reuse,found,uncurry,core.result.Result.Insts.CoreOpsTry.branch]⟩

private theorem unsupplied_key (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p π)
    (hl : NatRep lu l) (room : h.cells.val.length + 2 ≤ Usize.max) (small : CellsSmall h)
    (absent : π.frame.instance.argument l ≠ none ∨
      c.req (π.frame.instance.path ++ [.label l]) = none) :
    ∃ writes, GivenWrites h.cells.val.length writes ∧ ∃ next,
      (∃ i mid, checkedInput host ctx h p lu fb state = ok (.Ok i,mid,next) ∧
        directInput ctx h p lu fb = ok (.Ok i,mid,()) ∧ (∀ a v, i ≠ .Supplied a v) ∧
        HeapExtends h mid ∧ WfHeap ctx.program.exprs.nodes.val mid ∧
        mid.cells.val.length ≤ h.cells.val.length + 1 ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, checkedInput host ctx h p lu fb state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  obtain ⟨inst,read,hinst⟩ := s1_spec_exists (gv_frame_instance operand.1)
  obtain ⟨arg,argument,ha⟩ := s1_spec_exists (gv_instance_argument hinst lu)
  simp only [checkedInput,directInput,given.input,uncurry_apply_pair,read,argument,bind_ok]
  cases arg with
  | some t =>
    exact ⟨_,.empty,state,.inl ⟨.Argument t,h,rfl,rfl,by simp,heapExtends_refl _,valid,
      by omega,by simpa using here,by simpa using paid⟩⟩
  | none =>
    have noArg : π.frame.instance.argument l = none := by rw [← hl.1]; exact ha
    have noValue := absent.resolve_left (not_not.mpr noArg)
    obtain ⟨base,path,hbase⟩ := s1_spec_exists (gv_instance_path hinst)
    obtain ⟨key,mid,push,ext,len,_,valid',rep,_⟩ :=
      gv_path_push_small (Lemma.Machine.gvInternAt_of wf.1.1) valid room hbase
        (show SegRep (.Label lu) (.label l) from hl) small
    obtain ⟨result,lookup,status⟩ := s1_spec_exists
      (given_request_lookup valid' (gv_requestRep_ext ext env.2.2.1) rep)
    have empty : result = none := by
      rcases status with ⟨rfl,_⟩ | ⟨_,_,_,_,someValue⟩
      · rfl
      · rw [noValue] at someValue
        contradiction
    subst result
    obtain ⟨writes,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length) (d := .PathPush base (.Label lu)) width here paid
      trivial room le_rfl push
    refine ⟨_,.key charge,next,?_⟩
    rcases call with ⟨run,alive,pass⟩ | ⟨reason,run,denied⟩
    · refine .inl ⟨match fb with | none => .Missing | some e => .Fallback {p with expr := e},
        mid,?_,?_,?_,ext,valid',len,alive,pass⟩
      all_goals cases fb <;> simp [path,given.InputKey.Blanket.member_key,heap.Heap.try_path_push,
        plan.occurrences.Direct.Insts.Lemma_irEvalGivenInputKey.member_key,
        run,push,lookup,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · refine .inr ⟨reason,?_,denied⟩
      simp [path,given.InputKey.Blanket.member_key,heap.Heap.try_path_push,
        run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

private theorem supplied_room_ok {known : given.KnownPaths} {amounts : Slice Usize} {u : Unit}
    (call : paths.supplied_room ctx h known amounts = ok (.Ok u)) : HeapStepRoom h ∧
      paths.reads_room ctx known amounts = ok (.Ok u) := by
  obtain ⟨r,step,post⟩ := s1_spec_exists (Lemma.Machine.room_spec h.cells.len)
  cases r with
  | Err reason =>
    simp [paths.supplied_room,step,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err] at call
  | Ok granted =>
    have : h.cells.len.val ≤ heapRoom := post
    refine ⟨by simpa [HeapStepRoom] using this,?_⟩
    simpa [paths.supplied_room,step,core.result.Result.Insts.CoreOpsTry.branch] using call

/-- A local input never visits the named path table. Both evaluation and
search read the same argument, fallback or missing key on the same host. -/
theorem StrictHost.local_given (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    {pending : stacks.Pending} (operand : PlaceRep ctx.program.exprs.nodes.val h pending.place π)
    (hl : NatRep lu l) (room : h.cells.val.length + 5 ≤ Usize.max) (small : CellsSmall h)
    (meaning : π.frame.instance.argument l ≠ none ∨
      c.req (π.frame.instance.path ++ [.label l]) = none)
    {known : given.KnownPaths}
    (direct : given.step_given ctx h memo pending.place (lu,fb) pending.cursor known = ok (s,out)) :
    let both := fun r dst next =>
      (∀ np : paths.NamedPaths, np.try_given host ctx h memo pending (lu,fb) state =
        ok (r,np,dst,next)) ∧
      paths.try_known_given host ctx h memo pending (lu,fb) known state = ok (r,dst,next)
    ∃ writes, GivenWrites h.cells.val.length writes ∧ ∃ next,
      (both (.Ok s) out next ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, both (.Err reason) partialHeap next ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
    have valid := wf.2.2.1
    dsimp only
    obtain ⟨before,first,midState,⟨i,mid,read,plain,notSupplied,ext,valid',len,alive,pass⟩ |
        ⟨reason,read,denied⟩⟩ :=
      unsupplied_key (fb := fb) b width here paid env wf operand hl (by omega) small meaning
    case inr =>
      refine ⟨_,first,midState,.inr ⟨reason,h,?_,heapExtends_refl _,valid,denied⟩⟩
      unfold checkedInput at read
      simp [paths.NamedPaths.try_given,paths.try_known_given,read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    unfold checkedInput at read
    unfold directInput at plain
    simp only [given.step_given,plain,bind_ok,uncurry] at direct
    simp only [paths.NamedPaths.try_given,paths.try_known_given,read,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases i with
    | Supplied a v => exact (notSupplied a v rfl).elim
    | Argument t =>
      obtain ⟨f,force,done⟩ := (bind_eq_ok ..).mp direct
      obtain ⟨_,cost,next,run⟩ :=
        b.argument_read width alive pass force
      refine ⟨_,first.append cost.given,next,?_⟩
      rw [← List.append_assoc]
      cases f <;> cases ok_injective done <;>
        rcases run with ⟨call,current,passed⟩ | ⟨reason,call,stop⟩
      all_goals first
        | exact .inl ⟨by simp [call,uncurry],current,passed⟩
        | exact .inr ⟨reason,out,by simp [call,uncurry],ext,valid',stop⟩
    | Fallback q =>
      obtain ⟨s,forward,done⟩ := (bind_eq_ok ..).mp direct
      cases ok_injective done
      obtain ⟨_,cost,next,run⟩ := pass_read b width alive pass forward
      refine ⟨_,first.append cost.given,next,?_⟩
      rw [← List.append_assoc]
      rcases run with ⟨call,current,passed⟩ | ⟨reason,call,stop⟩
      · exact .inl ⟨by simp [call,uncurry],current,passed⟩
      · exact .inr ⟨reason,out,by simp [call,uncurry],ext,valid',stop⟩
    | Missing =>
      obtain ⟨⟨answer,dst⟩,raise,done⟩ := (bind_eq_ok ..).mp direct
      cases ok_injective done
      obtain ⟨_,cost,next,run⟩ := b.raise_single width alive pass
        (Lemma.Machine.ctxRep_mono ext wf env) (Lemma.Machine.wfCtx_mono ext valid' wf)
        (heapExtends_frame ext operand.1) (by omega) .present raise
      refine ⟨_,first.append (.present len cost),next,?_⟩
      rw [← List.append_assoc]
      rcases run with ⟨call,current,passed⟩ | ⟨reason,partialHeap,call,extra,valid'',stop⟩
      · exact .inl ⟨by simp [call,uncurry],current,passed⟩
      · refine .inr ⟨reason,partialHeap,?_,heapExtends_trans ext extra,valid'',stop⟩
        simp [call,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

/-- Reading a shaped value extends any already-paid path prefix. The
evaluation stack and a search with known paths share the delivery proof. -/
theorem StrictHost.deliver (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {es : List Entry} (model : StepEnvCore ctx h c memo es)
    (pendingOk : PendingOk c (Memo.ofEntries es)) (stored : (es.map (·.place)).Nodup)
    {limit : Nat} (program : planWork c.prog c.ann ≤ limit)
    (requestIndex : c.requestIndex ≤ limit) (room : HeapStepRoom h) (small : CellsSmall h)
    {Φ : Frame} {D : Definition} {decl : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some decl)
    {value : ReqVal} (lookup : c.req (Φ.instance.path ++ [.label l]) = some value)
    {rv : Usize} {raw : request.ReqVal} (atIndex : ctx.request.values.val[rv.val]? = some raw)
    (rep : ReqValRep ctx.request.values.val h rv.val value) (fit : ReqStepRoom value)
    (heapBound : h.cells.val.length + value.cost + captureCells c.prog Φ.instance l value ≤ limit)
    {member : given.Sup} (source : SupRep ctx.program.exprs.nodes.val h member Φ Φ.instance l decl.ty)
    (shape : Shape c Φ.instance.definition l decl.ty value)
    {kn : given.KnownPaths}
    (routes : KnownRep ctx.program.exprs.nodes.val h c (Memo.ofEntries es)
      (Shape c Φ.instance.definition l decl.ty value) kn value)
    (reads : Lemma.Machine.ReadBudget h kn value) {cursor : Usize}
    (ordinary : given.reads_top ctx h memo kn member rv cursor = ok (s,out)) :
    let run := paths.try_read_supplied host ⟨ctx,memo,kn,member⟩ h raw cursor state
    ∃ writes, (∀ base previous, InputWrites base limit m.bits previous →
      InputWrites base limit m.bits (previous ++ writes)) ∧ ∃ next,
      (run = ok (.Ok s,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, run = ok (.Err reason,part,next) ∧ HeapExtends h part ∧
        WfHeap ctx.program.exprs.nodes.val part ∧ GrowthStop m (prior ++ writes) reason := by
  have namedValue : value.Named := (model.2.2.1.2.2.1.2 _ _ lookup).2
  have typed := source.2.2.2.2.2
  dsimp only
  simp only [paths.try_read_supplied,core.result.Result.Insts.CoreOpsTry.branch]
  by_cases rows : ∃ n, raw = .Rows n
  · obtain ⟨n,rfl⟩ := rows
    obtain ⟨_,charge,t,attempt⟩ := b.supplied_rows width here paid model
      small ⟨D,decl,hD,hm⟩ room heapBound source rep fit shape atIndex kn cursor
    rcases attempt with ⟨id,dst,inserted,valueEq,active,granted⟩ |
        ⟨why,part,denied,grows,wf',stop⟩
    · rw [valueEq] at ordinary
      cases ok_injective ordinary
      refine ⟨_,(fun _ _ start => start.rows charge),t,.inl ⟨?_,active,granted⟩⟩
      simp [inserted,uncurry]
    · refine ⟨_,(fun _ _ start => start.rows charge),t,.inr ⟨why,part,?_,
        grows,wf',?_⟩⟩
      · simp [denied,uncurry,WorldId.from_err]
      · exact stop
  have heapBound : h.cells.val.length + value.cost ≤ limit := by omega
  by_cases ratio : ∃ n u, raw = .Ratio n u
  · obtain ⟨n,u,rfl⟩ := ratio
    obtain ⟨good,readRatio⟩ :=
      ratio_input (known := kn) (memo := memo) typed rep
        shape atIndex cursor
    have enough := room.slack
    obtain ⟨ratioOut,dst,_,direct,_⟩ := gvr_ratio (u := u) gvRatioUnitSize_proof
      model source good rfl (by omega) small
    rw [readRatio,direct] at ordinary
    cases ok_injective ordinary
    obtain ⟨_,charge,t,report⟩ := b.supplied_ratio width here paid
      model.1 model.2.1 source.1 (by omega) good direct
    refine ⟨_,(fun _ _ start => start.ratio (by omega) charge),t,?_⟩
    rcases report with ⟨made,active,grants⟩ | ⟨why,part,denied,grows,wf',stop⟩
    · refine .inl ⟨?_,active,grants⟩
      simp [made,uncurry]
    · refine .inr ⟨why,part,?_,grows,wf',?_⟩
      · simp [denied,uncurry,WorldId.from_err]
      · exact stop
  by_cases interval : ∃ a b, raw = .Range a b ∧
      member.ty = .Elem (.Range (.Measure .Ratio))
  · obtain ⟨a,d,rfl,ty⟩ := interval
    have enough := room.slack
    have direct := ordinary
    obtain ⟨o,rfl,_,cost,t,response⟩ := b.ratio_range width here paid
      model source small (by omega) heapBound ty
      rep shape atIndex direct
    refine ⟨_,(fun _ _ start => start.ratioRange cost),t,?_⟩
    rcases response with ⟨made,active,grants⟩ | ⟨why,part,denied,grows,wf',stop⟩
    · refine .inl ⟨?_,active,grants⟩
      simp [given.Sup.ratio_range,ty,made,uncurry]
    · refine .inr ⟨why,part,?_,grows,wf',?_⟩
      · simp [given.Sup.ratio_range,ty,denied,uncurry,
          WorldId.from_err]
      · exact stop
  have otherRange : ∀ a d, raw = .Range a d → member.ratio_range = ok false := by
    intro a d eq
    have diff := fun ty => interval ⟨a,d,eq,ty⟩
    unfold given.Sup.ratio_range
    cases ty : member.ty <;> try rfl
    rename_i e
    cases e <;> try rfl
    rename_i r
    cases r <;> try rfl
    rename_i unit
    cases unit <;> first | rfl | exact absurd ty diff
  have dispatch := b.input width here paid model small
    room heapBound source ⟨D,decl,hD,hm⟩
    rep fit shape atIndex lookup requestIndex
    routes rows ratio interval cursor
  rcases dispatch with ⟨items,rfl,selected,_,cost,t,response⟩ | ⟨normal,dispatch⟩
  · rcases response with ⟨o,dst,inserted,valueEq,active,granted⟩ |
        ⟨why,part,denied,grows,wf',stop⟩
    · rw [valueEq] at ordinary
      cases ok_injective ordinary
      refine ⟨_,(fun _ _ start => start.supplied cost),t,.inl ⟨?_,active,granted⟩⟩
      simp [selected,inserted,uncurry]
    · refine ⟨_,(fun _ _ start => start.supplied cost),t,.inr ⟨why,part,?_,
        grows,wf',?_⟩⟩
      · simp [selected,denied,uncurry,WorldId.from_err]
      · exact stop
  rcases dispatch with ⟨kind,other⟩ | ⟨_,cost,t,result⟩
  · have direct := ordinary
    obtain ⟨ns,counts,cap⟩ := reads
    have setup := model.2.2.2.2.1
    have measured : MeasuredEnv ⟨ctx,memo,kn,member⟩ h c es Φ l decl.ty limit :=
      ⟨model,pendingOk,stored,program,⟨D,decl,hD,hm⟩,
        setup.planned.htyped.member_wf (l := l) (by simp [Program.memberTy,hD,hm]),
        source,small⟩
    obtain ⟨_,charge,t,report⟩ := b.measured_input width here paid measured
      kind atIndex rep shape routes fit
      namedValue counts cap room heapBound direct
    refine ⟨_,(fun _ _ start => start.measured width charge),t,?_⟩
    rcases report with ⟨made,active,grants⟩ | ⟨why,part,denied,grows,wf',stop⟩
    · refine .inl ⟨?_,active,grants⟩
      cases raw
      case Rows => exact (rows ⟨_,rfl⟩).elim
      case Ratio => exact (ratio ⟨_,_,rfl⟩).elim
      case List items => simp [other,made,uncurry,normal items rfl]
      case Range a d => simp [other,made,uncurry,otherRange a d rfl]
      all_goals simp [other,made,uncurry]
    · refine .inr ⟨why,part,?_,grows,wf',?_⟩
      · cases raw
        case Rows => exact (rows ⟨_,rfl⟩).elim
        case Ratio => exact (ratio ⟨_,_,rfl⟩).elim
        case List items => simp [other,denied,uncurry,normal items rfl]
        case Range a d => simp [other,denied,uncurry,otherRange a d rfl]
        all_goals simp [other,denied,uncurry]
      · exact stop
  rcases result with ⟨id,dst,inserted,valueEq,active,granted⟩ |
      ⟨why,part,denied,grows,wf',stop⟩
  · rw [valueEq] at ordinary
    cases ok_injective ordinary
    refine ⟨_,(fun _ _ start => start.supplied cost),t,.inl ⟨?_,active,granted⟩⟩
    cases raw
    case Rows => exact (rows ⟨_,rfl⟩).elim
    case Ratio => exact (ratio ⟨_,_,rfl⟩).elim
    case List items => simp [inserted,uncurry,normal items rfl]
    case Range a d => simp [inserted,uncurry,otherRange a d rfl]
    all_goals simp [inserted,uncurry]
  · refine ⟨_,(fun _ _ start => start.supplied cost),t, .inr ⟨why,part,?_,
      grows,wf',?_⟩⟩
    · cases raw
      case Rows => exact (rows ⟨_,rfl⟩).elim
      case Ratio => exact (ratio ⟨_,_,rfl⟩).elim
      case List items => simp [denied,uncurry,WorldId.from_err,normal items rfl]
      case Range a d => simp [denied,uncurry,WorldId.from_err,otherRange a d rfl]
      all_goals simp [denied,uncurry,WorldId.from_err]
    · exact stop

/-- The selected input is shared with the direct step. A supplied value
continues on its existing named-path walk, including any stop from that
walk. Only the remaining cases may need space to resolve the input. -/
theorem StrictHost.given_step (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {es : List Entry} (model : StepEnvCore ctx h c memo es)
    (pendingOk : PendingOk c (Memo.ofEntries es)) (stored : (es.map (·.place)).Nodup)
    {seen : Memo} {reads : List Place} {result : Outcome} (rule : Step c seen π reads result)
    {pending : stacks.Pending} {np named : paths.NamedPaths}
    (agree : Encode.CtxAgree ctx c.prog c.ann)
    (cached : ∃ ps, PathsSpec.PathsInv ctx h c np.paths ps)
    (hle : (Memo.ofEntries es).Le seen)
    (foundRep : ∃ qs As, Lemma.Machine.FoundRep ctx.program.exprs.nodes.val h c
      (Memo.ofEntries es) np.index np.found.val qs As)
    (heapSpace : HeapStepRoom h)
    {keep : Bool} {r : core.result.Result outcome.Stepped storage.Stop}
    (operand : PlaceRep ctx.program.exprs.nodes.val h pending.place π)
    (hl : NatRep lu l) {fallback : Option Expr} (form : π.expr = .given l fallback)
    {limit : Nat} (supply : suppliedCost c π ≤ limit)
    (le : h.cells.val.length ≤ limit)
    (routeRoom : h.cells.val.length + suppliedCost c π + c.requestPaths ≤
      limit + np.found.val.length)
    (requestIndex : c.requestIndex ≤ limit) (program : planWork c.prog c.ann ≤ limit)
    (room : h.cells.val.length + 5 ≤ Usize.max) (small : CellsSmall h)
    (node : ctx.program.exprs.nodes.val[pending.place.expr.val]? = some (.Given lu fb))
    (ordinary : np.step ctx h memo pending.place pending.cursor keep = ok (r,named,out)) :
    let attempt := np.try_given host ctx h memo pending (lu,fb) state
    ∃ writes, InputWrites h.cells.val.length limit m.bits writes ∧ ∃ next,
      (attempt = ok (r,named,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap cache, attempt = ok (.Err reason,cache,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have env := model.1
  have wf := model.2.1
  have valid := wf.2.2.1
  obtain ⟨o,found,meaning⟩ := Lemma.Machine.supplied_value_ok env valid operand hl
  unfold paths.NamedPaths.step at ordinary
  simp only [vec_index_ok node,found,bind_ok] at ordinary
  dsimp only
  cases o with
  | some rv =>
    obtain ⟨inst,read⟩ := supplied_key (state := state) (fb := fb) host found
    obtain ⟨free,value,key,lookup,rep,path,readIndex⟩ := meaning
    have budget : value.cost ≤ limit := by
      simp [suppliedCost,form,lookup] at supply
      omega
    obtain ⟨decision,roomCheck,ordinary⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨_,cost,next,run⟩ := b.tree_room width here paid rep budget roomCheck
    rcases run with ⟨checked,alive,passed⟩ | ⟨reason,checked,stop⟩
    · cases decision with
      | Ok u =>
        obtain ⟨_,direct,fit⟩ := spec_imp_exists (Lemma.Machine.tree_room_spec rep)
        rw [roomCheck] at direct
        cases ok_injective direct
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ordinary
        obtain ⟨am,collect,ordinary⟩ := (bind_eq_ok ..).mp ordinary
        obtain ⟨_,more,t,response⟩ := b.amount_ids width alive passed rep fit budget collect
        rcases response with ⟨ids,current,paid'⟩ | ⟨reason,ids,stop⟩
        · obtain ⟨ps,inv⟩ := cached
          obtain ⟨empty,create,base⟩ := Lemma.Machine.KnownBase.new (c := c) (heap := h)
          obtain ⟨_,pathsCost,u,dst,known,walk⟩ := b.resolve_amounts current paid'
            ⟨valid,agree,env.2.2.1⟩ inv base (by omega) rep fit collect
          rcases walk with ⟨run,plain,names,ready,pass⟩ | ⟨reason,run,denied⟩
          · have memberStep : Step c seen ⟨π.frame,.given l fallback⟩ reads result := by
              rw [← form]; exact rule
            obtain ⟨D,decl,hD,hm,reference⟩ := Lemma.Machine.step_supplied_inv free lookup memberStep
            have namedValue : value.Named := (model.2.2.1.2.2.1.2 _ _ lookup).2
            obtain ⟨member,raw,shaped,getMember,atIndex,frame,typed,inspect,shape⟩ :=
              Lemma.Machine.shape_of_member_checked model operand.1
              hl.1 hD hm rep namedValue (names.rep (F := False) id)
            obtain ⟨_,checks,endState,inspection⟩ :=
              inspect.observed b.dimension model.2.2.1.2.2.2.1 fit ready pass
            have start := InputWrites.shape (.named (cost.append more) pathsCost) checks
            rcases inspection with ⟨test,active,kept⟩ | ⟨why,test,stop⟩
            · simp only [create,plain,bind_ok,uncurry] at ordinary
              have validShape : given.shape_of_member ctx h pending.place.frame lu rv known =
                  ok shaped := by
                simp [given.shape_of_member,getMember,vec_index_ok atIndex,given.shape_top,
                  inspect.direct,given.direct_shape,uncurry]
              obtain ⟨qs,As,hF⟩ := foundRep
              obtain ⟨initial,cache,table,first,walked,valid0,shape0,answer,dst',heap',directValue,
                routes,extended,well,retain,_,fresh,_,hFresh,_,_,_,resolved⟩ := Lemma.Machine.known_value_ok model heapSpace inv hF
                (place := pending.place) operand.1 hl.1 free hD hm lookup rep fit collect hle memberStep
              rw [create] at first
              cases ok_injective first
              rw [plain] at walked
              cases ok_injective walked
              rw [validShape] at shape0
              cases ok_injective shape0
              simp only [validShape,bind_ok,directValue,uncurry] at ordinary
              obtain ⟨⟨step,endHeap⟩,remaining,finish⟩ := (bind_eq_ok ..).mp ordinary
              cases ok_injective finish
              obtain ⟨next,⟨call,routeEvents,steps,activeRoute,passed'⟩ | ⟨reason,held,partialHeap,call,
                ⟨_,steps,stop⟩,ext,wf'⟩⟩ :=
                routes (checkedRoutes b width _ _ _ le) (state := endState)
                  (checkedFind b width _ _ _ le) le (by dsimp only; omega)
                  ⟨[],.empty,by simpa using active,by simpa using kept⟩
              · have pathPaid := start.route steps
                simp only [paths.NamedPaths.try_given,read,uncurry,bind_ok,checked,ids,create,run,getMember,vec_index_ok atIndex,test,call,
                  core.result.Result.Insts.CoreOpsTry.branch]
                cases answer with
                | Err missing =>
                  simp [paths.NamedPaths.step_supplied] at remaining
                  obtain ⟨rfl,rfl⟩ := remaining
                  exact ⟨_,pathPaid,next,.inl ⟨rfl,by simpa only [List.append_assoc] using And.intro activeRoute passed'⟩⟩
                | Ok kn =>
                simp only [paths.NamedPaths.step_supplied,uncurry_apply_pair] at remaining
                obtain ⟨checkedRoom,allowed,remaining⟩ := (bind_eq_ok ..).mp remaining
                simp only [allowed,bind_ok]
                cases checkedRoom with
                | Err reason =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err] at remaining
                  obtain ⟨rfl,rfl⟩ := remaining
                  refine ⟨_,pathPaid,next,.inl ⟨?_,by simpa only [List.append_assoc] using And.intro activeRoute passed'⟩⟩
                  simp [WorldId.from_err]
                | Ok passRoom =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at remaining ⊢
                cases shaped with
                | false =>
                  have unchanged : kn = known ∧ heap' = h := by
                    simp [paths.NamedPaths.known_value,paths.NamedPaths.try_known_value,uncurry] at directValue
                    exact ⟨directValue.1.symm,directValue.2.2.symm⟩
                  obtain ⟨rfl,rfl⟩ := unchanged
                  obtain ⟨src,_,which,directStep⟩ :=
                    Lemma.Machine.supplied_step model operand hl hD hm free lookup path readIndex fb
                      pending.cursor kn
                  rw [getMember] at which
                  cases ok_injective which
                  obtain ⟨⟨step,dst⟩,direct,endStep⟩ := (bind_eq_ok ..).mp remaining
                  simp [uncurry] at endStep
                  obtain ⟨rfl,rfl⟩ := endStep
                  rw [directStep] at direct
                  simp only [given.reads_top,vec_index_ok atIndex,bind_ok,given.shape_top,inspect.direct,
                    uncurry_apply_pair,given.direct_shape,Bool.false_eq_true,ite_false,
                    given.wrong,copy_ty_ok,frame] at direct
                  obtain ⟨⟨reported,dest⟩,raise,finish⟩ := (bind_eq_ok ..).mp direct
                  simp [uncurry] at finish
                  obtain ⟨rfl,rfl⟩ := finish
                  have setup := model.2.2.2.2.1
                  have wellformed : decl.ty.WF c.prog π.frame.instance.definition :=
                    setup.planned.htyped.member_wf (l := l) (by simp [Program.memberTy,hD,hm])
                  obtain ⟨_,charge,t,report⟩ := b.raise_single width activeRoute passed' model.1 model.2.1
                    operand.1 (by omega) (.shape setup program typed wellformed) raise
                  refine ⟨_,pathPaid.wrong charge,t,?_⟩
                  rcases report with ⟨made,grants⟩ | ⟨why,partialHeap,denied,ext,wf',stop⟩
                  · refine .inl ⟨?_,by simpa only [List.append_assoc] using grants⟩
                    simp [given.try_wrong,frame,made,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
                  · refine .inr ⟨why,partialHeap,named,?_,ext,wf',?_⟩
                    · simp [given.try_wrong,frame,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                        WorldId.from_err]
                    · simpa only [List.append_assoc] using stop
                | true =>
                have heapBound : heap'.cells.val.length + value.cost +
                    captureCells c.prog π.frame.instance l value ≤ limit := by
                  simp [suppliedCost,form,lookup] at routeRoom
                  have few := hFresh.length_le well model.2.2.1.2.2.1
                  have grows := resolved.1
                  omega
                have atReturn := ga_stepEnv_ext model extended well
                obtain ⟨src,source,which,directStep⟩ :=
                  Lemma.Machine.supplied_step atReturn (heapExtends_place extended operand)
                    hl hD hm free lookup (gv_pathRep_ext extended path) readIndex fb pending.cursor kn
                rw [Lemma.Machine.supplied_member_ext operand.1 extended,getMember] at which
                cases ok_injective which
                simp only [ite_true]
                obtain ⟨⟨step,dst⟩,direct,endStep⟩ := (bind_eq_ok ..).mp remaining
                simp [uncurry] at endStep
                obtain ⟨rfl,rfl⟩ := endStep
                rw [directStep] at direct
                obtain ⟨checkedReads,readRun,post⟩ := Lemma.Machine.reads_room_budget well
                  (gv_reqValRep_ext extended rep) fit collect resolved.2.1 hle (refReads := reads)
                  (fun shaped ns known => Lemma.Machine.readsSup_pathsRead reference shaped known)
                rw [(supplied_room_ok allowed).2] at readRun
                cases ok_injective readRun
                obtain ⟨_,charge,t,report⟩ := b.deliver width activeRoute passed' atReturn
                  pendingOk stored program requestIndex (supplied_room_ok allowed).1 (retain small)
                  hD hm lookup atIndex (gv_reqValRep_ext extended rep) fit heapBound source
                  (shape.mp rfl) resolved.2.1.rep post direct
                refine ⟨_,charge _ _ pathPaid,t,?_⟩
                rcases report with ⟨made,grants⟩ | ⟨why,part,denied,grows,wf',stop⟩
                · exact .inl ⟨by simp [made,uncurry],by simpa only [List.append_assoc] using grants⟩
                · exact .inr ⟨why,part,named,by simp [denied,uncurry],
                    heapExtends_trans extended grows,wf',by simpa only [List.append_assoc] using stop⟩
              · refine ⟨_,start.route steps,next,.inr ⟨reason,partialHeap,held,?_,ext,wf',?_⟩⟩
                · simp only [paths.NamedPaths.try_given,read,uncurry,bind_ok,checked,ids,create,run,
                    getMember,vec_index_ok atIndex,core.result.Result.Insts.CoreOpsTry.branch]
                  simp [test,uncurry,call,
                    WorldId.from_err]
                · simpa only [List.append_assoc] using stop
            · refine ⟨_,start,endState,.inr ⟨why,h,{np with paths := dst},?_,heapExtends_refl _,valid,?_⟩⟩
              · simp only [paths.NamedPaths.try_given,read,uncurry,bind_ok,checked,ids,create,run,
                    getMember,vec_index_ok atIndex,core.result.Result.Insts.CoreOpsTry.branch]
                simp [test,uncurry,
                  WorldId.from_err]
              · rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
                rcases stop with ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ <;> exact ⟨bytes,failed⟩
          · refine ⟨_,.named (cost.append more) pathsCost,u,?_⟩
            rw [← List.append_assoc,← List.append_assoc]
            refine .inr ⟨reason,h,{np with paths := dst},?_,heapExtends_refl _,valid,denied⟩
            simp [paths.NamedPaths.try_given,read,uncurry,checked,ids,create,run,
              core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
        · refine ⟨_,.tree (cost.append more),t,.inr
            ⟨reason,h,np,?_,heapExtends_refl _,valid,by rwa [← List.append_assoc]⟩⟩
          simp [paths.NamedPaths.try_given,read,uncurry,checked,ids,
            core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
      | Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err] at ordinary
        obtain ⟨rfl,rfl,rfl⟩ := ordinary
        refine ⟨_,.tree cost,next,.inl ⟨?_,alive,passed⟩⟩
        simp [paths.NamedPaths.try_given,read,uncurry,checked,
          core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
    · refine ⟨_,.tree cost,next,.inr ⟨reason,h,np,?_,heapExtends_refl _,valid,stop⟩⟩
      simp [paths.NamedPaths.try_given,read,uncurry,checked,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  | none =>
    unfold steps.step_with_reads at ordinary
    simp only [vec_index_ok node,bind_ok] at ordinary
    obtain ⟨⟨step,dst⟩,direct,done⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective done
    obtain ⟨known,_,direct⟩ := (bind_eq_ok ..).mp direct
    obtain ⟨_,charge,next,⟨both,passed⟩ | ⟨reason,part,both,ext,wf',stop⟩⟩ :=
      b.local_given width here paid env wf operand hl room small meaning direct
    · exact ⟨_,.localInput charge,next,.inl ⟨both.1 np,passed⟩⟩
    · exact ⟨_,.localInput charge,next,.inr ⟨reason,part,np,both.1 np,ext,wf',stop⟩⟩

end Lemma.Ir.Execution
