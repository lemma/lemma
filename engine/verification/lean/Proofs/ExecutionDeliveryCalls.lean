module
public import Proofs.ExecutionDelivery

/-! Composition with arbitrary allocation decisions and spare capacity. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {cell word entry : Usize} {parts : PathParts}
    {prefixes : Slice (Option Usize)} {rows : RawBindings} {resolve : ResolveValues}

theorem DeliveryHost.initial (access : DeliveryHost host m live cell word entry) :
    Addressable m.bits (heapStart cell.val word.val) := by
  have room : 128 < 2 ^ (m.bits - 1) := by
    rw [access.paths.width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with eq | eq <;> rw [eq] <;> decide
  have cellSize := access.paths.cellSize.2
  have wordSize := access.paths.wordSize
  simp [Addressable,heapStart,freshEvents]
  omega

def DeliveryResult (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (cell word entry : Usize) (parts : PathParts) (prefixes : Slice (Option Usize))
    (rows : RawBindings) (resolve : ResolveValues) (state : M) (prior : List Event)
    (next : M) : InputResult → Prop
  | .path bad => RejectedPath (inputParents prefixes) (inputKeys parts) bad.val ∧
      ∃ events, prior <+: events ∧ live next events ∧ Passed m events
  | .value bad => ∃ h ids events,
      PathDelivery host m live cell word entry parts prefixes rows state prior h ids next events ∧
      resolve ids = .error bad
  | .binding bad => ∃ h ids values s before out events,
      PathDelivery host m live cell word entry parts prefixes rows state prior h ids s before ∧
      resolve ids = .ok values ∧
      BindingTrail host m live entry word s before (emptyInput values) next events out ∧
      RejectsBinding ids.val values rows.val out bad ∧ live next events ∧ Passed m events
  | .accepted h out => ∃ events,
      Delivered host m live cell word entry parts prefixes rows resolve state prior h out next events

theorem delivery_calls (access : DeliveryHost host m live cell word entry)
    (here : live state prior) (paid : Passed m prior)
    {slots : Slice Usize} (count : slots.val.length = parts.val.length) :
    inputCalls host parts prefixes slots rows resolve state ⦃ r => match r.1 with
      | .Err reason => DeliveryStop m prior parts rows reason
      | .Ok answer => DeliveryResult host m live cell word entry parts prefixes rows resolve
          state prior r.2 answer ⦄ := by
  let width := access.paths.width
  obtain ⟨⟨decision,s⟩,buffer,result⟩ := spec_imp_exists
    (path_buffer access.words here paid width parts.len)
  unfold inputCalls
  simp only [buffer,bind_ok,uncurry]
  cases decision
  case Err reason =>
    rw [spec_ok]
    refine Or.inl ⟨prior,_,List.prefix_refl _,paid,result,?_⟩
    intro size _
    have layout := lt_of_le_of_lt (Nat.mul_le_mul_left parts.val.length access.paths.wordSize) size
    unfold inputPathStorage bufferEvents
    split <;> simp [Addressable,layout]
  obtain ⟨active,passed,_⟩ := result
  let p := prior ++ inputPathStorage parts.val.length word.val
  let q := p ++ heapStart cell.val word.val
  have pp : prior <+: p := List.prefix_append _ _
  have pq : prior <+: q := pp.trans (List.prefix_append _ _)
  obtain ⟨t,⟨base,create,direct,initial,liveT,passT⟩ | ⟨reason,create,denied⟩⟩ :=
    checked_heap access.cells access.words active passed width
  case inr =>
    simp only [create,bind_ok,uncurry,spec_ok]
    exact Or.inl ⟨p,_,pp,passed,denied,fun _ _ => access.initial⟩
  obtain ⟨data,length⟩ := input_start width direct initial
  obtain ⟨⟨choice,h,ids,u⟩,walk,post⟩ := spec_imp_exists
    (input_paths (prefixes := prefixes) access.paths data liveT passT count)
  simp only [create,walk,bind_ok,uncurry]
  cases choice
  case Err reason =>
    rw [spec_ok]
    simp only [length] at post
    exact Or.inr (Or.inl (CellStop.earlier (count := inputCells parts) post pq (le_refl _)))
  rename_i bad
  cases bad
  case some err =>
    rw [spec_ok]
    obtain ⟨failed,events,trail,up,okHist⟩ := post
    exact ⟨failed,_,pq.trans trail.prefix,up,okHist⟩
  obtain ⟨valid,_,cost,paths,previous,trail,alive,pass⟩ := post
  have cells : h.cells.val.length ≤ inputCells parts := by rwa [length] at cost
  obtain ⟨⟨allocated,v,entries⟩,reserve,same,answer⟩ := spec_imp_exists
    (reserve_input access.entries alive pass width rows.len)
  change entries = alloc.vec.Vec.new (Usize × Usize) at same
  subst entries
  simp only [request.Request.new,reserve,bind_ok,uncurry]
  cases allocated
  case Err reason =>
    rw [spec_ok]
    refine Or.inl ⟨previous,_,pq.trans trail.prefix,pass,answer,?_⟩
    intro _ size
    have layout := lt_of_le_of_lt
      (Nat.mul_le_mul_left rows.val.length access.bindings.entrySize) size
    simp [Addressable,freshEvents,layout]
  obtain ⟨hereV,passV,back⟩ := answer
  let events := previous ++ freshEvents rows.val.length entry.val
  have delivery : PathDelivery host m live cell word entry parts prefixes rows
      state prior h ids v events :=
    ⟨⟨s,base,t,u,previous,buffer,create,direct,trail,rfl,back⟩,valid,cells,paths,hereV,passV⟩
  cases values : resolve ids with
  | error bad =>
    rw [spec_ok]
    exact ⟨h,ids,events,delivery,values⟩
  | ok raw =>
    obtain ⟨keys,_,table⟩ := paths
    obtain ⟨⟨last,out,w⟩,call,supplied⟩ := spec_imp_exists
      (deliver (req := emptyInput raw) access.bindings hereV passV rfl rfl rows table)
    unfold emptyInput at call
    simp only [call,bind_ok,uncurry]
    cases last with
    | Err reason =>
      rw [spec_ok]
      obtain ⟨a,b,d,i,sub,passA,limit,failure⟩ := supplied
      exact Or.inr (Or.inr ⟨a,b,d,i,delivery.prefix.trans sub,passA,
        limit.imp_right (fun k => ⟨k.1.trans_le cells,k.2⟩),failure⟩)
    | Ok error =>
      obtain ⟨⟨done,hist,okW,passW⟩,bound⟩ := supplied
      cases error with
      | none =>
        rw [spec_ok]
        exact ⟨done,ids,raw,v,events,delivery,values,hist,bound,okW,passW⟩
      | some bad =>
        rw [spec_ok]
        exact ⟨h,ids,raw,v,events,out,done,delivery,values,hist,bound,okW,passW⟩

/-- The delivery returns when the machine grants every request at a history that extends the
prefix and that it met, for a size that a layout holds. The premise ranges over the passed
continuations and the sizes that a layout holds, not over the requests of the run:
`DeliveryStop` names a history and a list of writes that only `Addressable` constrains. -/
theorem delivery_granted_passed (access : DeliveryHost host m live cell word entry)
    (here : live state prior) (paid : Passed m prior)
    {slots : Slice Usize} (count : slots.val.length = parts.val.length)
    (ids : parts.val.length * 8 < 2 ^ (m.bits - 1))
    (cells : inputCells parts * 96 < 2 ^ (m.bits - 1))
    (bindings : rows.val.length * 16 < 2 ^ (m.bits - 1))
    (grants : ∀ history bytes, prior <+: history → Passed m history →
      bytes < 2 ^ (m.bits - 1) → m.grants history bytes = true) :
    ∃ answer next, inputCalls host parts prefixes slots rows resolve state = ok (.Ok answer,next) ∧
      DeliveryResult host m live cell word entry parts prefixes rows resolve state prior next answer := by
  obtain ⟨⟨decision,next⟩,call,post⟩ := spec_imp_exists
    (delivery_calls (prefixes := prefixes) (rows := rows) (resolve := resolve) access here paid count)
  cases decision with
  | Ok answer => exact ⟨answer,next,call,post⟩
  | Err reason =>
    obtain ⟨_,before,n,sub,met,size,denied⟩ := DeliveryStop.first post ids cells bindings
    rw [grants before n sub met size] at denied
    contradiction

theorem delivery_granted (access : DeliveryHost host m live cell word entry)
    (here : live state prior) (paid : Passed m prior)
    {slots : Slice Usize} (count : slots.val.length = parts.val.length)
    (ids : parts.val.length * 8 < 2 ^ (m.bits - 1))
    (cells : inputCells parts * 96 < 2 ^ (m.bits - 1))
    (bindings : rows.val.length * 16 < 2 ^ (m.bits - 1))
    (grants : ∀ history bytes, prior <+: history → m.grants history bytes = true) :
    ∃ answer next, inputCalls host parts prefixes slots rows resolve state = ok (.Ok answer,next) ∧
      DeliveryResult host m live cell word entry parts prefixes rows resolve state prior next answer :=
  delivery_granted_passed (prefixes := prefixes) (rows := rows) (resolve := resolve)
    access here paid count ids cells bindings (fun history bytes pre _ _ => grants history bytes pre)

/-- The runtime's data model must agree with the resolved values and
the input pairs. Neither the final entry order nor the first-entry index
is part of this premise. -/
def InputMatches (parts : PathParts) (prefixes : Slice (Option Usize))
    (rows : RawBindings) (resolve : ResolveValues) (h : heap.Heap) (f : Key → Option ReqVal) : Prop :=
  ∀ ids keys values, ResolvedPaths (inputParents prefixes) (inputKeys parts) keys →
    PathIds h (ids : Slice Usize).val keys → resolve ids = .ok values →
    InputMeaning h keys values rows.val f

theorem Delivered.valid {ctx : eval.context.Ctx} {h : heap.Heap} {next : M}
    {events : List Event} {c : Ctx}
    (receipt : Delivered host m live cell word entry parts prefixes rows resolve
      state prior h ctx.request next events)
    (meaning : InputMatches parts prefixes rows resolve h c.req)
    (prog : ProgramRep ctx.program c.prog) (sizes : SizeNodesRust ctx.program c.prog)
    (ann : AnnRep ctx.annotations c.prog c.ann)
    (code : WfProgram ctx.program) (anns : WfAnnotations ctx.annotations)
    (tables : TablesRep ctx.program ctx.annotations ctx.tables) :
    prior <+: events ∧ live next events ∧ Passed m events ∧
    InputHeap m.bits h ∧ CtxRep ctx h c ∧ WfCtx ctx h := by
  obtain ⟨ids,values,s,before,built,resolved,trace,bound,alive,paid⟩ := receipt
  obtain ⟨keys,paths,table⟩ := built.paths
  obtain ⟨rep,wf⟩ := bound.meaning built.heap.toRequestPaths table
    (meaning ids keys values paths table resolved)
  exact ⟨built.prefix.trans trace.prefix,alive,paid,built.heap,⟨prog,ann,rep,sizes⟩,code,anns,
    wfHeap_extend_nodes built.heap.valid List.nil_prefix code.1,wf,tables⟩

end Lemma.Ir.Execution
