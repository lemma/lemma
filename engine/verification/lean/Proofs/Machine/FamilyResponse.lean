module
public import Proofs.Machine.FamilySelect

/-! Continuation of the public evaluation when its root selects a definition. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {prior : List Event} {ctx : eval.context.Ctx}
    {c : Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {base E : List Entry} {j : Instance} {D : Definition}
    {inst defId label : Usize} {raw : ir.program.Definition}
    {roots : alloc.vec.Vec eval.outcome.Place}

def FamilyRun (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (prior : List Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (memo : eval.outcome.Memo) (base E : List Entry) (j : Instance)
    (D : Definition) (places : alloc.vec.Vec eval.outcome.Place) : Prop :=
  EvalHost host (m.after prior) initial →
    ∃ stack, eval.stacks.PlaceStack.new = ok stack ∧
      let W := heap.cells.val.length + machineWork c E
      eval.machine.run_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx heap memo places.deref ⟨stack,initial⟩ ⦃ r => match r.1 with
        | .Err reason => VisitStop host (m.after prior) initial E W reason false ∧
            (Stopped W reason ∨ ExplainFailure m prior reason)
        | .Ok _ => FamilyResult host m initial prior ctx heap c base E j D places
            r.2.1 r.2.2.1 r.2.2.2 ⦄

/-- The resumed evaluation of a selected family returns when the host grants the requests that
this evaluation makes after the history of the root call (`RunGranted`). -/
theorem FamilyRun.granted_requests {places : alloc.vec.Vec eval.outcome.Place}
    (run : FamilyRun host m initial prior ctx heap c memo base E j D places)
    (physical : EvalHost host (m.after prior) initial)
    (width : m.bits = Usize.numBits)
    (room : VisitRoom host (m.after prior) initial c E
      (heap.cells.val.length + machineWork c E) false)
    (grants : RunGranted host (m.after prior) initial E E.length E.length
      (heap.cells.val.length + machineWork c E) false) :
    ∃ stack h table final, eval.stacks.PlaceStack.new = ok stack ∧
      eval.machine.run_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx heap memo places.deref ⟨stack,initial⟩ = ok (.Ok (),h,table,final) ∧
      FamilyResult host m initial prior ctx heap c base E j D places h table final := by
  obtain ⟨stack,fresh,run⟩ := run physical
  obtain ⟨⟨decision,h,table,final⟩,call,post⟩ := spec_imp_exists run
  cases decision with
  | Ok => exact ⟨stack,h,table,final,fresh,call,post⟩
  | Err reason => exact (VisitStop.granted post.1 width room grants).elim

theorem FamilyRun.granted {places : alloc.vec.Vec eval.outcome.Place}
    (run : FamilyRun host m initial prior ctx heap c memo base E j D places)
    (physical : EvalHost host (m.after prior) initial)
    (width : m.bits = Usize.numBits)
    (room : VisitRoom host (m.after prior) initial c E
      (heap.cells.val.length + machineWork c E) false)
    (grants : ∀ history bytes, m.grants history bytes = true) :
    ∃ stack h table final, eval.stacks.PlaceStack.new = ok stack ∧
      eval.machine.run_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx heap memo places.deref ⟨stack,initial⟩ = ok (.Ok (),h,table,final) ∧
      FamilyResult host m initial prior ctx heap c base E j D places h table final :=
  FamilyRun.granted_requests run physical width room
    (RunGranted.of_all (m := m.after prior) (fun history bytes => grants (prior ++ history) bytes))

def FamilyFrom (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (prior : List Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (memo : eval.outcome.Memo) (base E : List Entry) (j : Instance)
    (D : Definition) (inst : Usize) (raw : ir.program.Definition) : Prop :=
  ∀ {live : M → List Event → Prop} {cell word stride : Usize} {available : Nat}
    (cleared : alloc.vec.Vec eval.outcome.Place),
    cleared.val = [] → live initial prior → FrameHost host m live cell word →
    4 * heap.cells.val.length < 2 ^ (m.bits - 1) →
    4 * D.members.length < 2 ^ (m.bits - 1) → stride.val ≤ 24 →
    AtCapacity available host m live stride initial prior cleared (D.members.length - 1) →
    let start := prior ++ bufferEvents available stride.val D.members.length
    eval.machine.try_family_places host heap inst raw.members.deref cleared initial ⦃ r =>
      match r.1 with
      | .Err reason => FamilyStop m prior heap D.members reason
      | .Ok _ => ∃ next events, live next start ∧ Passed m start ∧
          (∃ cap : Usize, cap.val = available ∧ Backed host initial next cleared D.members.length cap) ∧
          FrameHistory host m live cell word inst D.members heap next start D.members.length
            r.2.1 r.2.2.2 events ∧ live r.2.2.2 events ∧ Passed m events ∧
          HeapExtends heap r.2.1 ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + D.members.length ∧
          AnswerEnv ctx r.2.1 c memo base ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) r.2.2.1.val (memberPlaces j D.members) ∧
          FamilyRun host m r.2.2.2 events ctx r.2.1 c memo base E j D r.2.2.1 ⦄

theorem family_from (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (env : AnswerEnv ctx heap c memo base) (selected : Selected c base j D) (total : TotalLaw c E)
    (read : SelectionRead ctx heap memo roots label j D inst defId raw) :
    FamilyFrom host m initial prior ctx heap c memo base E j D inst raw := by
  intro live cell word stride available cleared empty here access input count size storage
  have members : List.Forall₂ (MemberRep ctx.program.exprs.nodes.val)
      raw.members.deref.val D.members := by rw [deref_val]; exact read.members
  refine spec_mono (family_places access width here passed (gvInternAt_of env.2.1.1.1)
    members input count env.2.1.2.2.1 read.instanceRep env.2.2.2.2.2.2.2.1 empty size storage) ?_
  rintro ⟨decision,h,ps,state⟩ post
  cases decision with
  | Err reason => exact post
  | Ok =>
    obtain ⟨next,alive,pass,back,frames⟩ := post
    obtain ⟨events,hist,here,passed⟩ := frames.continuation
    have ready := env.on_frames frames.extendsHeap frames.valid frames.small
    refine ⟨next,events,alive,pass,back,hist,here,passed,frames.extendsHeap,frames.added,
      ready,frames.ordered,?_⟩
    intro physical
    obtain ⟨stack,fresh,-⟩ := spec_imp_exists stack_new
    exact ⟨stack,fresh,run_selected hS hC hdet passed physical width ready selected total
      frames.ordered fresh⟩

/-- The selected instance, its declaration, the resumed evaluation and
the explanation all belong to the same successful root call. -/
def SelectsFamily (host : eval.storage.Storage M) (m : Execution.Machine)
    (initial : M) (prior : List Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) : Prop :=
  ∀ {memo : eval.outcome.Memo} {roots : alloc.vec.Vec eval.outcome.Place}
    {finished : eval.heap.Heap} {E : List Entry} {R D : Definition}
    {member : MemberDecl} {label : Usize} {j : Instance},
    eval.evaluate_reserved host ctx heap initial = ok (.Ok (memo,roots),finished) →
    TotalLaw c E → c.prog.definitions[c.prog.root]? = some R →
    R.member label.val = some member →
    Memo.ofEntries E ⟨c.rootInstance.frame member.label, member.expr⟩ = some (.val (.inst j)) →
    c.prog.definitions[j.definition]? = some D →
    ∃ start final events base inst defId raw,
      eval.stacks.PlaceStack.new = ok start ∧
      eval.evaluate_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx heap ⟨start,initial⟩ = ok (.Ok (memo,roots),finished,final) ∧
      StackHistory host (m.after prior) initial false final.host final.stack events ∧
      Passed m (prior ++ events) ∧ Selected c base j D ∧
      SelectionRead ctx finished memo roots label j D inst defId raw ∧
      FamilyFrom host m final.host (prior ++ events) ctx finished c memo base E j D inst raw

theorem RootRun.select {es : List Entry} (run : RootRun host m initial prior ctx heap c es)
    (width : m.bits = Usize.numBits)
    (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    SelectsFamily host m initial prior ctx heap c := by
  intro memo roots finished E R D member label j call total root atMember chosen definition
  unfold RootRun at run
  rw [call,spec_ok] at run
  obtain ⟨⟨start,final,events,new,rootsRun,hist,passed⟩,base,ps,order,-,env,law,places,-⟩ := run
  have lookup := root_lookup env.1 env.2.1 order places env.2.2.2.2.2.1 law.2.1
  obtain ⟨selected,inst,defId,raw,read⟩ := selected_read (label := label)
    (roots := roots) env law lookup total root atMember chosen definition
  exact ⟨start,final,events,base,inst,defId,raw,new,rootsRun,hist,passed,selected,read,
    family_from hS hC hdet width passed env selected total read⟩

end Lemma.Machine
