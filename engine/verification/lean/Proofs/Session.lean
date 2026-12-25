module
public import Proofs.Runtime
public import Proofs.Machine.FamilyResponse
public import Proofs.Machine.TotalResponse
public import Proofs.Machine.FamilySelect
public import Proofs.ExecutionPath
public import Proofs.Memo.Checked
public import Proofs.Query.Contracts
public import Proofs.Query.RequiredPublic
public import Proofs.Query.PublicQueryHost
public import Proofs.Query.RequiredEntryHost

/-! The calls of Core that a response makes on the heap and the memo that it keeps between them
(`Response`, `engine/src/runtime/mod.rs`): `try_root` and `Memo::try_with_capacity` or the checked
evaluation of the roots at the start, then in any order `try_frame`, `reads::get`, `run_roots`,
`try_family_places`, `try_total`, `try_explain`, `try_query` and `try_required`.

`ResponseInv` is what the heap and the memo keep between two calls. The theorems `ResponseInv.*`
give, for each call, the premises about the heap and the memo that the theorem of the call needs,
and the invariant again when the call returns. `Session` is the sequences of returned calls, and
`Session.holds` says that the invariant holds after every one of them.

What the calls take besides the heap and the memo stays a premise of each call: the host and its
history (`try_total` and `try_explain` return no host state in the extraction), and the places and
instances that the caller passes. The state that a call leaves when it stops is not described here,
except for `try_frame` and `try_root`, which leave the heap as it is. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution Lemma.Link.PlanRoom

/-- What a response keeps between two calls of Core: the heap and the memo stand for an answer
`es` of the context, every entry of it is of a place of the request reached through its own
entries or read by a later one, and it is part of an answer for every place of the request. -/
def ResponseInv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  AnswerEnv ctx heap c memo es ∧ ClaimedPlaced c es ∧ ∃ T, TotalLaw c T ∧ es ⊆ T

/-- An entry of the memo of a response has the outcome that every answer gives its place. -/
theorem ResponseInv.agrees {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    {A : List Entry} (answer : IsAnswer c A) : Entries.Agree es A :=
  explainAgrees c inv.1.2.2.2.2.2.2.1 answer

/-- The start of a response: an empty memo. -/
theorem ResponseInv.start {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} (env : AnswerEnv ctx heap c memo []) : ResponseInv ctx heap c memo [] := by
  obtain ⟨T,total⟩ := env.2.2.2.2.1.structural.total
  exact ⟨env,fun i e h => by simp at h,T,total,by simp⟩

/-- The memo of `total` starts a response again. -/
theorem ResponseInv.ofTotal {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (env : AnswerEnv ctx heap c memo es)
    (total : TotalLaw c es) : ResponseInv ctx heap c memo es :=
  ⟨env,total.placedIn,es,total,List.Subset.refl _⟩

/-- The memo of an evaluation of the roots starts a response. -/
theorem ResponseInv.ofEval {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (env : AnswerEnv ctx heap c memo es)
    (law : EvalLaw c es) : ResponseInv ctx heap c memo es := by
  obtain ⟨T,total⟩ := env.2.2.2.2.1.structural.total
  obtain ⟨ss,sweep⟩ := env.2.2.2.2.1.structural.sweep
  exact ⟨env,fun i e he => (law.2.2 i e he).imp_left PlacedIn.root,T,total,
    List.Subset.trans (law.in_sweep sweep) (sweep.in_total total)⟩

/-- The heap of a response may grow by cells of any call that keeps it well formed and small. -/
theorem ResponseInv.grow {ctx : eval.context.Ctx} {heap h : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    (ext : HeapExtends heap h) (valid : WfHeap ctx.program.exprs.nodes.val h)
    (small : CellsSmall h) : ResponseInv ctx h c memo es :=
  ⟨inv.1.on_frames ext valid small,inv.2⟩

/-- A run of the machine from any places of the request that the response has reached, on the
memo that the response holds, with any work stack: when it returns, the response holds the
answer extended by entries for these places. -/
theorem ResponseInv.run (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    {roots : Slice eval.outcome.Place} {ps : List Place}
    (rep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) roots.val ps)
    (placed : ∀ π ∈ ps, PlacedIn c es π)
    {S : Type} {ops : eval.stacks.WorkStack S} (model : WorkModel ops) (stack : S)
    (active : model.live stack) (fresh : eval.stacks.PlaceStack.new = ok (model.view stack)) :
    ∃ T, TotalLaw c T ∧
      eval.machine.run_roots ops ctx heap memo roots stack ⦃ r => match r.1 with
        | .Err reason => model.failed T (heap.cells.val.length + machineWork c T) reason ∨
            Stopped (heap.cells.val.length + machineWork c T) reason
        | .Ok _ => ∃ es', HeapExtends heap r.2.1 ∧ ResponseInv ctx r.2.1 c r.2.2.1 es' ∧
            es <+: es' ∧ (∀ π ∈ ps, HasEntry es' π) ∧ model.live r.2.2.2 ⦄ := by
  obtain ⟨env,claimed,T,total,part⟩ := inv
  have setup : Setup c c.ann := env.2.2.2.2.1
  have answer : IsAnswer c es := env.2.2.2.2.2.2.1
  have included : ∀ e ∈ es, ∃ e' ∈ T, e'.place = e.place := fun e he => ⟨e,part he,rfl⟩
  have below := ofEntries_le_ref (hdet c) answer total.1 included
  have hs := stack_new
  rw [fresh,spec_ok] at hs
  obtain ⟨-,empty,items⟩ := hs
  have all := total.placedIn
  have valid := ratesOf_valid (hdet c) total.1
  have work := (machineWork_for c T).mono (Nat.le_add_left _ heap.cells.val.length)
  have size := machineWork_budget c T (cells := 0) (Nat.zero_le _)
  refine ⟨T,total,spec_mono (run_roots_spec (rustNamed hS hC) (hdet c) total.1 all
    (Lemma.F1.f1_dimBounded_answer setup total.1 all) (numsFit_answer setup total.1 all)
    (placesInProgram_answer setup total.1 all) valid work env
    (wanted := PlacedIn c es) claimed included (by omega)
    (psR := ps) rep placed ?_
    model stack active
    (by refine ⟨?_,?_⟩ <;> simp [empty,items]) empty) ?_⟩
  · intro π member
    exact hasEntry_idx (total.2.1 π (Placed.mono below (placed π member).placed))
  rintro ⟨choice,h,table,final⟩ post
  cases choice with
  | Err reason => exact post
  | Ok =>
    obtain ⟨⟨answer',ext,-,valid',sub,has,claimed',kept⟩,alive⟩ := post
    obtain ⟨new,rfl⟩ := kept
    refine ⟨es ++ new,ext,⟨valid',?_,T,total,?_⟩,⟨new,rfl⟩,has,alive⟩
    · intro i e he
      exact (claimed' i e he).imp_left PlacedIn.append
    · intro e he
      exact entry_mem valid'.2.2.2.2.2.2.1 total.1 e he (sub e he)


/-- `ResponseInv.run` on the checked stack of a host: the form of the call that
`Response::read_place` and `Response::read_all_on` make (`engine/src/runtime/mod.rs:385`, `:492`). -/
theorem ResponseInv.run_checked (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {prior : List Event} (passed : Passed m prior)
    (physical : EvalHost host (m.after prior) initial) (width : m.bits = Usize.numBits)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    {roots : Slice eval.outcome.Place} {ps : List Place}
    (rep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) roots.val ps)
    (placed : ∀ π ∈ ps, PlacedIn c es π)
    {stack : eval.stacks.PlaceStack} (fresh : eval.stacks.PlaceStack.new = ok stack) :
    ∃ T, TotalLaw c T ∧
      eval.machine.run_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx heap memo roots ⟨stack,initial⟩ ⦃ r => match r.1 with
        | .Err reason =>
            VisitStop host (m.after prior) initial T (heap.cells.val.length + machineWork c T)
              reason false ∧
            (Stopped (heap.cells.val.length + machineWork c T) reason ∨ ExplainFailure m prior reason)
        | .Ok _ => ∃ es' events, HeapExtends heap r.2.1 ∧ ResponseInv ctx r.2.1 c r.2.2.1 es' ∧
            es <+: es' ∧ (∀ π ∈ ps, HasEntry es' π) ∧
            StackHistory host (m.after prior) initial false r.2.2.2.host r.2.2.2.stack events ∧
            Passed m (prior ++ events) ⦄ := by
  let model := checkedWork host (m.after prior) initial physical width
  obtain ⟨T,total,run⟩ := inv.run hS hC hdet rep placed model ⟨stack,initial⟩
    ⟨[],StackHistory.start fresh⟩ fresh
  refine ⟨T,total,spec_mono run ?_⟩
  rintro ⟨choice,h,table,final⟩ post
  cases choice with
  | Err reason =>
    have failure : VisitStop host (m.after prior) initial T
        (heap.cells.val.length + machineWork c T) reason false :=
      (Or.symm post).imp_right Or.inl
    exact ⟨failure,failure.from_prefix passed⟩
  | Ok =>
    obtain ⟨es',ext,inv',kept,has,events,hist⟩ := post
    exact ⟨es',events,ext,inv',kept,has,hist,passed.after_iff.mp hist.passed⟩


theorem ResponseInv.total_kept {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es es' : List Entry} (inv : ResponseInv ctx heap c memo es')
    (total : TotalLaw c es) (kept : es <+: es') : es' = es := by
  obtain ⟨new,rfl⟩ := kept
  obtain ⟨env,-,T,law,part⟩ := inv
  have distinct : ((es ++ new).map (·.place)).Nodup := env.2.2.2.2.2.2.1.1
  cases new with
  | nil => simp
  | cons e rest =>
    exfalso
    have old : e ∈ es := law.subset total (part (by simp))
    rw [List.map_append,List.nodup_append] at distinct
    exact distinct.2.2 e.place (List.mem_map_of_mem old) e.place
      (List.mem_map_of_mem (by simp)) rfl


variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry}

/-- The frame of a member of an instance, interned when the member is read: the response keeps
its memo in the heap that the call returns, which is the same heap when the call stops. -/
theorem ResponseInv.try_frame {word cell : Usize} {g : Growth} {capacity : Nat}
    (inv : ResponseInv ctx heap c memo es)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {inst label : Usize} {j : Instance} {l : Nat}
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val j) (hl : NatRep label l)
    (room : heap.cells.val.length + 2 ≤ Usize.max)
    (slots : IndexCapacity capacity host m live word heap
      (prior ++ g.push cell.val heap.cells.val.length))
    (miss : heap.find (.FrameRoot inst (some label)) = ok none →
      g.At host m live cell state prior heap.cells) :
    let history := prior ++ bareEvents capacity [] g cell word heap (.FrameRoot inst (some label))
    ∃ next, (∃ id out, heap.try_frame host inst (some label) state = ok (.Ok id,out,next) ∧
        HeapExtends heap out ∧ ResponseInv ctx out c memo es ∧
        FrameRep ctx.program.exprs.nodes.val out id.val (j.frame l) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, heap.try_frame host inst (some label) state = ok (.Err reason,heap,next) ∧
        GrowthStop m history reason := by
  obtain ⟨id,out,make,ext,-,valid,frame,small⟩ := make_frame_small
    (gvInternAt_of inv.1.2.1.1.1) inv.1.2.1.2.2.1 room inv.1.2.2.2.2.2.2.2.1 hi
    (o := some label) (ol := some l) hl
  obtain ⟨next,⟨call,alive,pass⟩ | stop⟩ := frame_same width here passed make slots miss
  · exact ⟨next,.inl ⟨id,out,call,ext,inv.grow ext valid small,frame,alive,pass⟩⟩
  · exact ⟨next,.inr stop⟩

/-- The checked total evaluation on the heap of a response: the response continues with the memo
that it returns. -/
theorem ResponseInv.try_total (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {word entry place cell item : Usize}
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (inv : ResponseInv ctx heap c memo es) :
    ∃ T, TotalLaw c T ∧ eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => (Stopped (workFromCells c T heap.cells.val.length) reason ∨
          ExplainFailure m prior reason) ∧
          (TotalRoom host m c T (workFromCells c T heap.cells.val.length) →
            item.val ≤ 32 → TotalRefused m prior reason)
      | .Ok table => HeapExtends heap r.2 ∧ ∃ es', ResponseInv ctx r.2 c table es' ∧
          TotalLaw c es' ∧ es ⊆ es' ∧
          TotalContinuation host m live state prior ctx heap table r.2 ⦄ := by
  obtain ⟨env,claimed,T,total,part⟩ := inv
  refine ⟨T,total,spec_mono (checked_total_resume hS hC hdet access frames entries width here paid
    env.1 env.2.1 env.2.2.2.2.2.2.2.1 env.2.2.1 env.2.2.2.1 env.2.2.2.2.1 total) ?_⟩
  rintro ⟨result,h⟩ post
  cases result with
  | Err => exact post
  | Ok table =>
    obtain ⟨⟨ext,⟨es',env',law⟩,-⟩,continuation⟩ := post
    exact ⟨ext,es',⟨env',law.placedIn,es',law,List.Subset.refl _⟩,law,
      List.Subset.trans part (total.subset law),continuation⟩

/-- An explanation is asked on the memo of a response at a place that has an entry. -/
theorem ResponseInv.explain (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (inv : ResponseInv ctx heap c memo es) {place : eval.outcome.Place} {π : Place}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π) :
    CheckedExplanation ctx heap c memo es place π (heap.cells.val.length + machineWork c es) :=
  (spec_imp_exists (explain_answer hS hC hdet inv.1 inv.2.1 hpl hentry)).choose_spec.2.2.2

/-- A returned explanation leaves a heap that the response continues in. -/
theorem ResponseInv.explained (inv : ResponseInv ctx heap c memo es) {initial : M}
    {word entry : Nat} {π : Place} {replay : eval.heap.Heap}
    {xs : alloc.vec.Vec eval.outcome.Explained}
    (ext : HeapExtends heap replay) (valid : WfHeap ctx.program.exprs.nodes.val replay)
    (done : ExplanationOk host m initial live word entry ctx c memo es π replay xs) :
    ResponseInv ctx replay c memo es :=
  inv.grow ext valid done.1

/-- A read of the memo of a response: no entry, or the outcome of the entry of the place, which
is the outcome that every answer of the context gives the place. -/
theorem ResponseInv.read (inv : ResponseInv ctx heap c memo es)
    {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π) :
    eval.reads.get memo p ⦃ r => match r with
      | none => ¬ HasEntry es π
      | some o => ∃ e ∈ es, e.place = π ∧
          OutcomeRep ctx.program.exprs.nodes.val heap o e.outcome ∧
          ∀ A, IsAnswer c A → ∀ a ∈ A, a.place = π → a.outcome = e.outcome ⦄ := by
  have answer : IsAnswer c es := inv.1.2.2.2.2.2.2.1
  refine spec_mono (Lists.get_spec memo es
    ⟨memoEntriesRep_of_memoRep inv.1.2.2.2.2.2.1,answer.1⟩ inv.1.2.1.2.2.1 inv.1.2.1.1.1 p π hp) ?_
  intro r post
  cases r with
  | none =>
    rintro ⟨e,he,rfl⟩
    rw [Memo.ofEntries_of_mem answer.1 he] at post
    exact post
  | some o =>
    cases found : Memo.ofEntries es π with
    | none => simp [found] at post
    | some o' =>
      simp only [found] at post
      obtain ⟨e,he,place,rfl⟩ := Lists.kd_ofEntries_exists found
      refine ⟨e,he,place,post,?_⟩
      intro A other a ha at_
      exact ((explainAgrees c answer other) e he a ha (place.trans at_.symm)).1.symm

/-- The start of a deferred response: the root instance and an empty memo. -/
theorem ResponseInv.try_root {word cell entry chunk : Usize} {g ag : Growth} {capacity : Nat}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (room : heap.cells.val.length + 2 ≤ Usize.max)
    (few : heap.args.val.length < Usize.max)
    (args : ag.At host m live chunk state prior heap.args)
    (slots : IndexCapacity capacity host m live word heap
      (prior ++ argumentEvents ag chunk heap ++ g.push cell.val heap.cells.val.length))
    (space : ∀ t, live t (prior ++ argumentEvents ag chunk heap) →
      g.At host m live cell t (prior ++ argumentEvents ag chunk heap) heap.cells)
    (entries : FreshHost eval.outcome.Entry host m live entry)
    (words : FreshHost Usize host m live word) :
    let d := eval.heap.Draft.Instance ctx.program.root 0#usize
      (Array.to_slice (Std.Array.empty eval.heap.Arg))
    let history := prior ++ bareEvents capacity (argumentEvents ag chunk heap) g cell word heap d
    ∃ next, (∃ id out, heap.try_root host ctx.program.root state = ok (.Ok id,out,next) ∧
        HeapExtends heap out ∧
        InstanceRep ctx.program.exprs.nodes.val out id.val c.rootInstance ∧
        live next history ∧ Passed m history ∧
        let after := history ++ memoStart 0 entry.val word.val
        ∃ last, (∃ table, eval.outcome.Memo.try_with_capacity host 0#usize next =
            ok (.Ok table,last) ∧ ResponseInv ctx out c table [] ∧
            live last after ∧ Passed m after) ∨
          ∃ reason, eval.outcome.Memo.try_with_capacity host 0#usize next =
            ok (.Err reason,last) ∧ GrowthStop m after reason) ∨
      ∃ reason, heap.try_root host ctx.program.root state = ok (.Err reason,heap,next) ∧
        GrowthStop m history reason := by
  have emptyPath : PathRep heap (0#usize).val [] := .nil wf.2.2.1.1
  obtain ⟨id,out,make,ext,-,valid,inst,smallOut⟩ := make_instance_small
    (gvInternAt_of wf.1.1) wf.2.2.1 room small rep.1.2.2 emptyPath
  obtain ⟨next,⟨call,alive,pass⟩ | stop⟩ :=
    root_same width here passed make few args slots space
  · refine ⟨next,.inl ⟨id,out,call,ext,inst,alive,pass,?_⟩⟩
    obtain ⟨table,new,none,agrees,sixteen⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    obtain ⟨last,⟨made,alive',pass'⟩ | stop⟩ :=
      Lemma.Link.MemoSpec.checked_new width entries words alive pass 0#usize (out := table) new
    · exact ⟨last,.inl ⟨table,made,
        .start (start_env rep wf fits precision setup ext valid smallOut none agrees sixteen),
        alive',pass'⟩⟩
    · exact ⟨last,.inr stop⟩
  · exact ⟨next,.inr stop⟩


/-- The frames of every member of the instance that a response reads in one pass
(`Response::read_all_on`, `engine/src/runtime/mod.rs:380`): the response continues in the heap
that the call returns, with the places of the members in order. -/
theorem ResponseInv.family_places {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {cell word : Usize}
    (inv : ResponseInv ctx heap c memo es)
    (access : FrameHost host m live cell word)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    {inst : Usize} {j : Instance} {raw : Slice ir.program.Member} {ms : List MemberDecl}
    (hdef : List.Forall₂ (MemberRep ctx.program.exprs.nodes.val) raw.val ms)
    (input : 4 * heap.cells.val.length < 2 ^ (m.bits - 1))
    (members : 4 * ms.length < 2 ^ (m.bits - 1))
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val j)
    {roots : alloc.vec.Vec eval.outcome.Place} (empty : roots.val = [])
    {available : Nat} {stride : Usize} (size : stride.val ≤ 24)
    (physical : AtCapacity available host m live stride state prior roots (ms.length - 1)) :
    eval.machine.try_family_places host heap inst raw roots state ⦃ r => match r.1 with
      | .Err reason => FamilyStop m prior heap ms reason
      | .Ok _ => HeapExtends heap r.2.1 ∧ ResponseInv ctx r.2.1 c memo es ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) r.2.2.1.val (memberPlaces j ms) ∧
          ∃ events, live r.2.2.2 events ∧ Passed m events ⦄ := by
  refine spec_mono (Lemma.Machine.family_places access width here passed
    (gvInternAt_of inv.1.2.1.1.1) hdef input members inv.1.2.1.2.2.1 hi inv.1.2.2.2.2.2.2.2.1
    empty size physical) ?_
  rintro ⟨decision,h,ps,s⟩ post
  cases decision with
  | Err reason => exact post
  | Ok =>
    obtain ⟨next,-,-,-,frames⟩ := post
    obtain ⟨events,-,alive,pass⟩ := frames.continuation
    exact ⟨frames.extendsHeap,inv.grow frames.extendsHeap frames.valid frames.small,
      frames.ordered,events,alive,pass⟩


/-- A response that holds the memo of `total` gives `query` and `required` their inputs at every place
that has an entry. -/
theorem ResponseInv.inputs {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    (total : TotalLaw c es) {place : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (entry : HasEntry es π) :
    QueryInputs ctx heap c memo es place π :=
  ⟨inv.1.1,inv.1.2.1,inv.1.2.2.2.2.2.2.2.1,inv.1.2.2.1,inv.1.2.2.2.1,inv.1.2.2.2.2.1,
    inv.1.2.2.2.2.2.1,total,hp,entry⟩

/-- The checked `required` of a response on the memo of `total`: when it returns, the keys are those
of `Required` and the response continues in the heap that it returns. -/
theorem ResponseInv.required {M : Type} {m : Execution.Machine} {live : M → List Event → Prop}
    {prior : List Event} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    (total : TotalLaw c es) {place : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (entry : HasEntry es π)
    {r : core.result.Result eval.query.machine.RequiredKeys eval.storage.Stop × eval.heap.Heap × M}
    {keys : eval.query.machine.RequiredKeys} (returned : r.1 = .Ok keys)
    (done : WorldEnded m live prior id (eval.required ctx heap memo place) r) :
    RequiredGood c π r.2.1 keys ∧ HeapExtends heap r.2.1 ∧ ResponseInv ctx r.2.1 c memo es ∧
      ∃ writes, live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) := by
  obtain ⟨writes,-,⟨alive,pass,direct⟩ | ⟨reason,stop,-⟩⟩ := done
  · have answer := (post_spec (QueryContract.required_call (inv.inputs total hp entry))).out direct
    rw [returned] at answer
    obtain ⟨good,ext,wf,small⟩ := answer
    exact ⟨good,ext,inv.grow ext wf small,writes,alive,pass⟩
  · rw [returned] at stop
    cases stop


/-- The checked `query` of a response on the memo of `total`: when it returns, the graphs are
those of `Open` and `Known` and the response continues in the heap that it returns. -/
theorem ResponseInv.query {M : Type} {m : Execution.Machine} {live : M → List Event → Prop}
    {prior : List Event} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    (total : TotalLaw c es) {place : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (entry : HasEntry es π)
    {r : core.result.Result (eval.query.graph.KeyGraph × eval.query.graph.KeyGraph)
      eval.storage.Stop × eval.heap.Heap × M}
    {graphs : eval.query.graph.KeyGraph × eval.query.graph.KeyGraph} (returned : r.1 = .Ok graphs)
    (done : WorldEnded m live prior id (eval.query ctx heap memo place) r) :
    QueryGood c π graphs ∧ HeapExtends heap r.2.1 ∧ ResponseInv ctx r.2.1 c memo es ∧
      ∃ writes, live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) := by
  obtain ⟨writes,-,⟨alive,pass,direct⟩ | ⟨reason,stop,-⟩⟩ := done
  · obtain ⟨result,h,call,answer⟩ := QueryContract.query_with_solution _ _ _ _ _ _ _
      (inv.inputs total hp entry)
    rw [direct] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rw [returned] at answer
    obtain ⟨good,-,ext,wf,small⟩ := answer
    exact ⟨good,ext,inv.grow ext wf small,writes,alive,pass⟩
  · rw [returned] at stop
    cases stop

end Lemma.Machine

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution Lemma.Link.PlanRoom

/-! ## Sequences of calls -/

/-- What a response retains between two calls of Core: the heap, the memo, and whether the memo is
the one that `try_total` returned (the fields `heap`, `memo` and `total` of `Response`,
`engine/src/runtime/mod.rs`). -/
structure ResponseState where
  heap : eval.heap.Heap
  memo : eval.outcome.Memo
  total : Bool

/-- What a retained state says of a list of entries `es`: the heap and the memo stand for `es`
with the invariant `ResponseInv`, `es` is an answer for every place of the request when the memo
is the one of `try_total`, and every place of `known` has an entry. -/
def ResponseState.Means (σ : ResponseState) (ctx : eval.context.Ctx) (c : Ctx)
    (known : Place → Prop) (es : List Entry) : Prop :=
  ResponseInv ctx σ.heap c σ.memo es ∧ (σ.total = true → TotalLaw c es) ∧
    ∀ π, known π → HasEntry es π

/-- The invariant of the retained state: it stands for some list of entries. `known` are places
that have an entry: the root places after the evaluation of the roots, and the places of every
returned `run_roots`. -/
def ResponseState.Holds (σ : ResponseState) (ctx : eval.context.Ctx) (c : Ctx)
    (known : Place → Prop) : Prop :=
  ∃ es, σ.Means ctx c known es

/-- A returned `try_frame` for a member of an instance of the heap (`Response::read_on`,
`Response::resolve_child`). The premises besides the call are those of `ResponseInv.try_frame`. -/
def FrameCall (ctx : eval.context.Ctx) (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (state next : M) (prior : List Event)
    (word cell inst label id : Usize) (g : Growth) (capacity : Nat) (j : Instance) (l : Nat)
    (out : eval.heap.Heap),
    m.bits = Usize.numBits ∧ live state prior ∧ Passed m prior ∧
    InstanceRep ctx.program.exprs.nodes.val σ.heap inst.val j ∧ NatRep label l ∧
    σ.heap.cells.val.length + 2 ≤ Usize.max ∧
    IndexCapacity capacity host m live word σ.heap
      (prior ++ g.push cell.val σ.heap.cells.val.length) ∧
    (σ.heap.find (.FrameRoot inst (some label)) = ok none →
      g.At host m live cell state prior σ.heap.cells) ∧
    σ.heap.try_frame host inst (some label) state = ok (.Ok id,out,next) ∧
    σ' = ⟨out,σ.memo,σ.total⟩

/-- A returned `run_roots` on the checked stack of a host, from the places `ps`
(`Response::read_place`, `Response::read_all_on`). The places are places of the request reached
through the entries that the state stands for. -/
def RunCall (ctx : eval.context.Ctx) (c : Ctx) (known : Place → Prop) (ps : List Place)
    (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (prior : List Event) (roots : Slice eval.outcome.Place) (stack : eval.stacks.PlaceStack)
    (out : eval.heap.Heap) (table : eval.outcome.Memo) (final : eval.stacks.CheckedStack M),
    Passed m prior ∧ EvalHost host (m.after prior) initial ∧ m.bits = Usize.numBits ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val σ.heap) roots.val ps ∧
    (∀ es, σ.Means ctx c known es → ∀ π ∈ ps, PlacedIn c es π) ∧
    eval.stacks.PlaceStack.new = ok stack ∧
    eval.machine.run_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
      ctx σ.heap σ.memo roots ⟨stack,initial⟩ = ok (.Ok (),out,table,final) ∧
    σ' = ⟨out,table,σ.total⟩

/-- A returned `try_family_places` for the members of an instance of the heap
(`Response::read_all_on`). The premises besides the call are those of
`ResponseInv.family_places`. -/
def FamilyCall (ctx : eval.context.Ctx) (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (state next : M) (prior : List Event)
    (cell word inst stride : Usize) (j : Instance) (raw : Slice ir.program.Member)
    (ms : List MemberDecl) (roots places : alloc.vec.Vec eval.outcome.Place) (available : Nat)
    (out : eval.heap.Heap),
    FrameHost host m live cell word ∧ m.bits = Usize.numBits ∧ live state prior ∧
    Passed m prior ∧ List.Forall₂ (MemberRep ctx.program.exprs.nodes.val) raw.val ms ∧
    4 * σ.heap.cells.val.length < 2 ^ (m.bits - 1) ∧ 4 * ms.length < 2 ^ (m.bits - 1) ∧
    InstanceRep ctx.program.exprs.nodes.val σ.heap inst.val j ∧ roots.val = [] ∧
    stride.val ≤ 24 ∧
    AtCapacity available host m live stride state prior roots (ms.length - 1) ∧
    eval.machine.try_family_places host σ.heap inst raw roots state =
      ok (.Ok (),out,places,next) ∧
    σ' = ⟨out,σ.memo,σ.total⟩

/-- A returned `try_total` (`Response::ensure_total_on`): the response continues with the memo
that it returns. The premises besides the call are those of `ResponseInv.try_total`. -/
def TotalCall (ctx : eval.context.Ctx) (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (state : M) (prior : List Event)
    (word entry place cell item : Usize) (table : eval.outcome.Memo) (out : eval.heap.Heap)
    (_ : TotalStorage host m live word entry place), FrameHost host m live cell word ∧
    FreshHost eval.outcome.Entry host m live item ∧ m.bits = Usize.numBits ∧
    live state prior ∧ Passed m prior ∧
    eval.try_total host ctx σ.heap state = ok (.Ok table,out) ∧
    σ' = ⟨out,table,true⟩

/-- A returned `try_explain` at a place that has an entry (`Response::explain_on`). -/
def ExplainCall (ctx : eval.context.Ctx) (c : Ctx) (known : Place → Prop)
    (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (live : M → List Event → Prop) (word entry : Usize) (place : eval.outcome.Place) (π : Place)
    (xs : alloc.vec.Vec eval.outcome.Explained) (replay : eval.heap.Heap)
    (_ : ExplanationHost host m initial live word entry), m.bits = Usize.numBits ∧
    PlaceRep ctx.program.exprs.nodes.val σ.heap place π ∧
    (∀ es, σ.Means ctx c known es → HasEntry es π) ∧
    eval.try_explain host ctx σ.heap σ.memo place initial = ok (.Ok xs,replay) ∧
    σ' = ⟨replay,σ.memo,σ.total⟩

/-- A returned `try_query` on the memo of `try_total`, at a place that has an entry
(`Response::query_place_on`). `WorldEnded` relates the checked call to `eval.query`; it is what
`ClosureHost.public_query` (`Proofs/Query/PublicQueryHost.lean`) gives for the call. -/
def QueryCall (ctx : eval.context.Ctx) (c : Ctx) (known : Place → Prop)
    (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (state : M) (prior : List Event)
    (place : eval.outcome.Place) (π : Place)
    (r : core.result.Result (eval.query.graph.KeyGraph × eval.query.graph.KeyGraph)
      eval.storage.Stop × eval.heap.Heap × M)
    (graphs : eval.query.graph.KeyGraph × eval.query.graph.KeyGraph),
    σ.total = true ∧ PlaceRep ctx.program.exprs.nodes.val σ.heap place π ∧
    (∀ es, σ.Means ctx c known es → HasEntry es π) ∧
    eval.query.try_query host ctx σ.heap σ.memo place state = ok r ∧
    WorldEnded m live prior id (eval.query ctx σ.heap σ.memo place) r ∧
    r.1 = .Ok graphs ∧ σ' = ⟨r.2.1,σ.memo,true⟩

/-- A returned `try_required` on the memo of `try_total`, at a place that has an entry
(`Response::required_on`). `WorldEnded` relates the checked call to `eval.required`; it is what
`RequiredHost.public_required` (`Proofs/Query/RequiredEntryHost.lean`) gives for the call. -/
def RequiredCall (ctx : eval.context.Ctx) (c : Ctx) (known : Place → Prop)
    (σ σ' : ResponseState) : Prop :=
  ∃ (M : Type) (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (state : M) (prior : List Event)
    (place : eval.outcome.Place) (π : Place)
    (r : core.result.Result eval.query.machine.RequiredKeys eval.storage.Stop × eval.heap.Heap × M)
    (keys : eval.query.machine.RequiredKeys),
    σ.total = true ∧ PlaceRep ctx.program.exprs.nodes.val σ.heap place π ∧
    (∀ es, σ.Means ctx c known es → HasEntry es π) ∧
    eval.query.try_required host ctx σ.heap σ.memo place state = ok r ∧
    WorldEnded m live prior id (eval.required ctx σ.heap σ.memo place) r ∧
    r.1 = .Ok keys ∧ σ' = ⟨r.2.1,σ.memo,true⟩

/-- The sequences of returned calls of Core on the state that a response retains, from the state
`σ₀` with the known places `known₀`. A read of the memo (`reads::get`) changes no state and is
no step: `ResponseState.Holds.read` holds at every state of a sequence. -/
inductive Session (ctx : eval.context.Ctx) (c : Ctx) (σ₀ : ResponseState)
    (known₀ : Place → Prop) : ResponseState → (Place → Prop) → Prop where
  | start : Session ctx c σ₀ known₀ σ₀ known₀
  | frame {s t : ResponseState} {k : Place → Prop} (before : Session ctx c σ₀ known₀ s k)
      (call : FrameCall ctx s t) : Session ctx c σ₀ known₀ t k
  | run {s t : ResponseState} {k : Place → Prop} {ps : List Place}
      (before : Session ctx c σ₀ known₀ s k) (call : RunCall ctx c k ps s t) :
      Session ctx c σ₀ known₀ t (fun π => k π ∨ π ∈ ps)
  | family {s t : ResponseState} {k : Place → Prop} (before : Session ctx c σ₀ known₀ s k)
      (call : FamilyCall ctx s t) : Session ctx c σ₀ known₀ t k
  | total {s t : ResponseState} {k : Place → Prop} (before : Session ctx c σ₀ known₀ s k)
      (call : TotalCall ctx s t) : Session ctx c σ₀ known₀ t k
  | explain {s t : ResponseState} {k : Place → Prop} (before : Session ctx c σ₀ known₀ s k)
      (call : ExplainCall ctx c k s t) : Session ctx c σ₀ known₀ t k
  | query {s t : ResponseState} {k : Place → Prop} (before : Session ctx c σ₀ known₀ s k)
      (call : QueryCall ctx c k s t) : Session ctx c σ₀ known₀ t k
  | required {s t : ResponseState} {k : Place → Prop} (before : Session ctx c σ₀ known₀ s k)
      (call : RequiredCall ctx c k s t) : Session ctx c σ₀ known₀ t k

variable {ctx : eval.context.Ctx} {c : Ctx} {σ σ' : ResponseState} {known : Place → Prop}

/-- The invariant of a state from the invariant of its heap and memo. -/
theorem ResponseState.Holds.intro {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {flag : Bool} {es : List Entry} (inv : ResponseInv ctx heap c memo es)
    (total : flag = true → TotalLaw c es) (entries : ∀ π, known π → HasEntry es π) :
    ResponseState.Holds ⟨heap,memo,flag⟩ ctx c known :=
  ⟨es,inv,total,entries⟩

/-- The state after the evaluation of the roots: every root place has an entry. -/
theorem ResponseState.Holds.evaluated {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {es : List Entry} (env : AnswerEnv ctx heap c memo es) (law : EvalLaw c es) :
    ResponseState.Holds ⟨heap,memo,false⟩ ctx c c.RootPlace :=
  ResponseState.Holds.intro (flag := false) (ResponseInv.ofEval env law)
    (fun flag => by cases flag) law.2.1

/-- The state at the start of a deferred response (`ResponseInv.try_root`): an empty memo. -/
theorem ResponseState.Holds.deferred {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    (inv : ResponseInv ctx heap c memo []) :
    ResponseState.Holds ⟨heap,memo,false⟩ ctx c (fun _ => False) :=
  ResponseState.Holds.intro (flag := false) inv (fun flag => by cases flag)
    (fun _ no => False.elim no)

/-- A returned `try_frame` keeps the invariant. -/
theorem FrameCall.preserves (call : FrameCall ctx σ σ') (inv : σ.Holds ctx c known) :
    σ'.Holds ctx c known := by
  obtain ⟨es,inv,total,entries⟩ := inv
  obtain ⟨M,host,m,live,state,next,prior,word,cell,inst,label,id,g,capacity,j,l,out,
    width,here,passed,hi,hl,room,slots,miss,call,rfl⟩ := call
  obtain ⟨next',⟨id',out',made,-,inv',-⟩ | ⟨reason,stop,-⟩⟩ :=
    inv.try_frame width here passed hi hl room slots miss
  · obtain ⟨-,rest⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans made))
    obtain ⟨rfl,-⟩ := Prod.mk.inj rest
    exact ⟨es,inv',total,entries⟩
  · obtain ⟨no,-⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans stop))
    cases no

/-- A returned `run_roots` keeps the invariant, and its places have an entry from then on. -/
theorem RunCall.preserves {ps : List Place} (call : RunCall ctx c known ps σ σ')
    (inv : σ.Holds ctx c known) : σ'.Holds ctx c (fun π => known π ∨ π ∈ ps) := by
  obtain ⟨es,inv,total,entries⟩ := inv
  obtain ⟨M,host,m,initial,prior,roots,stack,out,table,final,
    passed,physical,width,rep,placed,fresh,call,rfl⟩ := call
  obtain ⟨T,-,run⟩ := ResponseInv.run_checked stepRefines stepCursor_proof determinism
    passed physical width inv rep (placed es ⟨inv,total,entries⟩) fresh
  rw [call,spec_ok] at run
  obtain ⟨es',_,-,inv',kept,has,-⟩ := run
  refine ⟨es',inv',?_,?_⟩
  · intro flag
    have same := inv'.total_kept (total flag) kept
    rw [same]
    exact total flag
  · intro π at_
    rcases at_ with old | new
    · obtain ⟨e,he,place⟩ := entries π old
      exact ⟨e,kept.subset he,place⟩
    · exact has π new

/-- A returned `try_family_places` keeps the invariant. -/
theorem FamilyCall.preserves (call : FamilyCall ctx σ σ') (inv : σ.Holds ctx c known) :
    σ'.Holds ctx c known := by
  obtain ⟨es,inv,total,entries⟩ := inv
  obtain ⟨M,host,m,live,state,next,prior,cell,word,inst,stride,j,raw,ms,roots,places,available,
    out,access,width,here,passed,hdef,input,members,hi,empty,size,physical,call,rfl⟩ := call
  have run := inv.family_places access width here passed hdef input members hi empty size physical
  rw [call,spec_ok] at run
  obtain ⟨-,inv',-⟩ := run
  exact ⟨es,inv',total,entries⟩

/-- A returned `try_total` keeps the invariant: its memo is an answer for every place of the
request and holds every entry of the memo before. -/
theorem TotalCall.preserves (call : TotalCall ctx σ σ') (inv : σ.Holds ctx c known) :
    σ'.Holds ctx c known := by
  obtain ⟨es,inv,-,entries⟩ := inv
  obtain ⟨M,host,m,live,state,prior,word,entry,place,cell,item,table,out,
    access,frames,fresh,width,here,paid,call,rfl⟩ := call
  obtain ⟨T,-,run⟩ := ResponseInv.try_total stepRefines stepCursor_proof determinism
    access frames fresh width here paid inv
  rw [call,spec_ok] at run
  obtain ⟨-,es',inv',law,sub,-⟩ := run
  refine ⟨es',inv',fun _ => law,?_⟩
  intro π old
  obtain ⟨e,he,at_⟩ := entries π old
  exact ⟨e,sub he,at_⟩

/-- A returned `try_explain` keeps the invariant. -/
theorem ExplainCall.preserves (call : ExplainCall ctx c known σ σ')
    (inv : σ.Holds ctx c known) : σ'.Holds ctx c known := by
  obtain ⟨es,inv,total,entries⟩ := inv
  obtain ⟨M,host,m,initial,live,word,entry,place,π,xs,replay,
    physical,width,hp,has,call,rfl⟩ := call
  obtain ⟨r,replay',made,ext,valid,result⟩ := ResponseInv.explain stepRefines stepCursor_proof
    determinism inv hp (has es ⟨inv,total,entries⟩) physical width
  obtain ⟨same,heapEq⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans made))
  subst same
  subst heapEq
  have done : ExplanationOk host m initial live word.val entry.val ctx c σ.memo es π _ xs := result
  exact ⟨es,inv.explained ext valid done,total,entries⟩

/-- A returned `try_query` keeps the invariant. -/
theorem QueryCall.preserves (call : QueryCall ctx c known σ σ') (inv : σ.Holds ctx c known) :
    σ'.Holds ctx c known := by
  obtain ⟨es,inv,total,entries⟩ := inv
  obtain ⟨M,host,m,live,state,prior,place,π,r,graphs,flag,hp,has,-,done,returned,rfl⟩ := call
  obtain ⟨-,-,inv',-⟩ := inv.query (total flag) hp (has es ⟨inv,total,entries⟩) returned done
  exact ⟨es,inv',fun _ => total flag,entries⟩

/-- A returned `try_required` keeps the invariant. -/
theorem RequiredCall.preserves (call : RequiredCall ctx c known σ σ') (inv : σ.Holds ctx c known) :
    σ'.Holds ctx c known := by
  obtain ⟨es,inv,total,entries⟩ := inv
  obtain ⟨M,host,m,live,state,prior,place,π,r,keys,flag,hp,has,-,done,returned,rfl⟩ := call
  obtain ⟨-,-,inv',-⟩ := inv.required (total flag) hp (has es ⟨inv,total,entries⟩) returned done
  exact ⟨es,inv',fun _ => total flag,entries⟩

/-- **Sequences of calls keep the invariant.** After any finite sequence of returned calls of
`try_frame`, `run_roots`, `try_family_places`, `try_total`, `try_explain`, `try_query` and
`try_required`, each on the heap and the memo that the call before leaves, the invariant holds. So
the next call has the premises about heap and memo of its theorem (`ResponseInv.try_frame`,
`ResponseInv.run_checked`, `ResponseInv.family_places`, `ResponseInv.try_total`,
`ResponseInv.explain`, `ResponseInv.query`, `ResponseInv.required`, `ResponseInv.read`). -/
theorem Session.holds {σ₀ σ : ResponseState} {known₀ known : Place → Prop}
    (calls : Session ctx c σ₀ known₀ σ known) (first : σ₀.Holds ctx c known₀) :
    σ.Holds ctx c known := by
  induction calls with
  | start => exact first
  | frame _ call ih => exact call.preserves ih
  | run _ call ih => exact call.preserves ih
  | family _ call ih => exact call.preserves ih
  | total _ call ih => exact call.preserves ih
  | explain _ call ih => exact call.preserves ih
  | query _ call ih => exact call.preserves ih
  | required _ call ih => exact call.preserves ih

/-- A read of the memo at a state that holds: a known place has an entry, and the outcome read
is the outcome that every answer of the context gives the place. -/
theorem ResponseState.Holds.read (inv : σ.Holds ctx c known) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val σ.heap p π) :
    eval.reads.get σ.memo p ⦃ r => match r with
      | none => ¬ known π
      | some o => ∃ out, OutcomeRep ctx.program.exprs.nodes.val σ.heap o out ∧
          ∀ A, IsAnswer c A → ∀ a ∈ A, a.place = π → a.outcome = out ⦄ := by
  obtain ⟨es,inv,-,entries⟩ := inv
  refine spec_mono (inv.read hp) ?_
  intro r post
  cases r with
  | none => exact fun at_ => post (entries π at_)
  | some o =>
    obtain ⟨e,-,-,rep,same⟩ := post
    exact ⟨e.outcome,rep,same⟩

/-- An explanation asked at a state that holds, at a place that has an entry: the checked call
meets `CheckedExplanation` on the entries that the state stands for. -/
theorem ResponseState.Holds.explain (inv : σ.Holds ctx c known) {place : eval.outcome.Place}
    {π : Place} (hp : PlaceRep ctx.program.exprs.nodes.val σ.heap place π)
    (has : ∀ es, σ.Means ctx c known es → HasEntry es π) :
    ∃ es, CheckedExplanation ctx σ.heap c σ.memo es place π
      (σ.heap.cells.val.length + machineWork c es) := by
  obtain ⟨es,inv,total,entries⟩ := inv
  exact ⟨es,ResponseInv.explain stepRefines stepCursor_proof determinism inv hp
    (has es ⟨inv,total,entries⟩)⟩

/-- A returned `try_query` at a state that holds and has the memo of `try_total`: the graphs are
those of `QueryGood`. -/
theorem ResponseState.Holds.query {M : Type} {m : Execution.Machine}
    {live : M → List Event → Prop} {prior : List Event} (inv : σ.Holds ctx c known)
    (flag : σ.total = true) {place : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val σ.heap place π)
    (has : ∀ es, σ.Means ctx c known es → HasEntry es π)
    {r : core.result.Result (eval.query.graph.KeyGraph × eval.query.graph.KeyGraph)
      eval.storage.Stop × eval.heap.Heap × M}
    {graphs : eval.query.graph.KeyGraph × eval.query.graph.KeyGraph} (returned : r.1 = .Ok graphs)
    (done : WorldEnded m live prior id (eval.query ctx σ.heap σ.memo place) r) :
    QueryGood c π graphs := by
  obtain ⟨es,inv,total,entries⟩ := inv
  exact (inv.query (total flag) hp (has es ⟨inv,total,entries⟩) returned done).1

/-- A returned `try_required` at a state that holds and has the memo of `try_total`: the keys are
those of `RequiredGood`. -/
theorem ResponseState.Holds.required {M : Type} {m : Execution.Machine}
    {live : M → List Event → Prop} {prior : List Event} (inv : σ.Holds ctx c known)
    (flag : σ.total = true) {place : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val σ.heap place π)
    (has : ∀ es, σ.Means ctx c known es → HasEntry es π)
    {r : core.result.Result eval.query.machine.RequiredKeys eval.storage.Stop × eval.heap.Heap × M}
    {keys : eval.query.machine.RequiredKeys} (returned : r.1 = .Ok keys)
    (done : WorldEnded m live prior id (eval.required ctx σ.heap σ.memo place) r) :
    RequiredGood c π r.2.1 keys := by
  obtain ⟨es,inv,total,entries⟩ := inv
  exact (inv.required (total flag) hp (has es ⟨inv,total,entries⟩) returned done).1

end Lemma.Machine

namespace Lemma.Proofs

open Lemma.Ir

/-- **The calls of a response after admission.** After the checks of `admitted_runtime` and a
returned checked evaluation of the roots, every finite sequence of returned calls of Core on the
heap and the memo of the evaluation keeps the invariant of the retained state, and every root
place is a known place of it. -/
theorem admitted_session {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Usize.numBits)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.evaluate_reserved host ctx heap initial = ok (.Ok (memo, roots), finished))
    {σ : Lemma.Machine.ResponseState} {known : Place → Prop}
    (calls : Lemma.Machine.Session ctx c ⟨finished,memo,false⟩ c.RootPlace σ known) :
    σ.Holds ctx c known := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have hc := admitted_fits planRep planned hc
  obtain ⟨E, hE⟩ := setup.structural.evaluate
  have check := checkedRoots physical width rep wf init hc hd setup hE
  rw [call, spec_ok] at check
  obtain ⟨es, _, -, -, env, law, -⟩ := check
  exact calls.holds (Lemma.Machine.ResponseState.Holds.evaluated env law)

end Lemma.Proofs
