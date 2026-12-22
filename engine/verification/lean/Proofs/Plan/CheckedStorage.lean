module
public import Proofs.Plan.TypeRecord
public import Proofs.Plan.InferenceRoom
public import Proofs.Reasons.BinderHost

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open plan.typing plan.occurrences

structure ReadHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop where
  width : m.bits = Usize.numBits
  words : FreshHost Usize host m live s.word
  copies : BinderHost host m live s.copies
  limbs : FreshHost U32 host m live 4#usize
  dimensionRows : FreshHost (alloc.vec.Vec (Usize × plan.measures.Wide)) host m live s.row
  operandsCopy : FreshHost (Usize × Usize) host m live s.rankPair

structure InferenceHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop where
  copies : BinderHost host m live s.copies
  scopes : ∀ {state prior} (t : Typer), live state prior →
    s.scopes.At host m live s.scope state prior t.scopes
  table : TypeHost host m live s.word s.entry s.row s.memo
  rows : ∀ {state prior} (memo : TypeMemo) (x : Usize), live state prior →
    resultSpace memo x s.memo host m live s.result state prior
  frames : ∀ {state prior} (stack : alloc.vec.Vec plan.typing.Frame), live state prior →
    s.stack.At host m live s.frame state prior stack
  limbs : FreshHost U32 host m live 4#usize
  dimensionRows : FreshHost (alloc.vec.Vec (Usize × plan.measures.Wide)) host m live s.row
  operandsCopy : FreshHost (Usize × Usize) host m live s.rankPair
  operands : ∀ {state prior} (f : plan.typing.Frame), live state prior →
    (s.children f.expr f.scope).At host m live s.operand state prior f.kids
  pendingNames : ∀ {state prior} (q : alloc.vec.Vec (Usize × plan.typing.Scope)), live state prior →
    s.pendingNames.At host m live s.resolution state prior q
  dimensionTerms : ∀ {state prior} (q : alloc.vec.Vec (Usize × plan.measures.Wide)), live state prior →
    s.dimensionTerms.At host m live s.term state prior q
  measureQueue : ∀ {state prior} (q : alloc.vec.Vec Usize), live state prior →
    s.measureQueue.At host m live s.word state prior q
  rankingQueue : ∀ {state prior} (q : alloc.vec.Vec plan.ranking.Item), live state prior →
    s.rankingQueue.At host m live s.rankingItem state prior q

theorem InferenceHost.toReadHost {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {s : InferenceLayout} (p : InferenceHost host m live s) :
    ReadHost host m live s :=
  ⟨p.table.index.width,p.table.index.slots,p.copies,p.limbs,p.dimensionRows,p.operandsCopy⟩

structure ObservedHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop
    extends ReadHost host m live s where
  pendingNames : ∀ {state prior} (q : alloc.vec.Vec (Usize × plan.typing.Scope)), live state prior →
    ∃ cap, AtCapacity cap host m live s.resolution state prior q
  dimensionTerms : ∀ {state prior} (q : alloc.vec.Vec (Usize × plan.measures.Wide)), live state prior →
    ∃ cap, AtCapacity cap host m live s.term state prior q
  measureQueue : ∀ {state prior} (q : alloc.vec.Vec Usize), live state prior →
    ∃ cap, AtCapacity cap host m live s.word state prior q
  rankingQueue : ∀ {state prior} (q : alloc.vec.Vec plan.ranking.Item), live state prior →
    ∃ cap, AtCapacity cap host m live s.rankingItem state prior q

structure StepHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop
    extends ObservedHost host m live s where
  scopes : ∀ {state prior} (t : Typer), live state prior →
    ∃ available, AtCapacity available host m live s.scope state prior t.scopes

/-- The receiving frame may be updated after a cache hit or after
publishing a newly inferred type. These two paths have different histories. -/
def deliveryAt (s : InferenceLayout) (prior : List Event) (memo : TypeMemo)
    (x : Usize) (value : Option ir.syntax.Ty) (store : Bool) :=
  if store then prior ++ (s.copies.sizes.cached value ++
    recordEvents memo x s.memo s.word s.entry s.row s.result)
  else prior ++ s.copies.sizes.cached value

structure TurnSpace {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) (prior : List Event)
    (stack : alloc.vec.Vec plan.typing.Frame) (memo : TypeMemo) (x : Usize)
    (parent : plan.typing.Frame) (value : Option ir.syntax.Ty) (store : Bool) : Prop where
  copies : BinderHost host m live s.copies
  table : MemoSpace host m live s.word s.entry s.row s.memo memo
    (publishAt (prior ++ s.copies.sizes.cached value) s.memo s.result memo)
  rows : ∀ {state}, live state (prior ++ s.copies.sizes.cached value) →
    resultSpace memo x s.memo host m live s.result state (prior ++ s.copies.sizes.cached value)
  frames : ∀ {state}, live state prior → s.stack.At host m live s.frame state prior stack
  operands : ∀ {state}, live state (deliveryAt s prior memo x value store) →
    (s.children parent.expr parent.scope).At host m live s.operand state
      (deliveryAt s prior memo x value store) parent.kids

theorem InferenceHost.turn {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {s : InferenceLayout} (physical : InferenceHost host m live s)
    (prior : List Event) (stack : alloc.vec.Vec plan.typing.Frame) (memo : TypeMemo) (x : Usize)
    (parent : plan.typing.Frame) (value : Option ir.syntax.Ty) (store : Bool) :
    TurnSpace host m live s prior stack memo x parent value store :=
  ⟨physical.copies,physical.table.space memo _,physical.rows memo x,
    physical.frames stack,physical.operands parent⟩

/-- Each observation is local to the history immediately before that write. -/
structure TurnHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop
    extends StepHost host m live s where
  frames : ∀ prior (stack : alloc.vec.Vec plan.typing.Frame), ∃ g : Growth,
    ∀ {state}, live state prior → g.At host m live s.frame state prior stack
  operands : ∀ prior (parent : plan.typing.Frame), ∃ g : Growth,
    ∀ {state}, live state prior → g.At host m live s.operand state prior parent.kids
  results : ∀ prior memo x, ∃ g : TypeGrowth,
    ∀ {state}, live state prior → resultSpace memo x g host m live s.result state prior
  rows : ∀ prior (memo : TypeMemo), ∃ g : Growth,
    ∀ {state}, live state prior → g.At host m live s.row state prior memo.rows
  entries : ∀ prior (memo : TypeMemo), ∃ g : Growth,
    ∀ {state}, live state prior → g.At host m live s.entry state prior memo.index.entries

theorem TurnHost.held {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {s : InferenceLayout} (physical : TurnHost host m live s)
    (prior : List Event) (stack : alloc.vec.Vec plan.typing.Frame) (memo : TypeMemo)
    (x : Usize) (parent : plan.typing.Frame) (value : Option ir.syntax.Ty) (store : Bool) :
    ∃ (g : TypeGrowth) (frames kids : Growth),
      TurnSpace host m live { s with memo := g, stack := frames, children := fun _ _ => kids }
        prior stack memo x parent value store := by
  let copied := prior ++ s.copies.sizes.cached value
  obtain ⟨initial,record⟩ := physical.results copied memo x
  let base := publishAt copied initial s.result memo
  obtain ⟨rows,row⟩ := physical.rows base memo
  obtain ⟨entries,entry⟩ := physical.entries (base ++ rows.push s.row.val memo.rows.val.length) memo
  let g := { initial with rows := rows, entries := entries }
  obtain ⟨frames,frame⟩ := physical.frames prior stack
  obtain ⟨kids,operand⟩ := physical.operands
    (deliveryAt { s with memo := g } prior memo x value store) parent
  refine ⟨g,frames,kids,physical.copies,⟨physical.width,physical.words,row,entry⟩,?_,frame,operand⟩
  intro state alive
  have observed := record alive
  unfold resultSpace at observed ⊢
  exact observed

end Lemma.Link.PlanRoom

namespace Lemma.Link.SC

abbrev directReports := plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer

namespace DiscoveryWriter

open plan.reports CopyTrace

variable {α β : Type}

abbrev ReadResult (M α : Type) := Result (core.result.Result α eval.storage.Stop × M)

abbrev ReadCall (α : Type) := ∀ {M : Type}, ReportBuffer M → M → ReadResult M α

/-- The direct verdict and its checked execution have the same value.
Only temporary inference requests can occur during this call. -/
def ScheduledRead (run : ReadCall α) (x : α) : Prop :=
  ∀ layout : InferenceLayout, ∃ requests : List Event,
    (layout.Fits → Addressable 64 requests) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    PlanRoom.InferenceHost host m live layout → live state prior → Passed m prior →
      (checked m live).Returns (prior ++ requests) (run (ReportBuffer.Blanket host) state) x

/-- The suffix is determined only after observing the physical buffers.
A refusal ends the suffix before any continuation runs. -/
def ObservedRead {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (layout : InferenceLayout)
    (run : ReadCall α) (x : α) (nested : Bool := true) : Prop :=
  ∀ {state prior}, live state prior → Passed m prior →
    ∃ requests : List Event, layout.ReadSize nested requests ∧
      (checked m live).Returns (prior ++ requests) (run (ReportBuffer.Blanket host) state) x

structure Checks (run : ReadCall α) (x : α) (nested : Bool := true) : Prop where
  direct : run directReports () = ok (.Ok x,())
  scheduled : ScheduledRead run x
  observed : ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {layout : InferenceLayout},
    PlanRoom.ObservedHost host m live layout → (nested = true → PlanRoom.TurnHost host m live layout) →
      ObservedRead host m live layout run x nested

/-- No recursive call to the type machine is needed to compute a dimension. -/
abbrev LocalRead (run : ReadCall α) (x : α) := Checks run x false

theorem LocalRead.execute {run : ReadCall α} {x : α} (call : LocalRead run x)
    {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} (physical : PlanRoom.ObservedHost host m live layout) :
    ∀ {state prior}, live state prior → Passed m prior →
      ∃ requests : List Event, (layout.Fits → Addressable 64 requests) ∧
        (checked m live).Returns (prior ++ requests) (run (ReportBuffer.Blanket host) state) x := by
  intro state prior here paid
  obtain ⟨requests,size,reply⟩ := call.observed physical (by simp) here paid
  exact ⟨requests,size.wide,reply⟩

variable {nested : Bool}

/-- A fresh reservation always requests the same number of slots. -/
theorem Checks.fixed {run : ReadCall α} {x : α}
    (direct : run directReports () = ok (.Ok x,()))
    (reserve : ∀ layout : InferenceLayout, ∃ requests : List Event,
      layout.ReadSize nested requests ∧
      ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
        {live : M → List Event → Prop} {state : M} {prior : List Event},
      PlanRoom.ReadHost host m live layout → live state prior → Passed m prior →
        (checked m live).Returns (prior ++ requests) (run (ReportBuffer.Blanket host) state) x) :
    Checks run x nested := by
  refine ⟨direct,?_,?_⟩
  · intro layout
    obtain ⟨events,fit,call⟩ := reserve layout
    exact ⟨events,fit.wide,fun physical => call physical.toReadHost⟩
  · intro M host m live layout physical _ state prior here passed
    obtain ⟨events,fit,call⟩ := reserve layout
    exact ⟨events,fit,call physical.toReadHost here passed⟩

theorem Checks.pure (x : α) : Checks (fun _ s => ok (.Ok x,s)) x nested := by
  refine Checks.fixed rfl (fun _ => ⟨[],by constructor <;> simp [Addressable],?_⟩)
  intro M host m live state prior _ here passed
  rw [List.append_nil]
  exact CopyTrace.done _ ⟨here,passed⟩

theorem Checks.constant {run : ReadCall α} (x : α)
    (eq : ∀ {M : Type} (inst : ReportBuffer M) (state : M), run inst state = ok (.Ok x,state)) :
    Checks run x nested := by
  have same : @run = (fun {M : Type} (_ : ReportBuffer M) (state : M) => ok (core.result.Result.Ok x,state)) := by
    funext M inst state
    exact eq inst state
  exact same.symm ▸ Checks.pure x

theorem Checks.thenCall {x : α} {y : β} {first : ReadCall α} {second run : ReadCall β}
    (read : Checks first x nested) (tail : Checks second y nested)
    (success : ∀ {M : Type} (inst : ReportBuffer M) (s next : M),
      first inst s = ok (.Ok x,next) → run inst s = second inst next)
    (failure : ∀ {M : Type} (inst : ReportBuffer M) (s : M) reason next,
      first inst s = ok (.Err reason,next) → run inst s = ok (.Err reason,next)) :
    Checks run y nested := by
  refine ⟨(success _ _ _ read.1).trans tail.1,?_,?_⟩
  · intro layout
    obtain ⟨xs,small,one⟩ := read.2 layout
    obtain ⟨ys,room,two⟩ := tail.2 layout
    refine ⟨xs ++ ys,fun fits => Addressable.append (small fits) (room fits),?_⟩
    intro M host m live state prior physical here passed
    rw [← List.append_assoc]
    refine (one physical here passed).thenCall ?_ (fun _ _ h => failure _ _ _ _ h)
    intro mid call valid
    simp only [success _ _ _ call]
    exact two physical valid.1 valid.2
  · intro M host m live layout physical infer state prior here passed
    obtain ⟨xs,small,mid,⟨call,alive,okMid⟩ | ⟨reason,call,stop⟩⟩ :=
      read.observed physical infer here passed
    · obtain ⟨ys,room,result⟩ := tail.observed physical infer alive okMid
      refine ⟨xs ++ ys,⟨fun h => (small.wide h).append (room.wide h),
        fun localCall h => (small.native localCall h).append (room.native localCall h)⟩,?_⟩
      simp only [← List.append_assoc,success _ _ _ call]
      exact result
    · exact ⟨xs,small,mid,.inr ⟨reason,failure _ _ _ _ call,stop⟩⟩

/-- The caller owns the queue at entry. On success it receives the
same prefix and one new item, even if the capacity already sufficed. -/
def enqueueOwned {α M : Type} (host : eval.storage.Storage M) (state : M)
    (queue : alloc.vec.Vec α) (item : α) : ReadResult M (alloc.vec.Vec α) := do
  let (r,next,out) ← eval.storage.append host state queue item
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue _ => ok (.Ok out,next)
  | .Break residual =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec α) (core.convert.FromSame eval.storage.Stop) residual
    ok (reason,next)

/-- The append uses the capacity observed on its own vector. Two calls
with the same length can therefore have different allocation histories. -/
theorem enqueueAt {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {stride : Usize}
    {queue out : alloc.vec.Vec α} {item : α} {available : Nat}
    (physical : AtCapacity available host m live stride state prior queue)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (room : queue.val.length < Usize.max) (push : queue.push item = ok out) :
    (checked m live).Returns (prior ++ appendEvents available stride.val queue.val.length)
      (enqueueOwned host state queue item) out := by
  obtain ⟨⟨result,next,cells⟩,call,post⟩ := Lemma.Proofs.spec_imp_exists
    (AtCapacity.append_checked physical item here passed width room)
  refine ⟨next,?_⟩
  simp only [DiscoveryWriter.enqueueOwned,call,uncurry,bind_ok]
  cases result with
  | Ok k =>
    obtain ⟨_,written,active,granted,_⟩ := post
    rw [push,ok.injEq] at written
    change out = cells at written
    subst cells
    exact .inl ⟨by simp [core.result.Result.Insts.CoreOpsTry.branch],active,granted⟩
  | Err reason =>
    obtain ⟨kind,_,fail⟩ := post
    refine .inr ⟨reason,by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],(queue.val.length + 1) * stride.val,?_⟩
    rcases kind with rfl | rfl
    · exact .inl ⟨rfl,by simpa [stopAt] using fail []⟩
    · exact .inr ⟨rfl,by simpa [stopAt] using fail []⟩

theorem Checks.enqueue {α : Type} (queue : alloc.vec.Vec α) (item : α)
    (room : queue.val.length < Usize.max) (bound : queue.val.length < nodeLimit)
    (run : ReadCall (alloc.vec.Vec α)) (growth : InferenceLayout → Growth)
    (stride : InferenceLayout → Usize)
    (fits : ∀ s, InferenceLayout.Fits s → (stride s).val ≤ 128)
    (narrow : nested = false → ∀ s, InferenceLayout.Native s →
      System.Platform.numBits = 32 → (stride s).val ≤ 24)
    (direct : run directReports () = (do
      let out ← alloc.vec.Vec.push queue item
      ok (.Ok out,())))
    (calls : ∀ {M : Type} (host : eval.storage.Storage M) (state : M),
      run (ReportBuffer.Blanket host) state = DiscoveryWriter.enqueueOwned host state queue item)
    (space : ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine} {layout : InferenceLayout}
      {live : M → List Event → Prop} {state prior}, PlanRoom.InferenceHost host m live layout →
      live state prior → (growth layout).At host m live (stride layout) state prior queue)
    (observed : ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine} {layout : InferenceLayout}
      {live : M → List Event → Prop} {state prior}, PlanRoom.ObservedHost host m live layout →
      live state prior → ∃ cap, AtCapacity cap host m live (stride layout) state prior queue) :
    ∃ out, Checks run out nested ∧ out.val = queue.val ++ [item] := by
  obtain ⟨out,push,contents⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.push_spec queue item room)
  refine ⟨out,⟨?_,fun layout => ⟨(growth layout).push (stride layout).val queue.val.length,?_,?_⟩,?_⟩,contents⟩
  · exact direct.trans (by simp only [push,bind_ok])
  · intro valid
    exact Growth.push_layout _ (InferenceLayout.buffer (by omega) (fits layout valid))
  · intro M host m live state prior physical here passed
    simp only [calls]
    exact enqueueAt (space physical here) here passed physical.table.index.width room push
  · intro M host m live layout physical _ state prior here passed
    obtain ⟨cap,atCap⟩ := observed physical here
    refine ⟨appendEvents cap (stride layout).val queue.val.length,?_,?_⟩
    · have wide : layout.Fits → Addressable 64 (appendEvents cap (stride layout).val queue.val.length) := by
        intro valid
        unfold appendEvents
        split <;> simp [Addressable]
        exact InferenceLayout.buffer (by omega) (fits layout valid)
      refine ⟨wide,fun localCall valid => ?_⟩
      rcases System.Platform.numBits_eq with bits | bits
      · have strideBound := narrow localCall layout valid bits
        have count : queue.val.length + 1 ≤ 2 ^ 26 := by
          have := lt_of_lt_of_le bound (min_le_right _ _)
          unfold wordLimit at this
          rw [bits] at this
          omega
        rw [bits]
        unfold appendEvents
        split <;> simp [Addressable]
        exact lt_of_le_of_lt (Nat.mul_le_mul count strideBound) (by decide)
      · rw [bits]
        exact wide valid.toFits
    · simp only [calls]
      exact enqueueAt atCap here passed physical.width room push

end DiscoveryWriter
end Lemma.Link.SC

namespace Lemma.Link

open SC.DiscoveryWriter

def Classifies (run : ReadCall Bool) (p : Prop) (nested : Bool := true) : Prop :=
  ∃ result, Checks run result nested ∧ (result = true ↔ p)

end Lemma.Link
