module
public import Proofs.Query.SearchOperator
public import Proofs.Query.RustSearchAt

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open HeapSpec Lemma.eval QuerySearch eval.query.astep RecordJoin QueryDepthW

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {look : Look} {target : outcome.Place} {h initial : heap.Heap}
    {memo : outcome.Memo} {cursor : Usize} {fs : List LFrame}
    {mode : eval.query.astep.Mode} {π : Place} {w : Late.World} {A : Annotations}
    {ps : List Place} {R : Place → ARec} {fixed : List outcome.Entry} {F : List Entry}

open PlanRoom QueryTable
open Lemma.Link.WorldEnsure (Fit)
open eval.query.table

/-- Successful completion and suspension preserve the exact heap, pending
    vector and ordered gathered outcomes of the ordinary search. -/
abbrev MatchedSearch (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (L : LoopEnv) (look : Look) (target : outcome.Place) (more : alloc.vec.Vec outcome.Place)
    (mode : eval.query.astep.Mode) (fixed : Slice outcome.Entry) :=
  SearchEnded m live prior L look target more (fun z =>
    try_search plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep
      L.heap0 look target mode fixed more () = ok z)

/-- Capacity bounds for the steps reached in one search. The sizes of memo
operands are charged at the node where they are read. -/
structure SearchSpace (P : SearchAt w A look initial ps R target π mode fixed F)
    (bits : Nat) (word place dense witness : Usize) (more : alloc.vec.Vec outcome.Place)
    (W : Nat) : Prop where
  program : planWork w.ctx.prog w.ctx.ann ≤ W
  request : w.ctx.requestIndex ≤ W
  layout : ∃ E, StepLayout bits E W ∧ π ∈ E.map (·.place)
  capacity : ∀ h memo c g ms seen cursor,
    SearchPrefix P.loop look target (h,(),memo,c,g,ms,seen,true,cursor) →
    h.cells.val.length + suppliedCost w.ctx π ≤ W
  weighted : ∀ fs h memo, NodeAt P.loop fs h memo →
    ∀ q o, Memo.ofEntries (nodeEntries F fs) q = some o → o.listLen * (w.ctx.prog.maxKey + 1) ≤ W
  cells : (W + 4) * 96 < 2 ^ (bits - 1)
  items : max 65536 (W + 1) * 16 < 2 ^ (bits - 1)
  data : fixed.length * dense.val < 2 ^ (bits - 1)
  index : max 16 (4 * fixed.length) * word.val < 2 ^ (bits - 1)
  turn : ∀ fs h memo c g ms seen cursor dst result,
    NodeAt P.loop fs h memo → LoopInv P.loop look target (h,(),memo,c,g,ms,seen,true,cursor) →
    SearchPrefix P.loop look target (h,(),memo,c,g,ms,seen,true,cursor) →
    g.reads.val.length ≤ heapRoom → ms.val.length ≤ heapRoom → c.pool.val.length ≤ heapRoom →
    concrete_step look h memo target 0#usize = ok (.Ok result,dst) →
    Kept P.loop.nodes initial dst → Fit dst 0 →
    ∃ bound, TurnRoom bits word place dense witness P.loop look memo c g ms dst result bound
  finish : ∀ h memo c g ms seen cursor, Final P.loop h g ms seen →
    SearchPrefix P.loop look target (h,(),memo,c,g,ms,seen,false,cursor) →
    (more.val.length + ms.val.length) * place.val < 2 ^ (bits - 1)

/-- The complete checked search uses the same host from the fixed memo
through the final join. A refused write ends the search at that prefix. -/
theorem ChoiceHost.checked_search {word place dense witness entry : Usize}
    (b : ChoiceHost host m live word place dense witness) (strict : StrictHost host m live)
    (merge : MergeHost host m live word entry) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    (P : SearchAt w A look initial ps R target π mode fixed F)
    (src : Slice outcome.Entry) (more : alloc.vec.Vec outcome.Place)
    (same : src.val = fixed) (hmore : more.val.length ≤ heapRoom)
    {W : Nat} (space : SearchSpace P m.bits word place dense witness more W)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next π n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host) initial look target mode src more state
      ⦃ MatchedSearch m live prior P.loop look target more mode src ⦄ := by
  refine b.search_of_branch merge width here paid entries _ P.hyp src more same
    P.env.wf.2.2.1 P.env.small P.fixRep P.fix.nodup hmore
    (by rw [same]; exact space.data) (by rw [same]; exact space.index)
    (by have := space.cells; omega) space.finish ?_
  apply b.branch strict merge width _ P.hyp
  · intro fs h memo c g ms seen cursor node came sized
    obtain ⟨n,read⟩ := ExprRep.node P.rep.2
    have cap := space.capacity h memo c g ms seen cursor sized
    by_cases given : ∃ lu fb, n = .Given lu fb
    · obtain ⟨lu,fb,rfl⟩ := given
      exact strict.resume_given width P node came read P.parts space.program space.request cap
        space.cells space.items
    obtain ⟨E,layout,mem⟩ := space.layout
    exact resume_ordinary width P node came read (fun l fb eq => given ⟨l,fb,eq⟩) P.parts
      space.program (by omega) (space.weighted fs h memo node) layout mem physical retains
  · intro fs h memo c g ms seen cursor dst result node inv sized hr hm hp call kept fit
    have env := P.env.mono kept.1 kept.2.1 kept.2.2
    exact ⟨env.ctxRep,env.wf,space.turn fs h memo c g ms seen cursor dst result node inv sized hr hm hp
      call kept fit⟩

end Lemma.Ir.Execution
