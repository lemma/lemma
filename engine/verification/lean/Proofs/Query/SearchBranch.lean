module
public import Proofs.Query.SearchWitness
public import Proofs.Query.SearchDone

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open AbsStep HeapSpec Lemma.eval PlanRoom QuerySearch QueryTable eval.query.table eval.query.astep
open Lemma.Link.WorldEnsure (Fit from_halt table_room_spec)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word place dense witness entry : Usize} {L : LoopEnv} {look : Look}
    {target : outcome.Place} {mode : eval.query.astep.Mode} {more : alloc.vec.Vec outcome.Place}

/-- A checked step pays for the writes through the actual cursor. Its result,
including an index stop, agrees with the direct step on that cursor. `Q` holds of the writes. -/
def ResumeWrites (step : SearchStep M) (m : Machine) (live : M → List Event → Prop)
    (look : Look) (target : outcome.Place) (h : heap.Heap) (memo : outcome.Memo)
    (cursor : Usize) (Q : List Event → Prop) : Prop :=
  ∀ state prior, live state prior → Passed m prior →
    ∃ xs, Q xs ∧ ∃ mid,
      (live mid (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
        ∀ r dst, concrete_step look h memo target cursor = ok (r,dst) →
          step.resume state look h memo target cursor = ok (r,mid,dst)) ∨
      ∃ reason dst, step.resume state look h memo target cursor =
        ok (.Err (.Stop reason),mid,dst) ∧ GrowthStop m (prior ++ xs) reason

theorem ResumeWrites.mono {step : SearchStep M} {h : heap.Heap} {memo : outcome.Memo}
    {cursor : Usize} {Q R : List Event → Prop}
    (run : ResumeWrites step m live look target h memo cursor Q) (le : ∀ xs, Q xs → R xs) :
    ResumeWrites step m live look target h memo cursor R := fun state prior here paid =>
  let ⟨xs,q,rest⟩ := run state prior here paid
  ⟨xs,le xs q,rest⟩

/-- The writes of the step have a layout on the machine. -/
def ResumeAt (step : SearchStep M) (m : Machine) (live : M → List Event → Prop)
    (look : Look) (target : outcome.Place) (h : heap.Heap) (memo : outcome.Memo)
    (cursor : Usize) : Prop :=
  ResumeWrites step m live look target h memo cursor (Addressable m.bits)

structure TurnRoom (bits : Nat) (word place dense witness : Usize) (L : LoopEnv)
    (look : Look) (memo : outcome.Memo) (c : Choices) (g : Gathered)
    (ms : alloc.vec.Vec outcome.Place) (h : heap.Heap) (result : outcome.Stepped) (bound : Nat) : Prop where
  room : bound + 2 ≤ Usize.max
  size : h.cells.val.length + 5 ≤ bound
  space : ∀ a prev any, GatheredRep L.nodes h g a prev any → a.size + 1 ≤ bound
  reads : ∀ v o rs, result = .Done v o → List.Forall₂ (PlaceRep L.nodes h) v.val rs →
    g.reads.val.length + rs.dedup.length < bound
  missing : ms.val.length + 1 ≤ bound
  cells : (bound + 1) * 96 < 2 ^ (bits - 1)
  small : 16 * 8 < 2 ^ (bits - 1)
  bytes : bound * place.val < 2 ^ (bits - 1)
  items : max 65536 h.cells.val.length * 16 < 2 ^ (bits - 1)
  alternatives : ∀ rep ∈ look.reps.reps.val, (3 + repLen rep) * witness.val < 2 ^ (bits - 1)
  frames : ∀ π ∈ L.ps, ∀ ws : alloc.vec.Vec outcome.Outcome,
    ws.val.length = (witnesses L.c π (L.R π).rep L.m).length →
    ws.val ≠ [] → ChoiceRoom bits word place dense witness c memo ws.deref

/-- The caller supplies the checked evaluator contract and bounds on the
physical vectors reached from each successful step. The search tree, cursor
and direct semantics are those of the ordinary loop. -/
theorem ChoiceHost.branch (b : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (step : SearchStep M)
    (H : LoopHyp L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      target mode look.reps)
    (checked : ∀ fs h memo c g ms seen cursor, NodeAt L fs h memo →
      Came L look target h memo cursor →
      SearchPrefix L look target (h,(),memo,c,g,ms,seen,true,cursor) →
      ResumeAt step m live look target h memo cursor)
    (layout : ∀ fs h memo c g ms seen cursor dst result,
      NodeAt L fs h memo → LoopInv L look target (h,(),memo,c,g,ms,seen,true,cursor) →
      SearchPrefix L look target (h,(),memo,c,g,ms,seen,true,cursor) →
      g.reads.val.length ≤ heapRoom → ms.val.length ≤ heapRoom → c.pool.val.length ≤ heapRoom →
      concrete_step look h memo target 0#usize = ok (.Ok result,dst) →
      Kept L.nodes L.heap0 dst → Fit dst 0 →
      CtxRep look.ctx dst L.c ∧ WfCtx look.ctx dst ∧
        ∃ bound, TurnRoom m.bits word place dense witness L look memo c g ms dst result bound) :
    SearchBranch host m live step L look target mode more := by
  intro h state memo c g ms seen cursor prior here paid inv sized
  obtain ⟨fs,lfs,current,acc,came⟩ := inv.2.1 rfl
  have kept := inv.1
  obtain ⟨_,_,entries,unique,_,_⟩ := live_facts H.wit current
  have node : NodeAt L lfs h memo := ⟨current.2.2.2.1,kept,entries,unique⟩
  have measure : loopMeasure L (h,(),memo,c,g,ms,seen,true,cursor) =
      L.TB + 1 - rankAux L.B L.D fs := by simp [loopMeasure,rankC_eq current.1]
  rw [measure]
  obtain ⟨r1,reads,hr⟩ := spec_imp_exists (table_room_spec g.reads.len)
  cases r1 with
  | Err reason =>
    simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    subst hr
    exact ⟨[],by simp [Addressable],.inl ⟨by simpa using here,by simpa using paid,rfl,fun _ eq => (nomatch eq),kept,rfl⟩⟩
  | Ok u =>
  obtain ⟨r2,missing,hm⟩ := spec_imp_exists (table_room_spec ms.len)
  cases r2 with
  | Err reason =>
    simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    subst hm
    exact ⟨[],by simp [Addressable],.inl ⟨by simpa using here,by simpa using paid,rfl,fun _ eq => (nomatch eq),kept,rfl⟩⟩
  | Ok w =>
  obtain ⟨r3,pool,hp⟩ := spec_imp_exists (table_room_spec c.pool.len)
  cases r3 with
  | Err reason =>
    simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,pool,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    subst hp
    exact ⟨[],by simp [Addressable],.inl ⟨by simpa using here,by simpa using paid,rfl,fun _ eq => (nomatch eq),kept,rfl⟩⟩
  | Ok z =>
  replace hr : g.reads.val.length ≤ heapRoom := by simpa using hr
  replace hm : ms.val.length ≤ heapRoom := by simpa using hm
  replace hp : c.pool.val.length ≤ heapRoom := by simpa using hp
  obtain ⟨xs,cx,mid,⟨active,pass,agree⟩ | ⟨reason,dst,call,stop⟩⟩ :=
    checked lfs h memo c g ms seen cursor node came sized state prior here paid
  case inr =>
    simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,pool,bind_ok,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact SearchTurn.denied cx paid stop dst mid
  obtain ⟨result,dst,direct,ext,post⟩ := H.node lfs h memo node.reach kept entries unique
  have plain := (H.cursor node came).trans direct
  have call := agree result dst plain
  have hk := kept.trans ext
  cases result with
  | Err reason =>
    simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,pool,bind_ok,call,uncurry,
      Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep.resume,plain,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    subst post
    exact ⟨xs,cx,.inl ⟨active,pass,rfl,fun _ eq => (nomatch eq),hk,rfl⟩⟩
  | Ok value =>
  have extend := sized.advance H inv direct
  rw [measure] at extend
  have next := live_mono ext.1 current
  have accumulated := accAt_mono ext.1 acc
  cases value with
  | Done v o =>
    obtain ⟨fit,rs,O,rep,sem,_⟩ := post
    obtain ⟨_,_,bound,space⟩ := layout lfs h memo c g ms seen cursor dst _ node inv sized hr hm hp
      direct hk fit
    have leaf : L.K lfs = .leaf (.done rs O) := by simp only [LoopEnv.K,kindOf,sem]
    have len : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
    exact b.completed merge width paid cx active pass step h dst mode memo c g ms seen cursor
      reads missing pool plain call H.wfe hk (by rw [len]; exact rep.1) rep.2
      (by unfold Fit at fit ⊢; omega) hm H.wit H.fixed next extend accumulated leaf
      (Nat.le_of_add_right_le space.size) space.space (space.reads v o rs rfl rep.1)
      space.room space.cells space.small space.bytes
  | Need q k =>
    obtain ⟨fit,π,represented,need,fresh⟩ := post
    obtain ⟨env,wf,bound,space⟩ := layout lfs h memo c g ms seen cursor dst _ node inv sized hr hm hp
      direct hk fit
    obtain ⟨r,found,none,known⟩ := spec_imp_exists (readReps_rep_mem_spec H.wfe hk.2.1
      (readRepsRep_mono hk.1 H.repsRep) represented)
    cases r with
    | none =>
      have leaf : L.K lfs = .leaf (.miss π) := by
        simp only [LoopEnv.K,kindOf,need,none.mp rfl,↓reduceIte]
      exact b.miss merge width paid cx active pass step h dst mode memo c g ms seen cursor
        reads missing pool plain call found H.wfe hk represented (by unfold Fit at fit ⊢; omega)
        hm H.wit H.fixed next extend accumulated leaf
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right space.missing 1)) space.cells)
        space.small (lt_of_le_of_lt (Nat.mul_le_mul_right _ space.missing) space.bytes)
    | some rep =>
      obtain ⟨inside,_,member⟩ := known rep rfl
      exact b.represented strict width paid cx active pass step h dst mode memo c g ms seen cursor
        reads missing pool plain call found H.toLoopFacts env wf hk represented fit hm hp next extend accumulated
        node direct need fresh
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (space.size.trans (Nat.le_succ bound))) space.cells)
        space.items (space.alternatives rep member) (space.frames π inside)

end Lemma.Ir.Execution
