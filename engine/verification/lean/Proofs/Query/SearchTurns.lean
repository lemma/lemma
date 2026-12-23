module
public import Proofs.Query.SearchStart
public import Proofs.Query.SearchPrefix
public import Proofs.Query.RustSearchRun

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QuerySearch eval.query.table eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word place dense witness : Usize}

abbrev SearchState (M : Type) := heap.Heap × M × outcome.Memo × Choices × Gathered ×
  alloc.vec.Vec outcome.Place × table.KeyTable × Bool × Usize

abbrev SearchResult (M : Type) := core.result.Result Gathered Halt × heap.Heap ×
  alloc.vec.Vec outcome.Place × M

def SearchState.frame (x : SearchState M) : LState := (x.1,(),x.2.2)

def ordinaryTurn (look : Look) (target : outcome.Place) (mode : eval.query.astep.Mode)
    (more : alloc.vec.Vec outcome.Place) (h : heap.Heap) (memo : outcome.Memo)
    (c : Choices) (g : Gathered) (ms : alloc.vec.Vec outcome.Place) (seen : table.KeyTable)
    (cursor : Usize) :=
  try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
    look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
    target mode more look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps h () memo c g ms seen true cursor

def ordinaryLoop (look : Look) (target : outcome.Place) (mode : eval.query.astep.Mode)
    (more : alloc.vec.Vec outcome.Place) (x : LState) :=
  let (h,_,memo,c,g,ms,seen,searching,cursor) := x
  try_search_loop Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep h
    look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
    target mode more () look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps memo c g ms seen searching cursor

def SearchEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (L : LoopEnv) (look : Look) (target : outcome.Place)
    (more : alloc.vec.Vec outcome.Place) (agree : SearchResult Unit → Prop) : SearchResult M → Prop
  | (r,h,out,next) => ∃ xs, Addressable m.bits xs ∧
      ((live next (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
        agree (r,h,out,()) ∧ (∀ g, r = .Ok g → ∀ κ, Lemma.Size.NodeGrow L look target κ →
          Lemma.Size.Grew L.heap0 (Lemma.Size.treeCost L κ) h) ∧ SearchPost L more (r,h,out)) ∨
      ∃ reason, r = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
        reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)

def SearchTurn (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (L : LoopEnv) (look : Look) (target : outcome.Place) (more : alloc.vec.Vec outcome.Place)
    (n : Nat) (direct : Result (ControlFlow LState (SearchResult Unit))) : ControlFlow (SearchState M) (SearchResult M) → Prop
  | .cont x => ∃ xs, Addressable m.bits xs ∧ live x.2.1 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
      direct = ok (.cont (SearchState.frame x)) ∧
      LoopInv L look target (SearchState.frame x) ∧ loopMeasure L (SearchState.frame x) < n ∧
      SearchPrefix L look target (SearchState.frame x)
  | .done y => SearchEnded m live prior L look target more (fun z => direct = ok (.done z)) y

theorem SearchEnded.prepend {L : LoopEnv} {look : Look} {target : outcome.Place} {more : alloc.vec.Vec outcome.Place}
    {agree : SearchResult Unit → Prop} {xs : List Event} {r : SearchResult M} (h : SearchEnded m live (prior ++ xs) L look target more agree r)
    (space : Addressable m.bits xs) (paid : Passed m prior) : SearchEnded m live prior L look target more agree r := by
  obtain ⟨result,heap,out,next⟩ := r
  obtain ⟨ys,sy,post⟩ := h
  refine ⟨_,space.append sy,?_⟩
  rw [← List.append_assoc]
  rcases post with ok | ⟨reason,eq,stop,_⟩
  · exact .inl ok
  · have failure := stop
    rw [List.append_assoc] at failure
    exact .inr ⟨reason,eq,stop,failure.denied paid (space.append sy)⟩

def SearchBranch (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (step : SearchStep M) (L : LoopEnv) (look : Look) (target : outcome.Place)
    (mode : eval.query.astep.Mode) (more : alloc.vec.Vec outcome.Place) : Prop :=
  ∀ h state memo c g ms seen cursor events,
      live state events → Passed m events →
      LoopInv L look target (h,(),memo,c,g,ms,seen,true,cursor) →
      SearchPrefix L look target (h,(),memo,c,g,ms,seen,true,cursor) →
      try_search_loop.body (SearchBuffer.Blanket host) step
        look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
        target mode more look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
        look.reps h state memo c g ms seen true cursor ⦃
          SearchTurn m live events L look target more (loopMeasure L (h,(),memo,c,g,ms,seen,true,cursor))
            (ordinaryTurn look target mode more h memo c g ms seen cursor) ⦄

/-- Only active branches have to establish a decrease. Once all witnesses
are exhausted the translated loop returns without another concrete step. -/
theorem ChoiceHost.search_loop (b : ChoiceHost host m live word place dense witness)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (step : SearchStep M) (h : heap.Heap) (look : Look) (target : outcome.Place)
    (mode : eval.query.astep.Mode) (more : alloc.vec.Vec outcome.Place)
    (memo : outcome.Memo) (c : Choices) (g : Gathered) (missing : alloc.vec.Vec outcome.Place)
    (seen : table.KeyTable) (searching : Bool) (cursor : Usize) {L : LoopEnv}
    (initial : LoopInv L look target (h,(),memo,c,g,missing,seen,searching,cursor))
    (sizedStart : SearchPrefix L look target (h,(),memo,c,g,missing,seen,searching,cursor))
    (small : more.val.length ≤ heapRoom)
    (layout : ∀ h memo c g ms seen cursor, Final L h g ms seen →
      SearchPrefix L look target (h,(),memo,c,g,ms,seen,false,cursor) →
      (more.val.length + ms.val.length) * place.val < 2 ^ (m.bits - 1))
    (branch : SearchBranch host m live step L look target mode more) :
    try_search_loop (SearchBuffer.Blanket host) step h
      look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
      target mode more state look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      look.reps memo c g missing seen searching cursor ⦃ SearchEnded m live prior L look target more
        (fun z => ordinaryLoop look target mode more (h,(),memo,c,g,missing,seen,searching,cursor) = ok z) ⦄ := by
  generalize first : ordinaryLoop look target mode more (h,(),memo,c,g,missing,seen,searching,cursor) = direct
  unfold try_search_loop
  apply loop.spec_decr_nat (measure := fun x => loopMeasure L (SearchState.frame x))
    (inv := fun x => ∃ xs, Addressable m.bits xs ∧ live x.2.1 (prior ++ xs) ∧
      Passed m (prior ++ xs) ∧ ordinaryLoop look target mode more (SearchState.frame x) = direct ∧
      LoopInv L look target (SearchState.frame x) ∧
      SearchPrefix L look target (SearchState.frame x))
  · rintro ⟨h,s,memo,c,g,ms,seen,searching,cursor⟩ ⟨xs,sx,active,pass,same,inv,budget⟩
    dsimp only [ordinaryLoop,SearchState.frame] at same
    unfold try_search_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry] at same
    cases searching with
    | false =>
      dsimp only
      have final := inv.2.2 rfl
      have count := final.2.2
      have large : 4294967295 ≤ Usize.max := by scalar_tac
      obtain ⟨ys,sy,next,out,post⟩ :=
        b.search_return width active pass step h look target mode more memo c g ms seen cursor
          inv small (by omega) (layout h memo c g ms seen cursor final budget)
      rcases post with ⟨r,call,alive,passed,res,endCall⟩ | ⟨reason,call,stop,denied⟩
      · rw [call,spec_ok]
        refine SearchEnded.prepend (r := (r,h,out,next))
          ⟨ys,sy,.inl ⟨alive,passed,?_,?_,res⟩⟩ sx paid
        · simp only [endCall,bind_ok] at same
          exact same.symm
        intro _ _ κ grow
        obtain ⟨_,grew,_,_,le,_⟩ := budget κ grow
        exact grew.mono le
      · rw [call,spec_ok]
        exact SearchEnded.prepend (r := (.Err (.Stop reason),h,out,next))
          ⟨ys,sy,.inr ⟨reason,rfl,stop,denied⟩⟩ sx paid
    | true =>
      refine spec_mono (branch h s memo c g ms seen cursor (prior ++ xs) active pass inv budget) ?_
      rintro (x | result) status
      · obtain ⟨ys,sy,alive,passed,turn,next,lt,sized⟩ := status
        refine ⟨⟨_,sx.append sy,by rwa [← List.append_assoc],by rwa [← List.append_assoc],?_,next,sized⟩,lt⟩
        unfold ordinaryTurn at turn
        simp only [turn,bind_ok] at same
        obtain ⟨_,_,_,_,_,_,_,_,_⟩ := x
        exact same
      · obtain ⟨r,dst,out,last⟩ := result
        obtain ⟨ys,sy,status⟩ := status
        refine SearchEnded.prepend (r := (r,dst,out,last)) ⟨ys,sy,?_⟩ sx paid
        rcases status with ⟨alive,passed,turn,post⟩ | stop
        · unfold ordinaryTurn at turn
          simp only [turn,bind_ok] at same
          exact .inl ⟨alive,passed,same.symm,post⟩
        · exact .inr stop
  · exact ⟨[],by simp [Addressable],by simpa using here,by simpa using paid,first,initial,sizedStart⟩

open Lemma.Link.HeapSpec Lemma.Link.QueryTable

/-- Composition at the extracted search boundary, with the induction step
isolated from setup, exhausted backtracking and the caller's prior events. -/
theorem ChoiceHost.search_of_branch {entry : Usize} (b : ChoiceHost host m live word place dense witness)
    (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (entries : FreshHost outcome.Entry host m live dense)
    (step : SearchStep M) {L : LoopEnv} {look : Look} {target : outcome.Place}
    {mode : eval.query.astep.Mode}
    (H : LoopHyp L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request target
      mode look.reps)
    (fixed : Slice outcome.Entry) (more : alloc.vec.Vec outcome.Place)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup) (hmore : more.val.length ≤ heapRoom)
    (data : fixed.val.length * dense.val < 2 ^ (m.bits - 1))
    (index : max 16 (4 * fixed.val.length) * word.val < 2 ^ (m.bits - 1))
    (small : 16 * 8 < 2 ^ (m.bits - 1))
    (layout : ∀ h memo c g ms seen cursor, Final L h g ms seen →
      SearchPrefix L look target (h,(),memo,c,g,ms,seen,false,cursor) →
      (more.val.length + ms.val.length) * place.val < 2 ^ (m.bits - 1))
    (branch : SearchBranch host m live step L look target mode more) :
    try_search (SearchBuffer.Blanket host) step L.heap0 look target mode fixed more state
      ⦃ SearchEnded m live prior L look target more (fun z =>
        try_search Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
          L.heap0 look target mode fixed more () = ok z) ⦄ := by
  have distinct : (fixed.val.map (·.place)).Nodup := by
    rw [hfR]
    exact nodup_of_forall₂ (fun e e' x x' he he' hee => Lemma.Link.Lists.placeFun (hee ▸ he.1) he'.1) hfx hnd
  obtain ⟨xs,space,next,status⟩ :=
    b.search_start merge width here paid entries step L.heap0 look target mode fixed more
      distinct (by have := H.fixed; rw [hfR]; omega) data index small
  rcases status with ⟨memo,c,g,seen,mem,empty,start,initial,active,pass,same,run⟩ | ⟨reason,run,stop⟩
  · obtain ⟨_,cg,hg⟩ := spec_imp_exists (gathered_new_spec L.nodes L.heap0)
    obtain ⟨_,cs,he,hs⟩ := spec_imp_exists TableSpec.new_spec
    cases ok_injective (cg.symm.trans start)
    cases ok_injective (cs.symm.trans initial)
    rw [run,same]
    refine spec_mono (b.search_loop width active pass step L.heap0 look target mode more
      memo c g _ seen true 0#usize ?_ (SearchPrefix.start hg.2.1.1.length_eq rfl) hmore layout branch) fun _ result =>
        SearchEnded.prepend result space paid
    exact ⟨Kept.refl hw hcs, fun _ => ⟨[], [], ⟨empty,
      by rw [← hfR]; exact mem, .nil, .nil _, by simpa using hnd, hfx⟩,
      accAt_root hg he hs, .inl rfl⟩, fun h => absurd h (by simp)⟩
  · rw [run,spec_ok]
    exact ⟨xs,space,.inr ⟨reason,rfl,stop,stop.denied paid space⟩⟩

end Lemma.Ir.Execution
