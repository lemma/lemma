module
public import Proofs.Machine.BytesDepth
public import Proofs.Machine.BytesRawStep
public import Proofs.Machine.BytesWitnessStores

/-! A visit includes the actual result of step, including the depth test,
the missing-table hit, the transient witnesses and the backtracking call. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Proofs Lemma.Link.HeapSpec
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def searchBodyAt (look : Look) (p : eval.outcome.Place) (mode : Mode) (s : LState) :=
  search_loop1.body p mode look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps look.limit s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
    s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2

/-- The full place vector is live even when the outcome fails the depth test.
Forall₂ in DoneRep preserves order and multiplicity. -/
def RawDone (look : Look) (h : eval.heap.Heap) (rs : ReadVec) (o : eval.outcome.Outcome) : Prop :=
  ∃ reads outcome, DoneRep look.ctx.program.exprs.nodes.val h rs o reads outcome ∧
    reads.length ≤ Lemma.Bytes.readsCap ∧ rs.val.length = reads.length ∧
    GraphRoom rs.val.length placeBytes

theorem rawDone {look : Look} {p mode L paid Lim h dt m c g v t rs o h'}
    (H : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : NodeOkAt L look.ctx p Lim h) (C : SearchCharge L look.ctx p paid) (leaves : QueryAStep.RawLeaves L)
    (inv : LoopInvAt L paid (h,dt,m,c,g,v,t,true))
    (call : eval.steps.step look.ctx h m p 0#usize = ok (.Done rs o,h')) :
    RawDone look h' rs o ∧ (h'.cells.val.length ≤ 2^55 → ∀ b y,
      dt.within h' o look.limit = ok (b,y) → OutcomeDepthWork h' dt o y) ∧
    (h'.cells.val.length ≤ 2^55 → ∀ y, g.add h' rs.deref o = ok y →
      AddWork h' g o y) := by
  obtain ⟨ext,wf,small,depth,live,-⟩ := inv
  obtain ⟨frames,fs,rep,acc,grow⟩ := live rfl
  obtain ⟨-,-,memo,nd,⟨-,rank,-⟩,-⟩ := live_facts H.wit rep
  have reach := rep.2.2.2.1
  have cells := cells_le_lim H.room rank.le (grow_mono_c grow (C.room _ rank.le))
  obtain ⟨s,hv,step,ext1,wf1,-,-,post⟩ := node fs m reach ext wf small cells memo nd
  cases Result.ok_injective (step.symm.trans call)
  obtain ⟨reads,outcome,done,eq⟩ := post
  have cap := leaves fs reads outcome reach (by simp only [LoopEnv.K,kindOf,eq])
  have len := done.1.length_eq
  refine ⟨⟨reads,outcome,H.nodes.symm ▸ done,cap,len,
    graphRoom (Lemma.Bytes.readsCap_fits (len.le.trans cap)) (by decide)⟩,
    fun size _ _ within => outcomeDepthWork wf1 size (depthRep_extend ext1 depth) done.2 within,?_⟩
  intro size y add
  obtain ⟨a,reads,any,ms,hg,-,-,-,-,-,count,-⟩ := acc
  have := H.room.rep
  exact addWork wf1 size (repRep_mono ext1 hg.1) done.2 (by omega) add

inductive SearchMove (look : Look) (p : eval.outcome.Place) (mode : Mode) :
    LState → LState → Prop where
  | gather {h dt m c g v t rs o h' keep dt' g' b c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Done rs o,h') →
      RawWork look.ctx h m p (.Done rs o) h' →
      RawDone look h' rs o → dt.within h' o look.limit = ok (keep,dt') →
      OutcomeDepthWork h' dt o dt' →
      (if keep then g.add h' rs.deref o else ok g) = ok g' →
      (keep = true → AddWork h' g o g') →
      c.advance m = ok (b,c',m') →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h',dt',m',c',g',v,t,b)
  | miss {h dt m c g v t q k h' added t' v' b c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Need q k,h') →
      RawWork look.ctx h m p (.Need q k) h' →
      look.reps.rep q = ok none →
      t.insert (q.frame,q.expr,0#usize) (alloc.vec.Vec.len v) = ok (added,t') →
      (if added then alloc.vec.Vec.push v q else ok v) = ok v' →
      c.advance m = ok (b,c',m') →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h',dt,m',c',g,v',t',b)
  | empty {h dt m c g v t q k h' r ws h'' b c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Need q k,h') →
      RawWork look.ctx h m p (.Need q k) h' →
      look.reps.rep q = ok (some r) → witnesses look.ctx h' q r mode = ok (ws,h'') →
      WitnessWrites look.ctx h' q r mode h'' →
      ws.val.length = 0 → GraphRoom ws.val.length outcomeBytes →
      c.advance m = ok (b,c',m') →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h'',dt,m',c',g,v,t,b)
  | push {h dt m c g v t q k h' r ws h'' c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Need q k,h') →
      RawWork look.ctx h m p (.Need q k) h' →
      look.reps.rep q = ok (some r) → witnesses look.ctx h' q r mode = ok (ws,h'') →
      WitnessWrites look.ctx h' q r mode h'' →
      ws.val.length ≠ 0 → GraphRoom ws.val.length outcomeBytes →
      c.open m q ws.deref = ok (c',m') → c'.pool.val = c.pool.val ++ ws.val →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h'',dt,m',c',g,v,t,true)

def MadeState (s : LState) : Prop := MadeGathered s.2.2.2.2.1 ∧ FromNew s.2.2.2.2.2.2.1

theorem SearchMove.made {look p mode s u} (move : SearchMove look p mode s u)
    (start : MadeState s) : MadeState u := by
  cases move with
  | gather step workRaw bytes test depth add work back =>
    split at add
    · exact ⟨madeAdd start.1 add,start.2⟩
    cases Result.ok_injective add
    exact start
  | miss step workRaw get ins push back => exact ⟨start.1,start.2.more (.step .refl ins)⟩
  | empty | push => exact start

theorem searchMove {look : Look} {p mode s u L paid Lim}
    (H : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : NodeOkAt L look.ctx p Lim s.1) (C : SearchCharge L look.ctx p paid) (leaves : QueryAStep.RawLeaves L)
    (site : QueryAStep.VisitSite look.ctx p L Lim)
    (stepRoom : HeapStepRoom s.1) (inv : LoopInvAt L paid s) (call : searchBodyAt look p mode s = ok (.cont u))
    (startRoom : SearchBuffers L s) (postInv : LoopInvAt L paid u) (endRoom : SearchBuffers L u) : SearchMove look p mode s u := by
  obtain ⟨h,dt,m,c,g,v,t,run⟩ := s
  cases run with
  | false => simp [searchBodyAt,search_loop1.body] at call
  | true =>
    simp only [searchBodyAt,search_loop1.body,↓reduceIte] at call
    obtain ⟨⟨step,h'⟩,raw,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    have ext := inv.1
    have wf := inv.2.1
    have small := inv.2.2.1
    have live := inv.2.2.2.2.1
    obtain ⟨frames,fs,rep,-,grow⟩ := live rfl
    obtain ⟨-,-,memo,nd,⟨-,rank,-⟩,-⟩ := live_facts H.wit rep
    have size := cells_le_lim H.room rank.le (grow_mono_c grow (C.room _ rank.le))
    obtain ⟨res,heap,run,-,valid,small',-⟩ := node fs m rep.2.2.2.1 ext wf small size memo nd
    cases Result.ok_injective (run.symm.trans raw)
    have built (cap : 96 * h'.cells.val.length ≤ 2^61) (bytes : HeapBytes h') :=
      rawWork site.1 site.2.1 H.nodes stepRoom wf small startRoom.cellBudget valid bytes
        (by omega) raw (fun n pos => site.2.2 n pos fs h m rep.2.2.2.1 ext wf small size memo nd)
    cases step with
    | Done rs o =>
      obtain ⟨⟨h2,d2,m2,c2,g2,v2,t2,leaf⟩,action,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨keep,d⟩,within,action⟩ := (bind_eq_ok ..).mp action
      obtain ⟨y,add,action⟩ := (bind_eq_ok ..).mp action
      cases Result.ok_injective action
      simp only [Std.uncurry_apply_pair,↓reduceIte] at call
      obtain ⟨⟨b,c',m'⟩,back,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      obtain ⟨done,depth,work⟩ := rawDone H node C leaves inv raw
      have builtDone := built endRoom.cellBudget endRoom.heap.heap
      refine .gather raw builtDone done within (depth endRoom.cells _ _ within) add ?_ back
      intro kept
      rw [ite_eq_left kept] at add
      exact work endRoom.cells _ add
    | Need q k =>
      obtain ⟨⟨h2,d2,m2,c2,g2,v2,t2,leaf⟩,action,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨rep,get,action⟩ := (bind_eq_ok ..).mp action
      obtain ⟨⟨hh,mm,cc,vv,tt,b⟩,part,action⟩ := (bind_eq_ok ..).mp action
      cases Result.ok_injective action
      cases rep with
      | none =>
        obtain ⟨⟨added,t'⟩,ins,part⟩ := (bind_eq_ok ..).mp part
        obtain ⟨v',push,part⟩ := (bind_eq_ok ..).mp part
        cases Result.ok_injective part
        simp only [Std.uncurry_apply_pair,↓reduceIte] at call
        obtain ⟨⟨b,c',m'⟩,back,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact .miss raw (built endRoom.cellBudget endRoom.heap.heap) get ins push back
      | some r =>
        obtain ⟨⟨ws,h''⟩,wit,part⟩ := (bind_eq_ok ..).mp part
        simp only [Std.uncurry_apply_pair,alloc.vec.Vec.is_empty,bind_ok] at part
        have stores := witnessWrites valid wit
        have paid (finalHeap : WfHeap L.nodes h'') (budget : 96 * h''.cells.val.length ≤ 2^61) (bytes : HeapBytes h'') :
            RawWork look.ctx h m p (.Need q k) h' ∧ WitnessWrites look.ctx h' q r mode h'' := by
          have le := stores.length
          exact ⟨built (by omega) (visitBytes valid small' (by unfold visitCells; omega)),
            stores.finish valid (Replay.wf_room finalHeap) bytes⟩
        by_cases empty : ws.length = 0
        · simp only [empty,decide_true,↓reduceIte,bind_ok,Std.uncurry_apply_pair] at part
          cases Result.ok_injective part
          simp only [Std.uncurry_apply_pair,↓reduceIte] at call
          obtain ⟨⟨b,c',m'⟩,back,call⟩ := (bind_eq_ok ..).mp call
          cases Result.ok_injective call
          have room : GraphRoom ws.length outcomeBytes := by
            rw [empty]
            exact graphRoom (by unfold VecFits; decide) (by decide)
          obtain ⟨work,paths⟩ := paid postInv.2.1 endRoom.cellBudget endRoom.heap.heap
          exact .empty raw work get wit paths empty room back
        · simp only [empty,decide_false,Bool.false_eq_true,↓reduceIte] at part
          obtain ⟨⟨m',c'⟩,opening,part⟩ := (bind_eq_ok ..).mp part
          obtain ⟨⟨cc',mm'⟩,push,opening⟩ := (bind_eq_ok ..).mp opening
          cases Result.ok_injective opening
          cases Result.ok_injective part
          simp only [Std.uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at call
          cases Result.ok_injective call
          have copy := poolCopy push
          rw [QueryAStep.deref_val] at copy
          have fit := (endRoom.choices rfl).pool
          obtain ⟨work,paths⟩ := paid postInv.2.1 endRoom.cellBudget endRoom.heap.heap
          refine .push raw work get wit paths empty (graphRoom (VecFits.mono fit ?_ le_rfl) (by decide)) push copy
          dsimp only
          rw [copy,List.length_append]
          omega

end Lemma.Machine.GlobalBytes
