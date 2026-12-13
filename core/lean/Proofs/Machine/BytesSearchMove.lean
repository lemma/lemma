module
public import Proofs.Machine.BytesSearchVisit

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

inductive SearchMove (look : Look) (p : eval.outcome.Place) (mode : Mode) :
    LState → LState → Prop where
  | gather {h dt m c g v t rs o h' keep dt' g' b c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Done rs o,h') →
      dt.within h' o look.limit = ok (keep,dt') →
      (if keep then g.add h' rs.deref o else ok g) = ok g' →
      c.advance m = ok (b,c',m') →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h',dt',m',c',g',v,t,b)
  | miss {h dt m c g v t q k h' added t' v' b c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Need q k,h') →
      look.reps.rep q = ok none →
      t.insert (q.frame,q.expr,0#usize) (alloc.vec.Vec.len v) = ok (added,t') →
      (if added then alloc.vec.Vec.push v q else ok v) = ok v' →
      c.advance m = ok (b,c',m') →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h',dt,m',c',g,v',t',b)
  | empty {h dt m c g v t q k h' r ws h'' b c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Need q k,h') →
      look.reps.rep q = ok (some r) → witnesses look.ctx h' q r mode = ok (ws,h'') →
      ws.val.length = 0 → GraphRoom ws.val.length outcomeBytes →
      c.advance m = ok (b,c',m') →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h'',dt,m',c',g,v,t,b)
  | push {h dt m c g v t q k h' r ws h'' c' m'} :
      eval.steps.step look.ctx h m p 0#usize = ok (.Need q k,h') →
      look.reps.rep q = ok (some r) → witnesses look.ctx h' q r mode = ok (ws,h'') →
      ws.val.length ≠ 0 → GraphRoom ws.val.length outcomeBytes →
      c.open m q ws.deref = ok (c',m') → c'.pool.val = c.pool.val ++ ws.val →
      SearchMove look p mode (h,dt,m,c,g,v,t,true) (h'',dt,m',c',g,v,t,true)

def MadeState (s : LState) : Prop := MadeGathered s.2.2.2.2.1 ∧ FromNew s.2.2.2.2.2.2.1

theorem SearchMove.made {look p mode s u} (move : SearchMove look p mode s u)
    (start : MadeState s) : MadeState u := by
  cases move with
  | gather step test add back =>
    split at add
    · exact ⟨madeAdd start.1 add,start.2⟩
    cases Result.ok_injective add
    exact start
  | miss step get ins push back => exact ⟨start.1,start.2.more (.step .refl ins)⟩
  | empty | push => exact start

theorem searchMove {look p mode s u L} (call : searchBodyAt look p mode s = ok (.cont u))
    (endRoom : SearchBuffers L u) : SearchMove look p mode s u := by
  obtain ⟨h,dt,m,c,g,v,t,run⟩ := s
  cases run with
  | false => simp [searchBodyAt,search_loop1.body] at call
  | true =>
    simp only [searchBodyAt,search_loop1.body,↓reduceIte] at call
    obtain ⟨⟨step,h'⟩,raw,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    cases step with
    | Done rs o =>
      obtain ⟨⟨h2,d2,m2,c2,g2,v2,t2,leaf⟩,action,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨keep,d⟩,within,action⟩ := (bind_eq_ok ..).mp action
      obtain ⟨y,add,action⟩ := (bind_eq_ok ..).mp action
      cases Result.ok_injective action
      simp only [Std.uncurry_apply_pair,↓reduceIte] at call
      obtain ⟨⟨b,c',m'⟩,back,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact .gather raw within add back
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
        exact .miss raw get ins push back
      | some r =>
        obtain ⟨⟨ws,h''⟩,wit,part⟩ := (bind_eq_ok ..).mp part
        simp only [Std.uncurry_apply_pair,alloc.vec.Vec.is_empty,bind_ok] at part
        by_cases empty : ws.length = 0
        · simp only [empty,decide_true,↓reduceIte,bind_ok,Std.uncurry_apply_pair] at part
          cases Result.ok_injective part
          simp only [Std.uncurry_apply_pair,↓reduceIte] at call
          obtain ⟨⟨b,c',m'⟩,back,call⟩ := (bind_eq_ok ..).mp call
          cases Result.ok_injective call
          have room : GraphRoom ws.length outcomeBytes := by
            rw [empty]
            exact graphRoom (by unfold VecFits; decide) (by decide)
          exact .empty raw get wit empty room back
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
          refine .push raw get wit empty (graphRoom (VecFits.mono fit ?_ le_rfl) (by decide)) push copy
          dsimp only
          rw [copy,List.length_append]
          omega

end Lemma.Machine.GlobalBytes
