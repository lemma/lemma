module
public import Proofs.Machine.BytesKeyProduct

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def PaidKeySpan (n : Usize) (v : IdVec) (pool : alloc.vec.Vec Choice)
    (z : SpanState) (out : ControlFlow SpanState SpanEnd) :=
  match out with
  | .done _ => True
  | .cont u => ∃ j span, v.val[z.2.2.val]? = some j ∧
      keys_of_list_loop2_loop0 v pool z.2.2 (alloc.vec.Vec.new _) j = ok span ∧
      GraphRoom span.val.length idBytes ∧ GraphRoom n.val chunkBytes ∧
      ((span.val.length = 0 ∧ u.1 = z.1) ∨ (span.val.length ≠ 0 ∧ z.1.push span = ok u.1))

theorem paidKeySpans {n v pool z r} (len : n.val ≤ 2^30) (cap : pool.val.length ≤ 2^56)
    (path : History (spanBody n v pool) (SpanVisit n v pool) z r) (start : z.1.val.length ≤ n.val) :
    History (spanBody n v pool) (PaidKeySpan n v pool) z r ∧ r.1.val.length ≤ n.val := by
  induction path with
  | @stop z t eq visit =>
    refine ⟨.stop eq trivial,?_⟩
    obtain ⟨sp,b,k⟩ := z
    dsimp only [spanBody,keys_of_list_loop2.body] at eq
    split at eq
    · split at eq
      · obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨span,-,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨b,-,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨⟨u,f⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨i,-,eq⟩ := (bind_eq_ok ..).mp eq
        cases Result.ok_injective eq
      cases Result.ok_injective eq
      exact start
    cases Result.ok_injective eq
    exact start
  | @more z u t eq visit tail ih =>
    obtain ⟨sp,b,k⟩ := z
    obtain ⟨small,j,span,idx,call,bound⟩ := visit
    dsimp only at idx small call
    have step : (span.val.length = 0 ∧ u.1 = sp) ∨
        (span.val.length ≠ 0 ∧ sp.push span = ok u.1) := by
      have work := eq
      dsimp only [spanBody,keys_of_list_loop2.body] at work
      split at work
      · split at work
        · rw [Lists.vec_index_ok v k j idx,bind_ok,call,bind_ok] at work
          have empty : span.is_empty = ok (decide (span.val.length = 0)) := rfl
          rw [empty,bind_ok] at work
          split at work
          · simp only [bind_ok,Std.uncurry_apply_pair] at work
            obtain ⟨i,-,work⟩ := (bind_eq_ok ..).mp work
            cases Result.ok_injective work
            exact .inl ⟨by simp_all only [decide_eq_true_eq],rfl⟩
          obtain ⟨⟨x,y⟩,put,work⟩ := (bind_eq_ok ..).mp work
          obtain ⟨a,push,put⟩ := (bind_eq_ok ..).mp put
          cases Result.ok_injective put
          obtain ⟨i,-,work⟩ := (bind_eq_ok ..).mp work
          cases Result.ok_injective work
          exact .inr ⟨by simp_all only [decide_eq_true_eq]; assumption,push⟩
        cases Result.ok_injective work
      cases Result.ok_injective work
    obtain ⟨next,last⟩ := ih (by
      rcases step with ⟨-,same⟩ | ⟨-,push⟩
      · rw [same]; exact small.le
      rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      omega)
    exact ⟨.more eq ⟨j,span,idx,call,graphRoomOf (by unfold graphLimit; omega) (by decide),
      wideRoomOf (by omega) (by decide),step⟩ next,last⟩

def KeyListWork (heap : eval.heap.Heap) (a : At) (v : Usize) (b : Bool) (g : Gathered) (r : ListResult) :=
  keys_of_list heap a v b g = ok r ∧
  ∃ n h run need, lists.length heap v = ok n ∧
    keys_of_list_loop0 heap a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request
      a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
      a.look.reps a.look.limit a.place a.rho v n freshKeyRun none 0#usize = ok (h,run,need) ∧
    History (elementBody a v n) (PaidElement a v) (heap,freshKeyRun,none,0#usize) (h,run,need) ∧
    match need with
    | some q => r = (.Err q,h,g)
    | none => KeyRunBytes run ∧ ∃ starts, run.starts.push run.pool.len = ok starts ∧
      GraphRoom starts.val.length idBytes ∧
      if run.every then ∃ g1 g2 i, g.read a.rho = ok g1 ∧ keys_of_list_loop1 g1 run.reads 0#usize = ok g2 ∧
        FoldReads run.reads g1 g2 i ∧ i.val = run.reads.val.length ∧
        if run.any_top then FreshJoin true g2 r.2.2 ∧ r.2.1 = h
        else ∃ g3 spans full, (if run.any_violation then FreshJoin false g2 g3 else g3 = g2) ∧
          keys_of_list_loop2 n starts run.pool (alloc.vec.Vec.new _) true 0#usize = ok (spans,full) ∧
          History (spanBody n starts run.pool) (PaidKeySpan n starts run.pool)
            (alloc.vec.Vec.new _,true,0#usize) (spans,full) ∧ GraphRoom spans.val.length chunkBytes ∧
          if full then keyed_values h a run.pool.deref spans.deref b g3 = ok r.2 ∧
            ProductStorage h a run.pool.deref spans.deref b g3 r.2.1 r.2.2
          else r.2 = (h,g3)
      else r.2 = (h,g)

theorem keyListWork {w heap gs R Φ l val ts a v b g r}
    (prem : KeyedPrem w heap gs R Φ l) (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val val)
    (hv : val.asList? = some ts) (copies : KeyCopies a.look) (new : Gathered.new = ok g)
    (funds : heap.cells.val.length + keyedListGrow w.ctx.prog (repOf (hideR gs R)) ts ≤ 2^55)
    (small : CellsSmall heap) (fit : VecFits r.2.1.cells.val.length keyedIndexBytes)
    (call : keys_of_list heap a v b g = ok r)
    (path : KeyStages w.ctx.prog (repOf (hideR gs R)) ts heap a v b g r)
    (grew : Lists.Grew a.ctx.program.exprs.nodes.val heap r.2.1 (keyedListGrow w.ctx.prog (repOf (hideR gs R)) ts)) :
    KeyListWork heap a v b g r := by
  obtain ⟨n,h,run,need,len,arity,scan,visits,change,exit⟩ := path
  have word := prem.1
  have cap := (prem.2.2 val ts pin hv).1
  have cells := change.2.2.1.trans funds
  have wf := change.2.1
  refine ⟨call,n,h,run,need,len,scan,paidElements prem pin hv copies
    (by unfold keyedListGrow at funds; omega) visits,?_⟩
  cases need with
  | some => exact exit
  | none =>
    obtain ⟨k,starts,rep,push,exit⟩ := exit
    obtain ⟨runRoom,reads,pool⟩ := keyRunBytesOf prem pin hv rep
    refine ⟨runRoom,starts,push,?_,?_⟩
    · rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      exact graphRoom runRoom.starts (by decide)
    split at exit <;> rename_i every
    case isFalse => simpa only [every,Bool.false_eq_true,↓reduceIte] using exit
    simp only [every,↓reduceIte]
    obtain ⟨g1,g2,read,fold,exit⟩ := exit
    have zero : GatherBound a.ctx.program.exprs.nodes.val h g 0 := GatherBound.fresh new
    have size : 0+1+run.reads.val.length ≤ graphLimit := by unfold graphLimit; omega
    obtain ⟨i,stop,path,-,bound⟩ := foldReads (ops := run.reads) word cells (zero.read read) size fold
    refine ⟨g1,g2,i,read,fold,path,stop,?_⟩
    split at exit <;> rename_i top
    · simp only [top,↓reduceIte]
      obtain ⟨t,make,join,same⟩ := exit
      exact ⟨(freshJoin word true wf cells bound size make join).1,same⟩
    simp only [top,Bool.false_eq_true,↓reduceIte]
    obtain ⟨g3,spans,full,fin,generate,trace,exit⟩ := exit
    have finalWork : (if run.any_violation then FreshJoin false g2 g3 else g3 = g2) ∧
        GatherBound a.ctx.program.exprs.nodes.val h g3 (0+1+run.reads.val.length) := by
      unfold keyFinal at fin
      split at fin <;> rename_i violation
      · obtain ⟨rp,make,join⟩ := (bind_eq_ok ..).mp fin
        simp only [violation,↓reduceIte]
        exact freshJoin word false wf cells bound size make join
      cases Result.ok_injective fin
      simp only [violation,Bool.false_eq_true,↓reduceIte]
      exact ⟨trivial,bound⟩
    obtain ⟨storage,outer⟩ := paidKeySpans (by omega) pool trace (by simp [alloc.vec.Vec.new])
    dsimp only at outer
    refine ⟨g3,spans,full,finalWork.1,generate,storage,wideRoomOf (by omega) (by decide),?_⟩
    split at exit <;> rename_i filled
    · simp only [filled,↓reduceIte]
      obtain ⟨count,num,productCall,data,ext⟩ := exit
      exact ⟨productCall,productStorage word data (by rw [QueryAStep.deref_val]; omega)
        (by omega) (change.2.2.2 small) wf cells (heapBytes_of_cells grew.2.1 (grew.2.2.2 small) fit)
        grew.2.1 (grew.2.2.1.trans funds) (finalWork.2.extend ext) size⟩
    simp only [filled,Bool.false_eq_true,↓reduceIte]
    exact exit

end Lemma.Machine.GlobalBytes
