module
public import Proofs.Machine.BytesLookupRows

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def KeyCopies (look : Look) :=
  ∀ ps : PlaceSlice, ps.val.length ≤ 2^30 → ∀ a,
    reps_in_order look ps = ok a → OrderedResult look ps a

inductive Positions (frame : Usize) (ks : IdVec) : ReadVec → IdVec → Usize → Prop where
  | start : Positions frame ks (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
  | push {ps ids i qs js j d} : Positions frame ks ps ids i →
      lookup_loop0.body frame ks ps ids i = ok (.cont (qs,js,j)) →
      lookup_loop0_loop0 ks ps i 0#usize = ok d →
      (if d = ps.len then ∃ e, ks.val[i.val]? = some e ∧ ps.push ⟨frame,e⟩ = ok qs
        else qs = ps) →
      ids.push d = ok js → GraphRoom qs.val.length placeBytes → GraphRoom js.val.length idBytes →
      Positions frame ks qs js j

theorem positions {frame ps ids} {ks : IdVec} (len : ks.val.length ≤ 2^20)
    (call : lookup_loop0 frame ks (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (ps,ids)) :
    (∃ i, Positions frame ks ps ids i) ∧ ps.val.length ≤ ks.val.length ∧
      ids.val.length = ks.val.length := by
  unfold lookup_loop0 at call
  refine QueryCanon.loop_ok_inv
    (fun z : ReadVec × IdVec × Usize => Positions frame ks z.1 z.2.1 z.2.2 ∧
      z.1.val.length ≤ z.2.2.val ∧ z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ ks.val.length)
    (fun z => (∃ i, Positions frame ks z.1 z.2 i) ∧ z.1.val.length ≤ ks.val.length ∧
      z.2.val.length = ks.val.length) ?_ ⟨.start,by simp,rfl,by simp⟩ call
  rintro ⟨v,u,i⟩ ⟨prior,p,q,le⟩ r body
  change lookup_loop0.body frame ks v u i = ok r at body
  have edge := body
  dsimp only [lookup_loop0.body] at body
  dsimp only at p q le
  split at body
  · have lt : i.val < ks.val.length := by scalar_tac
    obtain ⟨d,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have size : y.val.length = j.val := by simp [Replay.vec_push_ok_val push,q,step]
    have inserted : (if d = v.len then ∃ e, ks.val[i.val]? = some e ∧ v.push ⟨frame,e⟩ = ok w
        else w = v) ∧ w.val.length ≤ j.val := by
      split at add
      · rename_i eq
        obtain ⟨e,slot,put⟩ := (bind_eq_ok ..).mp add
        rw [ite_eq_left eq]
        exact ⟨⟨e,(vec_index_usize_eq_ok_iff ..).mp slot,put⟩,by
          rw [Replay.vec_push_ok_val put,List.length_append]; simp; omega⟩
      · rename_i ne
        rw [ite_eq_right ne]
        cases Result.ok_injective add
        exact ⟨rfl,by omega⟩
    exact ⟨.push prior edge get inserted.1 push (wideRoomOf (by dsimp only; have := inserted.2; omega)
      (by decide)) (wideRoomOf (by dsimp only; omega) (by decide)),inserted.2,size,by dsimp only; omega⟩
  · cases Result.ok_injective body
    exact ⟨⟨i,prior⟩,p.trans le,by dsimp only; scalar_tac⟩

def LookupTop (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (tau : eval.outcome.Place)
    (table : Rep) (ps : ReadVec) (keys : IdVec) (reps : RepVec) (g : Gathered) (r : OperatorAnswer) :=
  ∃ x y i start tables last u, g.read tau = ok x ∧ lookup_loop2 ps x 0#usize = ok y ∧
    FoldReads ps x y i ∧ i.val = ps.val.length ∧ top_rep = ok start ∧ RepSets Retained start ∧
    lists_of table = ok tables ∧ GraphRoom tables.val.length idBytes ∧
    lookup_loop3 h dt look.limit keys reps start tables 0#usize = ok (h,r.2.2.1,last) ∧
    TableStoragePath look.limit keys reps tables (h,dt,start,0#usize) (h,r.2.2.1,last) ∧
    Joined y last u ∧ r = (.Ok ⟨u.rep,u.reads⟩,h,r.2.2.1,freshMore)

theorem lookupTop (word : Usize.max = 2^64-1) {w A LL ctx h dt limit rr gs R Φ t ks table g out}
    {ps : ReadVec} {keys : IdVec} {reps : RepVec} {aps} {tau : eval.outcome.Place}
    (E : AStepEnv w A LL ctx h dt limit rr gs R) (good : GoodP w A ⟨Φ,.lookup t ks⟩)
    (mem : (⟨Φ,t⟩ : Place) ∈ gs) (val : RepRep ctx.program.exprs.nodes.val h table (R ⟨Φ,t⟩).rep)
    (kr : List.Forall₂ (RepRep ctx.program.exprs.nodes.val h) reps.val aps)
    (len : ps.val.length ≤ 2^20) (cells : h.cells.val.length ≤ 2^55)
    (new : Gathered.new = ok g)
    (call : (do
      let x ← g.read tau
      let y ← lookup_loop2 ps x 0#usize
      let start ← top_rep
      let tables ← lists_of table
      let (hv,dv,last) ← lookup_loop3 h dt limit keys reps start tables 0#usize
      let u ← y.join_rep last
      let ans ← u.into_result
      ok (core.result.Result.Ok ans,hv,dv,freshMore)) = ok out) :
    LookupTop ⟨ctx,rr,limit⟩ h dt tau table ps keys reps g out := by
  obtain ⟨x,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,reads,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨start,init,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨tables,copy,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨hv,dv,last⟩,scan,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,join,call⟩ := (bind_eq_ok ..).mp call
  simp only [Gathered.into_result,bind_ok] at call
  cases Result.ok_injective call
  have zero : GatherBound ctx.program.exprs.nodes.val h g 0 := GatherBound.fresh new
  have cap : 0 + 1 + ps.val.length ≤ graphLimit := by unfold graphLimit; omega
  obtain ⟨i,endAt,path,-,bound⟩ := foldReads (ops := ps) word cells (zero.read read) cap reads
  obtain ⟨v,eq,htab⟩ := spec_imp_exists (lists_of_spec val)
  cases Result.ok_injective (eq.symm.trans copy)
  obtain ⟨tabs,htabs,small,one⟩ :
      ∃ tabs, List.Forall₂ (fun (t : Usize) rl =>
        ValueRep ctx.program.exprs.nodes.val h t.val (.keyed rl)) tables.val tabs ∧
        tabRows tabs ≤ 2^30 ∧ tables.val.length ≤ 1 := by
    have exactR := E.hA _ mem
    have nil (empty : repLists (R ⟨Φ,t⟩).rep = []) : tables.val = [] :=
      List.forall₂_nil_right_iff.mp (empty ▸ htab : List.Forall₂ _ tables.val [])
    by_cases present : MayBePresent w ⟨Φ,t⟩
    · have top := (rep_isTop exactR).mpr present
      have empty : repLists (R ⟨Φ,t⟩).rep = [] := by
        cases e : (R ⟨Φ,t⟩).rep <;> rw [e] at top <;> first | rfl | cases top
      rw [nil empty]
      exact ⟨[],.nil,by decide,by decide⟩
    rcases pinned_lists exactR present (fun _ _ => qWorld_pinned E.hW (E.hg _ mem) present)
        (repLists_nodup E.hw val) with empty | ⟨v,ts,one,-,pin,-⟩
    · rw [nil empty]; exact ⟨[],.nil,by decide,by decide⟩
    obtain ⟨rl,rfl,-⟩ := lookupTab_of E.H good E.hg present mem v ((pin _).mpr rfl)
    rw [one] at htab
    obtain ⟨idx,tl,hv,nilTail,eq⟩ := List.forall₂_cons_right_iff.mp htab
    rw [List.forall₂_nil_right_iff.mp nilTail] at eq
    rw [eq]
    refine ⟨[rl],.cons hv .nil,?_,by simp⟩
    cases hv with
    | keyed hc hs hsv hr =>
      have le := (E.hcs _ (List.mem_of_getElem? hc)).1
      simpa only [tabRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        ← rowsRep_length hr,spanOf_length hs] using le
  obtain ⟨v,eq,rep⟩ := spec_imp_exists (top_rep_spec ctx.program.exprs.nodes.val h)
  cases Result.ok_injective (eq.symm.trans init)
  have built : RepSets Built start := by
    unfold top_rep at init
    obtain ⟨parts,empty,init⟩ := (bind_eq_ok ..).mp init
    cases Result.ok_injective init
    exact Creator.emptyParts _ empty
  obtain ⟨⟨hh,dd,z⟩,eq,trace,-,-,a,valid,-⟩ := spec_imp_exists
    (lookup_tables_loop_spec h dt limit keys reps kr tables htabs E.hw E.hD start rep RecordJoin.topR_exact
      (by rw [QueryLists.topR_size]; omega))
  cases Result.ok_injective (eq.symm.trans scan)
  obtain ⟨same,made,paid⟩ := tableStorage word trace E.hw E.hcs cells built
  change hv = h at same
  subst hv
  have kept := retainRep word (repRoom_of_rep valid (by dsimp only; omega)) made
  exact ⟨x,y,i,start,tables,last,u,read,reads,path,endAt,init,
    retainRep word (repRoom_of_rep rep (by omega)) built,copy,wideRoomOf (by omega) (by decide),
    scan,paid,(joined word E.hw cells bound cap ⟨⟨a,valid⟩,kept⟩ join).1,rfl⟩

end Lemma.Machine.GlobalBytes
