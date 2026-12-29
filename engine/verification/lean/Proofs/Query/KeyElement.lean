module
public import Proofs.Query.KeyCandidates

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.WorldEnsure (table_room_spec)

structure ElementCalls {M : Type} (rows : eval.cells.RowBuffer M)
    (frames : eval.cells.FrameBuffer M) (slots : plan.typing.Slot M eval.outcome.Place)
    (ids : eval.table.IndexBuffer M) (reps : plan.typing.Slot M eval.query.table.Rep)
    (live : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (look : eval.query.astep.Look) (heap : eval.heap.Heap) (c : Ctx)
    (gv : List Place) (R : Place → ARec) (v k : Usize) (t : Thunk) (count : Nat) : Prop where
  pick : ∀ s, live s → ∀ {th dst}, eval.cells.element heap v k = ok (th,dst) → ∃ next,
    (eval.cells.try_element rows heap v k s = ok (.Ok th,dst,next) ∧ live next) ∨
    ∃ reason rest, eval.cells.try_element rows heap v k s = ok (.Err reason,rest,next) ∧
      denied next reason
  store : KeyStore slots live denied (count + 1)
  keys : (∀ ρ ∈ t.reads, ρ ∈ gv) →
    ∀ h n, Kept look.ctx.program.exprs.nodes.val heap h →
      h.cells.val.length + c.prog.maxKey ≤ heap.cells.val.length + 2 +
        (elemVals (repOf R) t).length * c.prog.maxKey →
      n + c.prog.maxKey ≤ count + t.reads.length +
        (elemVals (repOf R) t).length * c.prog.maxKey →
      InstanceCalls frames slots ids reps live denied look h c gv R n

set_option maxHeartbeats 800000 in
theorem element_with_storage {M : Type} {rows : eval.cells.RowBuffer M}
    {frames : eval.cells.FrameBuffer M} {slots : plan.typing.Slot M eval.outcome.Place}
    {ids : eval.table.IndexBuffer M} {reps : plan.typing.Slot M eval.query.table.Rep}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs look.ctx.program.exprs.nodes.val) (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    {v : Usize} {xv : Value} {ts : List Thunk}
    (hv : ValueRep look.ctx.program.exprs.nodes.val heap v.val xv) (hts : xv.asList? = some ts)
    {k : Usize} {t : Thunk} (hk : ts[k.val]? = some t)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool} {rds : List Place}
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run rds)
    (hroom : heap.cells.val.length + 3 ≤ Usize.max)
    (hKP : (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ j, Value.inst j ∈ elemVals (repOf R) t → ∃ ps, keyPlaces c.prog j = some ps)
    (calls : ElementCalls rows frames slots ids reps live denied look heap c gv R v k t run.reads.val.length)
    (start : live state) :
    eval.query.astep.lists.element_keys rows frames ids slots reps heap look v k run state ⦃ r =>
      (live r.2.2.2 ∧
       eval.query.astep.lists.element_keys Lemma.Link.Lists.directRows
         plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer directIds
         (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) directReps
         heap look v k run () = ok (r.1,r.2.1,r.2.2.1,()) ∧
       Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧ CellsTo heap r.2.1 2 ∧
       r.2.1.cells.val.length ≤ heap.cells.val.length + 2 + (elemVals (repOf R) t).length * c.prog.maxKey ∧
       (r.2.1.cells.val.length ≤ heap.cells.val.length + 2 ∨ (∀ ρ ∈ t.reads, ρ ∈ gv)) ∧
       (∀ e, r.1 = .Err e →
        HaltOf look.ctx.program.exprs.nodes.val r.2.1 (KeyMiss gv R c.prog t) e) ∧
       (r.1 = .Ok () → r.2.2.1.every = (run.every && elemOk c.prog (repOf R) t) ∧
        RunRep look.ctx.program.exprs.nodes.val r.2.1 (repOf R) top0 r.2.2.1
          (rds ++ elemReads c.prog (repOf R) t) ∧ ElemLooked gv R c.prog t)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val
  have hw := hpe.2.2.1
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  unfold eval.query.astep.lists.element_keys
  obtain ⟨⟨th,heap1⟩,pick,hg,hth⟩ := spec_imp_exists
    (element_spec (nodes := nodes) heap v k xv ts hw (by omega) hv hts hkl)
  dsimp only at hg hth
  obtain ⟨mid,⟨yes,active⟩ | ⟨reason,rest,no,stop⟩⟩ := calls.pick state start pick
  case inr =>
    simp only [no,uncurry,bind_ok,eval.query.astep.lists.allocated,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact .inr ⟨reason,rfl,stop⟩
  simp only [yes,Lemma.Link.Lists.direct_element pick,uncurry,bind_ok,eval.query.astep.lists.allocated,QueryWorld.branch_ok']
  have htk := (List.getElem?_eq_some_iff.mp hk).2
  rw [htk] at hth
  have hg1 : Kept nodes heap heap1 := grew_kept hg hpe.2.2.2.2.1
  have hc1 : CellsTo heap heap1 2 := Or.inl hg.2.2.1
  have size := hg.2.2.1
  obtain ⟨r0,check,hr0⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len run.reads))
  simp only [check,bind_ok]
  cases r0 with
  | Err e =>
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    exact .inl ⟨active,trivial,hg1,hc1,by omega,.inl size,(fun _ he => by cases he; cases hr0; rfl),fun h => by cases h⟩
  | Ok _ =>
  have hrl : run.reads.val.length ≤ heapRoom := by simpa using hr0
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  simp only [QueryWorld.branch_ok', bind_ok]
  have hrun1 := hrun.mono hg1.1
  have hrr1 := readRepsRep_mono hg1.1 hrr
  have hpe1 := kept_pureEnv hpe hg1
  have finish (s : M) (valid : live s) (hgiv : ∀ ρ ∈ t.reads, ρ ∈ gv)
      (xs : Slice Usize) (hxs : List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap1 x.val u)
        xs.val (elemVals (repOf R) t))
      (rn : eval.query.astep.lists.KeyRun)
      (hrn : RunRep nodes heap1 (repOf R) top0 rn (rds ++ t.reads))
      (b : Bool) :=
    candidates_with_storage (frames := frames) (ids := ids) (slots := slots) (reps := reps)
      look hpe1 hxs b hrn (hKP hgiv) (fun h n ext hc hr =>
        calls.keys hgiv h n (hg1.trans ext) (by omega) (by
          rw [hrn.1.length_eq, List.length_append, ← hrun.1.length_eq] at hr
          exact hr)) valid
  cases t with
  | ready u =>
    have hgiv : ∀ ρ ∈ (Thunk.ready u).reads, ρ ∈ gv := by simp [Thunk.reads]
    obtain ⟨r1, hr1, x, rfl, hx⟩ := spec_imp_exists (thunk_read_ready (nodes := nodes) hth)
    rw [hr1, bind_ok]
    dsimp only
    let xs := Array.to_slice (Array.make 1#usize [x])
    have hxs : List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap1 x.val u)
        xs.val [u] := .cons hx .nil
    simp only [lift,bind_ok]
    refine spec_mono (finish mid active hgiv xs hxs run (by simpa [Thunk.reads] using hrun1) false) ?_
    rintro ⟨res,dst,rn,next⟩ ⟨ext,hc,le,⟨valid,ordinary,err,done⟩ | stop⟩
    · dsimp only at *
      refine .inl ⟨valid,ordinary,hg1.trans ext,by unfold CellsTo at *; omega,by omega,.inr hgiv,?_,?_⟩
      · intro e he
        exact (err e he).mono (heapExtends_refl _) (fun σ h => ⟨h.1,.inr ⟨hgiv,h.2⟩⟩)
      · intro ok
        obtain ⟨every,rep,looked⟩ := done ok
        exact ⟨every,by simpa [elemReads, List.append_assoc] using rep,hgiv,looked⟩
    · exact .inr stop
  | pending e Ψ =>
    obtain ⟨r1, hr1, p, rfl, hp⟩ := spec_imp_exists (thunk_read_pending (nodes := nodes) hth)
    rw [hr1, bind_ok]
    dsimp only
    obtain ⟨r2, hr2, herr2, hok2⟩ := spec_imp_exists (rep_of_spec hn hg1.2.1 hrr1 hp)
    simp only [hr2, bind_ok]
    cases r2 with
    | Err q =>
      obtain ⟨rfl, hq⟩ := (herr2 q).mp rfl
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      refine .inl ⟨active,trivial,hg1,hc1,by omega,.inl size,(fun e' he' => ?_), fun h => by cases h⟩
      cases he'
      exact ⟨_, hp, hq, Or.inl (by simp [Thunk.reads])⟩
    | Ok val =>
    obtain ⟨hin, hval⟩ := hok2 val rfl
    have hgiv : ∀ ρ ∈ (Thunk.pending e Ψ).reads, ρ ∈ gv := by
      intro ρ hρ
      simp only [Thunk.reads, List.mem_singleton] at hρ
      subst hρ
      exact hin
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨v1, read, hv1⟩ := Lemma.Link.gv_push_ok run.reads p (by omega)
    obtain ⟨last,⟨write,paid⟩ | ⟨reason,rest,no,stop⟩⟩ :=
      calls.store mid active (by omega) read
    case inr =>
      simp only [no,uncurry,bind_ok,QueryWorld.branch_err',
        QueryWorld.from_residual_err',spec_ok]
      exact .inr ⟨reason,rfl,stop⟩
    simp only [write,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,read,uncurry,bind_ok,QueryWorld.branch_ok']
    obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (rep_is_top_spec hval)
    simp only [hbt, ite_ok_or, bind_ok]
    obtain ⟨b, hbe, hbv⟩ := spec_imp_exists (QueryDecide.may_violation_spec hval)
    obtain ⟨xs,get,hxs⟩ := borrowed_instances hval
    simp only [hbe,bind_ok,get]
    have hrun2 : RunRep nodes heap1 (repOf R) top0
        { run with reads := v1, any_top := run.any_top || bt } (rds ++ [⟨Ψ, e⟩]) := by
      refine ⟨by dsimp only; rw [hv1]; exact List.rel_append hrun1.1 (.cons hp .nil), ?_⟩
      dsimp only
      rw [hrun.2, isTop_of hbtv, List.any_append, Bool.or_assoc]
      simp
    refine spec_mono (finish last paid hgiv xs (List.forall₂_map_right_iff.mpr hxs) _ hrun2 b) ?_
    rintro ⟨res,dst,rn,next⟩ ⟨ext,hc,le,⟨valid,ordinary,err,done⟩ | stop⟩
    · dsimp only at *
      refine .inl ⟨valid,ordinary,hg1.trans ext,by unfold CellsTo at *; omega,by omega,.inr hgiv,?_,?_⟩
      · intro e he
        exact (err e he).mono (heapExtends_refl _) (fun σ h => ⟨h.1,.inr ⟨hgiv,h.2⟩⟩)
      · intro ok
        obtain ⟨every,rep,looked⟩ := done ok
        rw [hbv] at every
        exact ⟨every,by simpa [elemReads, List.append_assoc] using rep,hgiv,looked⟩
    · exact .inr stop

end Lemma.Link.QueryLists
