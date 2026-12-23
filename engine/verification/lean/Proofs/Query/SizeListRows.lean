module
public import Proofs.Query.DirectOperators
public import Proofs.Query.ViolationWrites
public import Proofs.Query.DirectEnd
public import Proofs.Query.RustLists1FindRead
public import Proofs.Query.SizeForced
public import Proofs.Query.DirectJunction

public import Proofs.Query.SizeJunction
public import Proofs.Query.DirectRows

/-! The sizes of the list operators of the abstract step (`astep/lists.rs`), up to the search: the
places of the elements of a list, a junction, `find`, and the first or last element. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

/-- The sets of outcomes that are given are below the caps. -/
def RepsIn (C : Caps) (cells : List eval.heap.Cell) (rs : eval.query.astep.ReadReps) : Prop :=
  ∀ r ∈ rs.reps.val, RepCap C cells r

theorem RepsIn.mono {C : Caps} {cells cells' : List eval.heap.Cell} {rs : eval.query.astep.ReadReps}
    (h : RepsIn C cells rs) (hp : cells <+: cells') : RepsIn C cells' rs :=
  fun r hr => RepIn.mono hp (h r hr)

variable {C : Caps} {cells : List eval.heap.Cell}

theorem eval_query_astep_ReadReps_rep {rs : eval.query.astep.ReadReps} (h : RepsIn C cells rs)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.ReadReps.rep rs p) fun r => OnSome r (RepCap C cells) := by
  unfold eval.query.astep.ReadReps.rep
  size_walk
  exact h _ (List.mem_of_getElem? (by assumption))

theorem eval_query_astep_lists_rep_of {l : eval.query.astep.Look} (h : RepsIn C cells l.reps)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.lists.rep_of l p) fun r => OnOk r (RepCap C cells) ∧ OnStop r False := by
  unfold eval.query.astep.lists.rep_of
  size_auto

theorem eval_query_astep_lists_given {l : eval.query.astep.Look} (h : RepsIn C cells l.reps)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.lists.given l p) fun r => RepCap C cells r := by
  unfold eval.query.astep.lists.given
  size_auto

theorem eval_query_astep_lists_rep_copy {l : eval.query.astep.Look} (h : RepsIn C cells l.reps)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.lists.rep_copy Lemma.Link.QueryTable.directIds l p ()) fun r =>
      OnOk r.1 (RepCap C cells) ∧ OnStop r.1 False := by
  unfold eval.query.astep.lists.rep_copy
  refine post_bind (eval_query_astep_lists_rep_of h p) ?_
  rintro (r|reason) ⟨ok,stop⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    apply post_bind (try_copy_rep_direct r ok)
    rintro ⟨result,⟨⟩⟩ ⟨dst,eq,hq⟩
    change result = _ at eq
    subst result
    exact post_ok.mpr ⟨hq,trivial⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine post_residual (post_ok.mpr ?_)
    exact ⟨trivial,stop⟩

theorem eval_query_astep_lists_length (h : eval.heap.Heap) (v : Usize) :
    Post (eval.query.astep.lists.length h v) fun n => n.val = listLen h.cells.val v.val := by
  unfold eval.query.astep.lists.length
  size_walk
  simp_all

theorem direct_rows_size (h : eval.heap.Heap) (p : eval.outcome.Place) (v e : Usize) :
    Post (eval.query.astep.lists.try_element_places
      plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer h p v e ()) fun r =>
      Grew h (listLen h.cells.val v.val * 3) r.2.1 ∧ ∃ ts ps, r.1 = .Ok (ts,ps) ∧
        ts.val.length = listLen h.cells.val v.val ∧ ps.val.length = listLen h.cells.val v.val := by
  have loop : ∀ n : Usize, Post (eval.query.astep.lists.try_element_places_loop
      plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer h p v e () n
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new eval.outcome.Place) 0#usize) fun r =>
        Grew h (n.val * 3) r.2.1 ∧ ∃ ts ps, r.1 = .Ok (ts,ps) ∧
          ts.val.length = n.val ∧ ps.val.length = n.val := by
    intro n
    unfold eval.query.astep.lists.try_element_places_loop
    refine post_loop (fun x => x.2.2.2.2.val ≤ n.val ∧ Grew h (x.2.2.2.2.val * 3) x.1 ∧
      x.2.2.1.val.length = x.2.2.2.2.val ∧ x.2.2.2.1.val.length = x.2.2.2.2.val)
      ⟨by simp, (Grew.refl _).mono (by simp), by simp, by simp⟩ ?_
    rintro ⟨h1,⟨⟩,ts,ps,k⟩ ⟨a1,a2,a3,a4⟩
    simp only [eval.query.astep.lists.try_element_places_loop.body]
    split
    · have eq : k.val = n.val := by scalar_tac
      rw [eq] at a2 a3 a4
      exact post_ok.mpr ⟨a2,ts,ps,rfl,a3,a4⟩
    simp only [Lemma.Link.Lists.direct_row,
      plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer.bind,
      Std.bind_assoc,uncurry,Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    size_walk
    size_done
  unfold eval.query.astep.lists.try_element_places
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (eval_query_astep_lists_length h v) fun n len => ?_
  rw [← len]
  exact loop n

open Aeneas.Std.Result in
theorem direct_rows (h : eval.heap.Heap) (p : eval.outcome.Place) (v e : Usize) :
    eval.query.astep.lists.try_element_places
      plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer h p v e () =
      Std.bind (Lemma.Link.QueryLists.directElements h p v e) (fun x => ok (.Ok x.1,x.2,())) := by
  have work := direct_rows_size h p v e
  unfold Lemma.Link.QueryLists.directElements
  generalize eval.query.astep.lists.try_element_places _ h p v e () = x at *
  cases x with
  | ret a =>
    obtain ⟨_,ts,ps,hv,_⟩ := post_ok.mp work
    rcases a with ⟨r,h1,⟨⟩⟩
    change r = _ at hv
    subst r
    simp only [uncurry,bind_ok,plan.types.copied]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem Link_QueryLists_directElements (h : eval.heap.Heap) (p : eval.outcome.Place)
    (v e : Usize) :
    Post (Lemma.Link.QueryLists.directElements h p v e) fun r =>
      Grew h (listLen h.cells.val v.val * 3) r.2 ∧
        r.1.1.val.length = listLen h.cells.val v.val ∧
          r.1.2.val.length = listLen h.cells.val v.val := by
  unfold Lemma.Link.QueryLists.directElements
  refine post_bind (direct_rows_size h p v e) ?_
  rintro ⟨r,h1,⟨⟩⟩ ⟨grow,ts,ps,eq,ht,hp⟩
  cases eq
  simp only [uncurry,plan.types.copied,Std.bind_ok,post_ok]
  exact ⟨grow,ht,hp⟩

theorem Link_QueryLists_directFinal :
    Post Lemma.Link.QueryLists.directFinal fun r => ∀ n cells i l, RepIn n cells i l r := by
  unfold Lemma.Link.QueryLists.directFinal
  size_walk
  intro n cells i l
  simp_all [RepIn]

theorem Link_QueryLists_directJoinRep (g : eval.query.astep.Gathered)
    (r : eval.query.table.Rep) :
    Post (Lemma.Link.QueryLists.directJoinRep g r) fun g' => g'.reads = g.reads := by
  unfold Lemma.Link.QueryLists.directJoinRep eval.query.astep.Gathered.try_join_rep
  size_auto

/-! ## A junction -/

open Lemma.Link.QueryTable

theorem eval_query_astep_lists_junction_operands {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (ps : Slice eval.outcome.Place) (b : Bool) :
    Post (eval.query.astep.lists.junction_operands directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.query.table.Rep)
      h l ps b ()) fun r => OnStop r.1 False := by
  unfold eval.query.astep.lists.junction_operands eval.query.astep.lists.junction_operands_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩,rs,go⟩ -
  simp only [eval.query.astep.lists.junction_operands_loop.body,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,
    uncurry,bind_ok,eval.query.astep.lists.allocated]
  size_walk
  all_goals first | (size_done; done) | simp [core.result.Result.Insts.CoreOpsTry.branch,post_ok]

/-- What a rule without a search adds: at most `k` cells and `k` reads, and it does not stop. -/
abbrev Quiet (h : eval.heap.Heap) (g : eval.query.astep.Gathered) (k : Nat)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.Gathered) : Prop :=
  Grew h k r.2.1 ∧ OnStop r.1 False ∧ r.2.2.reads.val.length ≤ g.reads.val.length + k

/-- What a rule adds that stops only for what it adds. -/
abbrev Adds' (h : eval.heap.Heap) (g : eval.query.astep.Gathered) (k : Nat)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.Gathered) : Prop :=
  Grew h k r.2.1 ∧ OnStop r.1 (Full (h.cells.val.length + g.reads.val.length + k)) ∧
    r.2.2.reads.val.length ≤ g.reads.val.length + k

/-- The steps of a rule over a list, with the facts of each call on their own. -/
macro "lists_walk" : tactic => `(tactic| repeat' (post_step <;>
  (try dsimp only [uncurry] at *) <;>
  (try simp only [Quiet, Adds', onErr_ok, onErr_err, onStop_ok, onStop_err, onOk_ok, onOk_err,
    onSome_some, onSome_none, stopOf_stop, stopOf_need, Lemma.Proofs.deref_val] at *) <;>
  (try casesm* _ ∧ _, Grew _ _ _)))

theorem Link_QueryLists_directJunction {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (o : Option eval.outcome.Place) (ps : Slice eval.outcome.Place) (b : Bool)
    (g : eval.query.astep.Gathered) :
    Post (Lemma.Link.QueryLists.directJunction h l o ps b g) (Quiet h g (ps.val.length + 1)) := by
  unfold Lemma.Link.QueryLists.directJunction eval.query.astep.lists.try_junction
  rw [Std.bind_assoc]
  refine post_bind (eval_query_astep_lists_junction_operands hl h ps b) ?_
  rintro ⟨r,⟨⟩⟩ st
  dsimp only at st
  cases r <;> simp only [direct_read,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,eval.query.astep.lists.allocated]
  lists_walk
  all_goals size_done

/-! ## `find` -/

theorem eval_query_astep_lists_try_forced_of {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (t : Usize) :
    Post (eval.query.astep.lists.try_forced_of Lemma.Link.QueryTable.directIds h l t ())
      fun r => OnStop r.1 False := by
  unfold eval.query.astep.lists.try_forced_of
  refine post_bind (post_true _) ?_
  rintro (v|p) _
  · refine written (direct_value_writes h v) ?_
    intro r
    simp [eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,post_ok,onStop_ok]
  refine post_bind (eval_query_astep_lists_rep_of hl p) ?_
  rintro (r|reason) ⟨ok,stop⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine post_bind (post_true _) fun b _ => ?_
    split
    · exact post_ok.mpr trivial
    refine post_bind (try_copy_rep_direct r ok) ?_
    rintro ⟨result,⟨⟩⟩ ⟨dst,eq,_⟩
    change result = _ at eq
    subst result
    simp [uncurry,eval.query.astep.lists.allocated,
      post_ok,onStop_ok]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine post_residual (post_ok.mpr ?_)
    exact stop

open Lemma.plan.occurrences.Direct.Insts
open Lemma.Link.QueryLists (Candidate directReps)

theorem eval_query_astep_lists_find_results (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (rs : Slice eval.query.table.Rep)
    (pair : Slice Bool × Slice Candidate) (m : Usize) (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.find_results directIds directPlaceSlot h ps rs pair m g ()) fun r =>
      r.1 = .Ok () ∧ r.2.1.reads.val.length ≤ g.reads.val.length + ps.val.length * 2 := by
  rcases pair with ⟨fs,os⟩
  unfold eval.query.astep.lists.find_results
  simp only [eval.query.astep.lists.find_results_loop]
  refine post_loop (fun x => x.2.2.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.2.val * 2) ⟨by simp, by simp⟩ ?_
  rintro ⟨g1,⟨⟩,k⟩ ⟨a1,a2⟩
  by_cases lt : k < m
  · rw [Lemma.Link.QueryLists.direct_find_position _ _ _ _ _ _ _ _ lt]
    size_walk
    all_goals
      have := (List.getElem?_eq_some_iff.mp (by assumption : ps.val[k.val]? = some _)).1
      simp_all
      size_done
  · simp only [eval.query.astep.lists.find_results_loop.body,le_of_not_gt lt,↓reduceIte]
    size_auto

theorem eval_query_astep_lists_find_conditions {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (ps : Slice eval.outcome.Place) :
    Post (eval.query.astep.lists.find_conditions directIds directReps h l ps ()) fun r =>
      OnStop r.1 False := by
  unfold eval.query.astep.lists.find_conditions eval.query.astep.lists.find_conditions_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩,rs,go⟩ -
  simp only [eval.query.astep.lists.find_conditions_loop.body,
    Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
  size_walk
  all_goals first | (size_done; done) | simp [core.result.Result.Insts.CoreOpsTry.branch,post_ok]

theorem eval_query_astep_lists_find_candidates {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (ts : Slice Usize) (rs : Slice eval.query.table.Rep) :
    Post (eval.query.astep.lists.find_candidates directIds (Lemma_irPlanTypingSlot Bool)
      (Lemma_irPlanTypingSlot Candidate) h l ts rs ()) fun r => OnStop r.1 False := by
  unfold eval.query.astep.lists.find_candidates eval.query.astep.lists.find_candidates_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩,fv,dv⟩ -
  simp only [eval.query.astep.lists.find_candidates_loop.body,
    Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
  size_walk
  all_goals first | (size_done; done) | simp [core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

theorem eval_query_astep_Gathered_try_read (g : eval.query.astep.Gathered) (p : eval.outcome.Place)
    (u : plan.occurrences.Direct) :
    Post (eval.query.astep.Gathered.try_read directIds directPlaceSlot g p u) fun r =>
      r.1 = .Ok () ∧ r.2.1.reads.val.length ≤ g.reads.val.length + 1 := by
  cases u
  rw [direct_read]
  size_auto

theorem eval_query_table_Rep_try_of_outcome (h : eval.heap.Heap) (o : eval.outcome.Outcome)
    (u : plan.occurrences.Direct) :
    Post (eval.query.table.Rep.try_of_outcome directIds h o u) fun r =>
      ∃ rep, r.1 = .Ok rep := by
  cases u
  cases o with
  | Val v => exact direct_value_writes h v
  | Violation ids =>
    simp only [eval.query.table.Rep.try_of_outcome,direct_empty_parts,Std.bind_assoc,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    size_walk
    all_goals exact ⟨_,rfl⟩

theorem Link_QueryLists_directForce {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (t : Usize) :
    Post (Lemma.Link.QueryLists.directForce h l t) fun r => r.2 = h ∧ OnStop r.1 False := by
  unfold Lemma.Link.QueryLists.directForce
  size_walk
  size_done

theorem eval_query_astep_lists_try_find {a : eval.query.astep.lists.At}
    (hl : RepsIn C cells a.look.reps) (h : eval.heap.Heap) (v e : Usize)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.try_find Lemma_irEvalSteps_listsFindBuffer directIds directPlaceSlot
      directReps (Lemma_irPlanTypingSlot Bool) (Lemma_irPlanTypingSlot Candidate) h a v e g ())
      fun r => Quiet h g (listLen h.cells.val v.val * 3 + 4) (r.1,r.2.1,r.2.2.1) := by
  unfold eval.query.astep.lists.try_find
  simp only [Lemma_irEvalSteps_listsFindBuffer.no_match,direct_rows,Std.bind_assoc,uncurry,bind_ok,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  lists_walk
  all_goals subst_vars
  all_goals size_done

/-! ## The first and the last element -/

theorem Link_QueryLists_endRow {a : eval.query.astep.lists.At}
    (hl : RepsIn C cells a.look.reps) (h : eval.heap.Heap) (v : Usize) (b : Bool)
    (g : eval.query.astep.Gathered) :
    Post (Lemma.Link.QueryLists.endRow h a v b g) (Quiet h g 2) := by
  unfold Lemma.Link.QueryLists.endRow Lemma.Link.QueryLists.endForce
  size_walk
  all_goals subst_vars
  all_goals size_done

theorem eval_query_astep_lists_ends_of {a : eval.query.astep.lists.At}
    (hl : RepsIn C cells a.look.reps) (h : eval.heap.Heap) (vs : Slice Usize) (b : Bool)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.ends_of Lemma.Link.Lists.directRows Lemma.Link.QueryTable.directIds
        directPlaceSlot h a vs b g ()) fun r => Adds' h g (vs.val.length * 2) (r.1,r.2.1,r.2.2.1) := by
  unfold eval.query.astep.lists.ends_of eval.query.astep.lists.ends_of_loop
  refine post_loop (fun x => x.2.2.2.val ≤ vs.val.length ∧ Grew h (x.2.2.2.val * 2) x.1 ∧
    x.2.1.reads.val.length ≤ g.reads.val.length + x.2.2.2.val * 2) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, g1, ⟨⟩, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.ends_of_loop.body,Lemma.Link.QueryLists.direct_end_row,Std.bind_assoc]
  lists_walk
  all_goals size_done

/-! ## The operators over every element -/

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep

theorem body_reads (g : Gathered) (ps : Slice eval.outcome.Place) :
    Post (lists.try_read_places directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g ps ()) fun r =>
      r.1 = .Ok () ∧ r.2.1.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold lists.try_read_places lists.try_read_places_loop
  refine post_loop (fun x => x.2.2.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.2.val) ⟨by simp, by simp⟩ ?_
  rintro ⟨g2, ⟨⟩, i⟩ ⟨h1, h2⟩
  simp only [lists.try_read_places_loop.body,direct_read,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

theorem Link_QueryLists_directReadPlaces (g : Gathered) (ps : Slice eval.outcome.Place) :
    Post (Lemma.Link.QueryLists.directReadPlaces g ps) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold Lemma.Link.QueryLists.directReadPlaces
  refine post_bind (body_reads g ps) ?_
  rintro ⟨r,dst,⟨⟩⟩ ⟨eq,len⟩
  change r = _ at eq
  subst r
  simpa only [uncurry,bind_ok,plan.types.copied,post_ok] using len

open Aeneas.Std.Result in
theorem direct_body_reads (g : Gathered) (ps : Slice eval.outcome.Place) :
    lists.try_read_places directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g ps () = (do
      let g1 ← Lemma.Link.QueryLists.directReadPlaces g ps
      ok (.Ok (),g1,())) := by
  have work := body_reads g ps
  unfold Lemma.Link.QueryLists.directReadPlaces
  generalize lists.try_read_places _ _ g ps () = x at *
  cases x with
  | ret a =>
    obtain ⟨eq,_⟩ := post_ok.mp work
    rcases a with ⟨r,dst,⟨⟩⟩
    change r = _ at eq
    subst r
    simp only [uncurry,bind_ok,plan.types.copied]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem Link_QueryLists_directNeed (rs : eval.query.astep.ReadReps)
    (ps : Slice eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Post (Lemma.Link.QueryLists.directNeed rs ps more) fun r => OnStop r.1 False ∧
      r.2.val.length ≤ more.val.length + ps.val.length := by
  have loop : Post (eval.query.astep.try_need_in_order
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rs ps more ()) fun r =>
      OnStop r.1 False ∧ r.2.1.val.length ≤ more.val.length + ps.val.length := by
    unfold eval.query.astep.try_need_in_order eval.query.astep.try_need_in_order_loop
    refine post_loop (fun x => x.2.2.2.2.val ≤ ps.val.length ∧
      x.1.val.length ≤ more.val.length + x.2.2.2.2.val) ⟨by simp, by simp⟩ ?_
    rintro ⟨m,⟨⟩,f,b,k⟩ ⟨a1,a2⟩
    simp only [eval.query.astep.try_need_in_order_loop.body,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
      eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    size_auto
  unfold Lemma.Link.QueryLists.directNeed
  refine post_bind loop ?_
  rintro ⟨r,dst,⟨⟩⟩ post
  exact post_ok.mpr post

open Aeneas.Std.Result in
theorem direct_needed (rr : ReadReps) (ps : Slice eval.outcome.Place)
    (more : alloc.vec.Vec eval.outcome.Place) :
    try_need_in_order (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
        rr ps more () = (do
      let (r,m) ← directNeed rr ps more
      ok (r,m,())) := by
  unfold directNeed
  generalize try_need_in_order _ rr ps more () = x
  cases x with
  | ret a =>
    rcases a with ⟨r,m,⟨⟩⟩
    simp only [uncurry,bind_ok]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

def directEw (h : eval.heap.Heap) (a : lists.At) (v e : Usize)
    (g : Gathered) (more : alloc.vec.Vec eval.outcome.Place) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      Gathered × alloc.vec.Vec eval.outcome.Place) := do
  let (r,h1,g1,m1,_) ← lists.try_elementwise
    plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep h a v e g more ()
  Result.ok (r,h1,g1,m1)

/-- What a rule over a list of `n` elements adds, with a search that adds at most `N`. -/
abbrev OverList (h : eval.heap.Heap) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) (n N : Nat)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place) : Prop :=
  Grew h (n * 4 + N + 4) r.2.1 ∧
    OnStop r.1 (Full (h.cells.val.length + (n * 4 + 3 * N + 4))) ∧
    r.2.2.1.reads.val.length ≤ g.reads.val.length + n * 4 + 4 ∧
    r.2.2.2.val.length ≤ more.val.length + n

/-- The search of `elementwise` over the list `v` with the body `e`, when it runs. -/
def ElementSearch (a : eval.query.astep.lists.At) (h : eval.heap.Heap) (v e : Usize)
    (more : alloc.vec.Vec eval.outcome.Place) (N : Nat) : Prop :=
  ∀ h1 ts ps more1 f s more0,
    Lemma.Link.QueryLists.directElements h a.place v e = .ok ((ts, ps), h1) →
    Lemma.Link.QueryLists.directNeed a.look.reps (alloc.vec.Vec.deref ps) more = .ok (.Ok true, more1) →
    eval.query.astep.lists.try_elementwise_loop a.look.ctx.program a.look.ctx.annotations
      a.look.ctx.tables a.look.ctx.request a.look.reps ps false false false true 0#usize =
        .ok (false, false, f, true) →
    s.val = [⟨a.rho, .Val v⟩] → more0.val.length = 0 →
    Post (Lemma.Link.QueryLists.directSearch h1 a.look a.place .Values s more0) (SearchSize h1 1 0 N)

set_option maxHeartbeats 4000000 in
theorem eval_query_astep_lists_elementwise {a : eval.query.astep.lists.At} {h : eval.heap.Heap}
    {v e : Usize} {more : alloc.vec.Vec eval.outcome.Place} {N : Nat}
    (hs : ElementSearch a h v e more N) (g : eval.query.astep.Gathered) :
    Post (Lemma.Size.directEw h a v e g more)
      (OverList h g more (listLen h.cells.val v.val) N) := by
  unfold ElementSearch at hs
  unfold SearchSize at hs
  have f1 := post_and (post_eq _) (Link_QueryLists_directElements h a.place v e)
  have f2 := fun ps => post_and (post_eq _) (Link_QueryLists_directNeed a.look.reps ps more)
  unfold OverList
  unfold Lemma.Size.directEw eval.query.astep.lists.try_elementwise
  simp only [Lemma.Size.direct_rows,Lemma.Size.direct_needed,Lemma.Link.QueryLists.direct_violation,
    Lemma.Link.QueryLists.blankViolation,Lemma.Link.QueryLists.direct_join,
    Lemma.Link.QueryTable.direct_read,Lemma.Size.direct_body_reads,Lemma.Link.QueryLists.direct_search,
    Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte]
  lists_walk
  all_goals
    (try simp only [Bool.not_eq_true] at *)
    subst_vars
  all_goals first | assumption | rfl | size_done

/-- The operator reads the body `e` at every element of its list. -/
def EveryNode : ir.program.Node → Usize → Prop
  | .Filter _ e, x => e = x
  | .Sort _ e _, x => e = x
  | .Sum _ e _, x => e = x
  | .Product _ e, x => e = x
  | _, _ => False

/-- The searches of an operator over the list `v`, when they run. -/
def EverySearch (a : eval.query.astep.lists.At) (h : eval.heap.Heap) (v : Usize)
    (more : alloc.vec.Vec eval.outcome.Place) (N : Nat) : Prop :=
  ∀ n e, a.ctx.program.exprs.nodes.val[a.place.expr.val]? = some n → EveryNode n e →
    ElementSearch a h v e more N

open Aeneas.Std.Result in
theorem direct_quantifier (h : eval.heap.Heap) (a : eval.query.astep.lists.At) (v e : Usize)
    (b : Bool) (g : eval.query.astep.Gathered) (more : alloc.vec.Vec eval.outcome.Place) :
    (do
      let run ← eval.query.astep.lists.try_quantifier
        plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
        plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.query.table.Rep)
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
        h a v e b g ()
      ok (run.1,run.2.1,run.2.2.1,more) : Result (core.result.Result Unit eval.query.table.Halt ×
        eval.heap.Heap × eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place)) = (do
      let ((_, ps), heap1) ← Lemma.Link.QueryLists.directElements h a.place v e
      let (r, heap2, g1) ← Lemma.Link.QueryLists.directJunction heap1 a.look (some a.rho)
        (alloc.vec.Vec.deref ps) b g
      ok (r, heap2, g1, more)) := by
  unfold eval.query.astep.lists.try_quantifier Lemma.Link.QueryLists.directJunction
  simp only [direct_rows,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

end Lemma.Size
