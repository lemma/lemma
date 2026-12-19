module

public import Proofs.Query.SizeRules
public import Proofs.Query.SizeStep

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
    Post (eval.query.astep.lists.rep_copy l p) fun r => OnOk r (RepCap C cells) ∧ OnStop r False := by
  unfold eval.query.astep.lists.rep_copy
  size_walk
  all_goals size_done

theorem eval_query_astep_lists_lists_of (r : eval.query.table.Rep) (hr : RepCap C cells r) :
    Post (eval.query.astep.lists.lists_of r) fun v => v.val.length ≤ C.lists ∧
      ListsIn C.len cells v.val := by
  unfold eval.query.astep.lists.lists_of
  size_walk
  · simp [ListsIn]
  · simp [ListsIn]
  · refine post_mono (alloc_slice_Slice_to_vec _ _ fun _ => rfl) fun v hv => ?_
    rw [hv, vec_deref]
    exact hr.2

theorem eval_query_astep_lists_length (h : eval.heap.Heap) (v : Usize) :
    Post (eval.query.astep.lists.length h v) fun n => n.val = listLen h.cells.val v.val := by
  unfold eval.query.astep.lists.length
  size_walk
  simp_all

theorem eval_query_astep_lists_element_places (h : eval.heap.Heap) (p : eval.outcome.Place)
    (v e : Usize) :
    Post (eval.query.astep.lists.element_places h p v e) fun r =>
      Grew h (listLen h.cells.val v.val * 3) r.2 ∧
        r.1.1.val.length = listLen h.cells.val v.val ∧
          r.1.2.val.length = listLen h.cells.val v.val := by
  have loop : ∀ n : Usize, Post (eval.query.astep.lists.element_places_loop h p v e n
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new eval.outcome.Place) 0#usize) fun r =>
        Grew h (n.val * 3) r.1 ∧ r.2.1.val.length = n.val ∧ r.2.2.val.length = n.val := by
    intro n
    unfold eval.query.astep.lists.element_places_loop
    refine post_loop (fun x => x.2.2.2.val ≤ n.val ∧ Grew h (x.2.2.2.val * 3) x.1 ∧
      x.2.1.val.length = x.2.2.2.val ∧ x.2.2.1.val.length = x.2.2.2.val)
      ⟨by simp, (Grew.refl _).mono (by simp), by simp, by simp⟩ ?_
    rintro ⟨h1, ts, ps, k⟩ ⟨a1, a2, a3, a4⟩
    simp only [eval.query.astep.lists.element_places_loop.body]
    size_walk
    all_goals size_done
  unfold eval.query.astep.lists.element_places
  size_walk
  simp_all
  size_done

theorem eval_query_astep_lists_final_rep :
    Post eval.query.astep.lists.final_rep fun r => ∀ n cells i l, RepIn n cells i l r := by
  unfold eval.query.astep.lists.final_rep
  size_walk
  intro n cells i l
  simp_all [RepIn]

theorem eval_query_astep_Gathered_join_rep (g : eval.query.astep.Gathered)
    (r : eval.query.table.Rep) :
    Post (eval.query.astep.Gathered.join_rep g r) fun g' => g'.reads = g.reads := by
  unfold eval.query.astep.Gathered.join_rep
  size_auto

/-! ## A junction -/

theorem eval_query_astep_lists_junction_loop0_loop0 (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (b : Bool) (g : eval.query.astep.Gathered)
    (rs : alloc.vec.Vec eval.query.table.Rep) (m : Usize) :
    Post (eval.query.astep.lists.junction_loop0_loop0 h ps b g rs m 0#usize) fun r =>
      Grew h ps.val.length r.1 ∧ r.2.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold eval.query.astep.lists.junction_loop0_loop0
  refine post_loop (fun x => x.2.2.val ≤ ps.val.length ∧ Grew h x.2.2.val x.1 ∧
    x.2.1.reads.val.length ≤ g.reads.val.length + x.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, g1, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.junction_loop0_loop0.body]
  size_walk
  all_goals
    try have := (List.getElem?_eq_some_iff.mp (by assumption : ps.val[k.val]? = some _)).1
    size_done

theorem eval_query_astep_lists_junction_loop0_loop2 (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (b : Bool) (g : eval.query.astep.Gathered)
    (rs : alloc.vec.Vec eval.query.table.Rep) (m : Usize) :
    Post (eval.query.astep.lists.junction_loop0_loop2 h ps b g rs m 0#usize) fun r =>
      Grew h ps.val.length r.1 ∧ r.2.reads.val.length ≤ g.reads.val.length + ps.val.length :=
  eval_query_astep_lists_junction_loop0_loop0 h ps b g rs m

theorem eval_query_astep_lists_junction_loop0_loop4 (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (b : Bool) (g : eval.query.astep.Gathered)
    (rs : alloc.vec.Vec eval.query.table.Rep) (m : Usize) :
    Post (eval.query.astep.lists.junction_loop0_loop4 h ps b g rs m 0#usize) fun r =>
      Grew h ps.val.length r.1 ∧ r.2.reads.val.length ≤ g.reads.val.length + ps.val.length :=
  eval_query_astep_lists_junction_loop0_loop0 h ps b g rs m

theorem eval_query_astep_lists_junction_loop0_loop6 (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (b : Bool) (g : eval.query.astep.Gathered)
    (rs : alloc.vec.Vec eval.query.table.Rep) (m : Usize) :
    Post (eval.query.astep.lists.junction_loop0_loop6 h ps b g rs m 0#usize) fun r =>
      Grew h ps.val.length r.1 ∧ r.2.reads.val.length ≤ g.reads.val.length + ps.val.length :=
  eval_query_astep_lists_junction_loop0_loop0 h ps b g rs m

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
    onSome_some, onSome_none, stopOf_stop, stopOf_need, vec_deref] at *) <;>
  (try casesm* _ ∧ _, Grew _ _ _)))

theorem eval_query_astep_lists_junction {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (o : Option eval.outcome.Place) (ps : Slice eval.outcome.Place) (b : Bool)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.junction h l o ps b g) (Quiet h g (ps.val.length + 1)) := by
  unfold eval.query.astep.lists.junction eval.query.astep.lists.junction_loop0
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨rs, go⟩ -
  simp only [eval.query.astep.lists.junction_loop0.body]
  size_walk
  all_goals size_done

/-! ## `find` -/

theorem eval_query_astep_lists_forced_of {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (t : Usize) :
    Post (eval.query.astep.lists.forced_of h l t) fun r => r.2 = h ∧ OnStop r.1 False := by
  unfold eval.query.astep.lists.forced_of
  size_walk
  all_goals size_done

theorem eval_query_astep_lists_find_loop2 (h : eval.heap.Heap) (g : eval.query.astep.Gathered)
    (ps : alloc.vec.Vec eval.outcome.Place) (rs : alloc.vec.Vec eval.query.table.Rep)
    (fs : alloc.vec.Vec Bool)
    (os : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))) (m : Usize) :
    Post (eval.query.astep.lists.find_loop2 h g ps rs fs os m 0#usize) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length * 2 := by
  unfold eval.query.astep.lists.find_loop2
  refine post_loop (fun x => x.2.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.val * 2) ⟨by simp, by simp⟩ ?_
  rintro ⟨g1, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.find_loop2.body]
  size_walk
  all_goals
    try have := (List.getElem?_eq_some_iff.mp (by assumption : ps.val[k.val]? = some _)).1
    simp_all
    size_done

theorem eval_query_astep_lists_find_loop3 (h : eval.heap.Heap) (g : eval.query.astep.Gathered)
    (ps : alloc.vec.Vec eval.outcome.Place) (rs : alloc.vec.Vec eval.query.table.Rep)
    (fs : alloc.vec.Vec Bool)
    (os : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))) (m : Usize) :
    Post (eval.query.astep.lists.find_loop3 h g ps rs fs os m 0#usize) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length * 2 :=
  eval_query_astep_lists_find_loop2 h g ps rs fs os m

theorem eval_query_astep_lists_find_loop0 {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (ps : alloc.vec.Vec eval.outcome.Place) (n : Usize) :
    Post (eval.query.astep.lists.find_loop0 h l.ctx.program l.ctx.annotations l.ctx.tables
      l.ctx.request l.reps ps n (alloc.vec.Vec.new eval.query.table.Rep) none true) fun r =>
      OnSome r.2 fun e => StopOf e False := by
  unfold eval.query.astep.lists.find_loop0
  refine post_loop (fun x => OnSome x.2.1 fun e => StopOf e False)
    (show OnSome none _ from trivial) ?_
  rintro ⟨rs, o, go⟩ a1
  simp only [eval.query.astep.lists.find_loop0.body]
  size_auto

theorem eval_query_astep_lists_find_loop1 {l : eval.query.astep.Look} (hl : RepsIn C cells l.reps)
    (h : eval.heap.Heap) (ts : alloc.vec.Vec Usize) (rs : alloc.vec.Vec eval.query.table.Rep) :
    Post (eval.query.astep.lists.find_loop1 h l.ctx.program l.ctx.annotations l.ctx.tables
      l.ctx.request l.reps ts rs none (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new _) 0#usize) fun r =>
      r.1 = h ∧ OnSome r.2.1 fun e => StopOf e False := by
  unfold eval.query.astep.lists.find_loop1
  refine post_loop (fun x => x.1 = h ∧ OnSome x.2.1 fun e => StopOf e False)
    ⟨rfl, show OnSome none _ from trivial⟩ ?_
  rintro ⟨h1, o, v, v1, k⟩ ⟨rfl, a1⟩
  simp only [eval.query.astep.lists.find_loop1.body]
  size_auto

theorem eval_query_astep_lists_find {a : eval.query.astep.lists.At}
    (hl : RepsIn C cells a.look.reps) (h : eval.heap.Heap) (v e : Usize)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.find h a v e g)
      (Quiet h g (listLen h.cells.val v.val * 3 + 4)) := by
  unfold eval.query.astep.lists.find
  size_walk
  all_goals subst_vars
  all_goals size_done

/-! ## The first and the last element -/

theorem eval_query_astep_lists_end_of {a : eval.query.astep.lists.At}
    (hl : RepsIn C cells a.look.reps) (h : eval.heap.Heap) (v : Usize) (b : Bool)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.end_of h a v b g) (Quiet h g 2) := by
  unfold eval.query.astep.lists.end_of
  size_walk
  all_goals subst_vars
  all_goals size_done

theorem eval_query_astep_lists_ends_of {a : eval.query.astep.lists.At}
    (hl : RepsIn C cells a.look.reps) (h : eval.heap.Heap) (vs : Slice Usize) (b : Bool)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.ends_of h a vs b g) (Adds' h g (vs.val.length * 2)) := by
  unfold eval.query.astep.lists.ends_of eval.query.astep.lists.ends_of_loop
  refine post_loop (fun x => x.2.2.val ≤ vs.val.length ∧ Grew h (x.2.2.val * 2) x.1 ∧
    x.2.1.reads.val.length ≤ g.reads.val.length + x.2.2.val * 2) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, g1, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.ends_of_loop.body]
  lists_walk
  all_goals size_done

/-! ## The operators over every element -/

theorem eval_query_astep_lists_elementwise_loop1 (g : eval.query.astep.Gathered)
    (ps : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.lists.elementwise_loop1 g ps 0#usize) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold eval.query.astep.lists.elementwise_loop1
  refine post_loop (fun x => x.2.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.val) ⟨by simp, by simp⟩ ?_
  rintro ⟨g1, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.elementwise_loop1.body]
  size_auto

theorem eval_query_astep_lists_elementwise_loop2 (g : eval.query.astep.Gathered)
    (ps : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.lists.elementwise_loop2 g ps 0#usize) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold eval.query.astep.lists.elementwise_loop2
  refine post_loop (fun x => x.2.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.val) ⟨by simp, by simp⟩ ?_
  rintro ⟨g1, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.elementwise_loop2.body]
  size_auto

theorem eval_query_astep_lists_elementwise_loop3 (g : eval.query.astep.Gathered)
    (ps : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.lists.elementwise_loop3 g ps 0#usize) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  unfold eval.query.astep.lists.elementwise_loop3
  refine post_loop (fun x => x.2.val ≤ ps.val.length ∧
    x.1.reads.val.length ≤ g.reads.val.length + x.2.val) ⟨by simp, by simp⟩ ?_
  rintro ⟨g1, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.elementwise_loop3.body]
  size_auto

theorem eval_query_astep_need_in_order (rs : eval.query.astep.ReadReps)
    (ps : Slice eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.need_in_order rs ps more) fun r => OnStop r.1 False ∧
      r.2.val.length ≤ more.val.length + ps.val.length := by
  have loop : ∀ n, Post (eval.query.astep.need_in_order_loop rs ps more n false 0#usize) fun r =>
      r.1.val.length ≤ more.val.length + ps.val.length := by
    intro n
    unfold eval.query.astep.need_in_order_loop
    refine post_loop (fun x => x.2.2.2.val ≤ ps.val.length ∧
      x.1.val.length ≤ more.val.length + x.2.2.2.val) ⟨by simp, by simp⟩ ?_
    rintro ⟨m, f, b, k⟩ ⟨a1, a2⟩
    simp only [eval.query.astep.need_in_order_loop.body]
    size_auto
  unfold eval.query.astep.need_in_order
  size_auto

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
    eval.query.astep.lists.element_places h a.place v e = .ok ((ts, ps), h1) →
    eval.query.astep.need_in_order a.look.reps (alloc.vec.Vec.deref ps) more = .ok (.Ok true, more1) →
    eval.query.astep.lists.elementwise_loop0 a.look.ctx.program a.look.ctx.annotations
      a.look.ctx.tables a.look.ctx.request a.look.reps ps false false false true 0#usize =
        .ok (false, false, f, true) →
    s.val = [⟨a.rho, .Val v⟩] → more0.val.length = 0 →
    Post (eval.query.astep.search h1 a.look a.place .Values s more0) (SearchSize h1 1 0 N)

set_option maxHeartbeats 4000000 in
theorem eval_query_astep_lists_elementwise {a : eval.query.astep.lists.At} {h : eval.heap.Heap}
    {v e : Usize} {more : alloc.vec.Vec eval.outcome.Place} {N : Nat}
    (hs : ElementSearch a h v e more N) (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.elementwise h a v e g more)
      (OverList h g more (listLen h.cells.val v.val) N) := by
  unfold ElementSearch at hs
  unfold SearchSize at hs
  have f1 := post_and (post_eq _) (eval_query_astep_lists_element_places h a.place v e)
  have f2 := fun ps => post_and (post_eq _) (eval_query_astep_need_in_order a.look.reps ps more)
  unfold OverList
  unfold eval.query.astep.lists.elementwise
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

set_option maxHeartbeats 4000000 in
theorem eval_query_astep_lists_over_list {a : eval.query.astep.lists.At} {h : eval.heap.Heap}
    {v : Usize} {more : alloc.vec.Vec eval.outcome.Place} {N : Nat}
    (hl : RepsIn C cells a.look.reps) (hs : EverySearch a h v more N)
    (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.over_list h a v g more)
      (OverList h g more (listLen h.cells.val v.val) N) := by
  have fs := fun e (he : ElementSearch a h v e more N) => eval_query_astep_lists_elementwise he g
  replace hs : ∀ n, a.ctx.program.exprs.nodes.val[a.place.expr.val]? = some n → ∀ e,
    EveryNode n e → Post (eval.query.astep.lists.elementwise h a v e g more) _ :=
    fun n hn e he => fs e (hs n e hn he)
  clear fs
  unfold OverList at *
  unfold eval.query.astep.lists.over_list
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  replace hs := hs n hn
  cases n
  all_goals try exact post_fail
  all_goals first
    | exact hs _ rfl
    | (clear hs
       lists_walk
       size_end)

/-- The bound of an operator over the lists of a set, of `n` elements each at most. -/
def overLen (n N : Nat) : Nat := n * 4 + 3 * N + 5

theorem OverList.len {h : eval.heap.Heap} {g : eval.query.astep.Gathered}
    {more : alloc.vec.Vec eval.outcome.Place} {m n N : Nat} {r} (hr : OverList h g more m N r)
    (hm : m ≤ n) : Grew h (overLen n N) r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + overLen n N)) ∧
      r.2.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
      r.2.2.2.val.length ≤ more.val.length + n := by
  have : N ≤ 3 * N := by omega
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold overLen
  exact ⟨h1.mono (by omega), h2.mono fun h => h.mono (by omega), by omega, by omega⟩

theorem eval_query_astep_lists_over_lists {a : eval.query.astep.lists.At} {h : eval.heap.Heap}
    {vs : Slice Usize} {more : alloc.vec.Vec eval.outcome.Place} {n N : Nat}
    (hl : RepsIn C cells a.look.reps) (h1 : vs.val.length ≤ 1) (hv : ListsIn n h.cells.val vs.val)
    (hs : ∀ v ∈ vs.val, EverySearch a h v more N) (g : eval.query.astep.Gathered) :
    Post (eval.query.astep.lists.over_lists h a vs g more) fun r =>
      Grew h (overLen n N) r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + g.reads.val.length + overLen n N)) ∧
      r.2.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
      r.2.2.2.val.length ≤ more.val.length + n := by
  have fs : ∀ v ∈ vs.val, _ := fun v hm => post_mono (eval_query_astep_lists_over_list hl (hs v hm) g)
    fun r hr => hr.len (hv v hm).2
  unfold eval.query.astep.lists.over_lists eval.query.astep.lists.over_lists_loop
  refine post_loop (fun x => (x.2.2.2.val = 0 ∧ x.1 = h ∧ x.2.1 = g ∧ x.2.2.1 = more) ∨
    (1 ≤ x.2.2.2.val ∧ Grew h (overLen n N) x.1 ∧
      x.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
      x.2.2.1.val.length ≤ more.val.length + n)) (.inl ⟨rfl, rfl, rfl, rfl⟩) ?_
  rintro ⟨h2, g2, m2, i⟩ (⟨a1, rfl, rfl, rfl⟩ | ⟨a1, a2, a3, a4⟩)
  · simp only [eval.query.astep.lists.over_lists_loop.body]
    lists_walk
    all_goals first
      | exact List.mem_of_getElem? (by assumption)
      | (refine .inr ?_; size_done)
      | size_done
  · simp only [eval.query.astep.lists.over_lists_loop.body]
    rw [ite_eq_right (by scalar_tac)]
    lists_walk
    size_done

/-! ## The operators with one search -/

/-- What a rule adds: at most `K` cells and `M` places that are needed. -/
abbrev RuleSize (h : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (K M : Nat)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Grew h K r.2.1 ∧ OnStop r.1 (Full (h.cells.val.length + K)) ∧ r.2.2.val.length ≤ more.val.length + M

/-- A search that adds at most `N`, with nothing fixed. -/
def PlainSearch (l : eval.query.astep.Look) (p : eval.outcome.Place) (m : eval.query.astep.Mode)
    (h : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (N : Nat) : Prop :=
  ∀ s, s.val = [] →
    Post (eval.query.astep.search h l p m s more) (SearchSize h 0 more.val.length N)

/-- The operators over each list of the set `r` of their list, once it is not `Top`. -/
theorem body_rest {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1)
    (hl : RepsIn C h.cells.val l.reps) {r : eval.query.table.Rep} (hr : RepCap C h.cells.val r)
    (hs : ∀ vs, eval.query.astep.lists.lists_of r = .ok vs →
      ∀ v ∈ vs.val, EverySearch ⟨c, l, p, { p with expr := x }⟩ h v more N)
    (g : eval.query.astep.Gathered) (hg : g.reads.val = []) :
    Post (do
      let b1 ← eval.query.decide.may_violation r
      let g1 ←
        if b1
        then
          do
          let r1 ← eval.query.astep.lists.final_rep
          let g2 ← eval.query.astep.Gathered.join_rep g r1
          eval.query.astep.Gathered.read g2 { p with expr := x }
        else Result.ok g
      let v ← eval.query.astep.lists.lists_of r
      let s := alloc.vec.Vec.deref v
      let (r1, heap1, g2, more1) ←
        eval.query.astep.lists.over_lists h
          { ctx := c, look := l, place := p, rho := { p with expr := x } } s g1 more
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← eval.query.astep.Gathered.into_result g2
        Result.ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        Result.ok (r2, heap1, more1)) (RuleSize h more (overLen C.len N + 1) (C.len + N)) := by
  unfold RuleSize
  refine post_bind (post_true _) fun b _ => ?_
  refine post_bind (P := fun g1 => g1.reads.val.length ≤ 1) ?_ fun g1 hg1 => ?_
  · lists_walk
    all_goals simp_all
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_lists_of r hr)) fun vs hv => ?_
  refine post_bind (eval_query_astep_lists_over_lists (n := C.len) hl (by rw [vec_deref]; omega)
    (by rw [vec_deref]; exact hv.2.2) (by rw [vec_deref]; exact hs vs hv.1) g1) ?_
  rintro ⟨r1, h1, g2, m⟩ ⟨a1, a2, a3, a4⟩
  generalize overLen C.len N = K at *
  dsimp only at a1 a2 a3 a4
  lists_walk
  all_goals size_done

theorem SearchSize.rule {l : eval.query.astep.Look} {p : eval.outcome.Place}
    {m : eval.query.astep.Mode} {h : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place}
    {N K M : Nat} (hm : PlainSearch l p m h more N) (hK : 3 * N ≤ K) (hM : N ≤ M) :
    Post (do
      let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
      let (r1, heap1, more1) ← eval.query.astep.search h l p m s more
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue g =>
        let a ← eval.query.astep.Gathered.into_result g
        Result.ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        Result.ok (r2, heap1, more1)) (RuleSize h more K M) := by
  unfold PlainSearch SearchSize at hm
  unfold RuleSize
  lists_walk
  all_goals try rfl
  all_goals size_done

theorem eval_query_astep_lists_body_operator {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1)
    (hl : RepsIn C h.cells.val l.reps)
    (hm : ∀ a b, c.program.exprs.nodes.val[p.expr.val]? = some (.Map a b) → PlainSearch l p .Pass h more N)
    (hs : ∀ r, eval.query.astep.lists.rep_of l { p with expr := x } = .ok (.Ok r) →
      eval.query.table.Rep.is_top r = .ok false → ∀ vs, eval.query.astep.lists.lists_of r = .ok vs →
      ∀ v ∈ vs.val, EverySearch ⟨c, l, p, { p with expr := x }⟩ h v more N) :
    Post (eval.query.astep.lists.body_operator c h l p x more)
      (RuleSize h more (overLen C.len N + 1) (C.len + N)) := by
  unfold eval.query.astep.lists.body_operator
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_rep_of hl { p with expr := x })) ?_
  rintro r ⟨e1, e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · refine post_residual (post_ok.mpr ?_)
    exact ⟨(Grew.refl _).mono (Nat.zero_le _), StopOf.mono e3 False.elim, Nat.le_add_right _ _⟩
  refine post_bind (P := fun g => g.reads.val = []) ?_ fun g hg => ?_
  · unfold eval.query.astep.Gathered.new
    lists_walk
    rfl
  refine post_bind_eq fun b hb => ?_
  cases b with
  | true =>
    simp only [↓reduceIte]
    lists_walk
    exact ⟨(Grew.refl _).mono (Nat.zero_le _), trivial, Nat.le_add_right _ _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
    cases n
    all_goals first
      | exact body_rest h1 hl e2 (hs _ e1 hb) g hg
      | exact SearchSize.rule (hm _ _ hn) (by unfold overLen; omega) (Nat.le_add_left _ _)

theorem eval_query_astep_lists_end {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1)
    (hl : RepsIn C h.cells.val l.reps) (hm : PlainSearch l p .Pass h more N) :
    Post (eval.query.astep.lists.end c h l p x more)
      (RuleSize h more (4 * N + 4) N) := by
  unfold PlainSearch SearchSize at hm
  unfold RuleSize
  unfold eval.query.astep.lists.end
  refine post_bind (eval_query_astep_lists_rep_of hl { p with expr := x }) ?_
  rintro r ⟨e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · refine post_residual (post_ok.mpr ?_)
    exact ⟨(Grew.refl _).mono (Nat.zero_le _), StopOf.mono e3 False.elim, Nat.le_add_right _ _⟩
  refine post_bind (post_true _) fun n _ => post_bind (post_true _) fun b _ => ?_
  refine post_bind (eval_query_astep_lists_lists_of (C := C) a e2) fun vs hv => ?_
  lists_walk
  all_goals try rfl
  all_goals size_done

/-! ## `lookup` -/

theorem eval_query_astep_lists_lookup_loop3_loop0 (h : eval.heap.Heap) (ks : alloc.vec.Vec Usize)
    (rs : alloc.vec.Vec eval.query.table.Rep) (r : eval.query.table.Rep) (rows vals : eval.heap.Span) :
    Post (eval.query.astep.lists.lookup_loop3_loop0 h ks rs r rows vals 0#usize) fun x =>
      Grew h rows.len.val x.1 := by
  unfold eval.query.astep.lists.lookup_loop3_loop0
  refine post_loop (fun x => x.2.2.val ≤ rows.len.val ∧ Grew h x.2.2.val x.1) ⟨by simp, Grew.refl _⟩ ?_
  rintro ⟨h1, r1, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.lookup_loop3_loop0.body]
  size_auto

theorem eval_query_astep_lists_lookup_loop5_loop0 (h : eval.heap.Heap) (ks : alloc.vec.Vec Usize)
    (rs : alloc.vec.Vec eval.query.table.Rep) (r : eval.query.table.Rep) (rows vals : eval.heap.Span) :
    Post (eval.query.astep.lists.lookup_loop5_loop0 h ks rs r rows vals 0#usize) fun x =>
      Grew h rows.len.val x.1 :=
  eval_query_astep_lists_lookup_loop3_loop0 h ks rs r rows vals

theorem eval_query_astep_lists_lookup_loop3 {n : Nat} (h : eval.heap.Heap)
    (ks : alloc.vec.Vec Usize) (rs : alloc.vec.Vec eval.query.table.Rep)
    (g : eval.query.astep.Gathered) (r : eval.query.table.Rep) (ts : alloc.vec.Vec Usize)
    (ht : ListsIn n h.cells.val ts.val) :
    Post (eval.query.astep.lists.lookup_loop3 h ks rs g r ts 0#usize) fun x =>
      Grew h (ts.val.length * n) x.2 ∧ OnStop x.1 (Full (h.cells.val.length + ts.val.length * n)) := by
  unfold eval.query.astep.lists.lookup_loop3
  refine post_loop (fun x => x.2.2.val ≤ ts.val.length ∧ Grew h (x.2.2.val * n) x.1)
    ⟨by simp, (Grew.refl _).mono (by simp)⟩ ?_
  rintro ⟨h1, r1, k⟩ ⟨a1, a2⟩
  have a3 : k.val * n ≤ ts.val.length * n := Nat.mul_le_mul_right _ a1
  simp only [eval.query.astep.lists.lookup_loop3.body]
  lists_walk
  · rename_i v hv _ rows _ hc h2 _ hp hs i hi
    have hr : rows.len.val ≤ n := by
      have := ht.at (by assumption : h.cells.val <+: h1.cells.val) (List.mem_of_getElem? hv)
      simpa [listLen, hc, cellLen] using this
    exact ⟨by scalar_tac, (by assumption : h.cells.val <+: h1.cells.val).trans hp,
      count_step (by assumption) (by omega) (by scalar_tac)⟩
  all_goals size_done

theorem eval_query_astep_lists_lookup_loop5 {n : Nat} (h : eval.heap.Heap)
    (ks : alloc.vec.Vec Usize) (rs : alloc.vec.Vec eval.query.table.Rep)
    (g : eval.query.astep.Gathered) (r : eval.query.table.Rep) (ts : alloc.vec.Vec Usize)
    (ht : ListsIn n h.cells.val ts.val) :
    Post (eval.query.astep.lists.lookup_loop5 h ks rs g r ts 0#usize) fun x =>
      Grew h (ts.val.length * n) x.2 ∧ OnStop x.1 (Full (h.cells.val.length + ts.val.length * n)) :=
  eval_query_astep_lists_lookup_loop3 h ks rs g r ts ht

theorem eval_query_astep_lists_reps_in_order {l : eval.query.astep.Look}
    (hl : RepsIn C cells l.reps) (ps : Slice eval.outcome.Place) :
    Post (eval.query.astep.lists.reps_in_order l ps) fun r => OnStop r False := by
  unfold eval.query.astep.lists.reps_in_order eval.query.astep.lists.reps_in_order_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨rs, b, k⟩ -
  simp only [eval.query.astep.lists.reps_in_order_loop.body]
  lists_walk
  size_done

theorem eval_query_astep_lists_lookup {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {h : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place}
    {N : Nat} (h1 : C.lists ≤ 1) (hl : RepsIn C h.cells.val l.reps)
    (hm : PlainSearch l p .Pass h more N) :
    Post (eval.query.astep.lists.lookup c h l p more)
      (RuleSize h more (C.len + 3 * N) N) := by
  have sr := SearchSize.rule (K := C.len + 3 * N) hm (by omega) (Nat.le_refl _)
  have none : ∀ a, RuleSize h more (C.len + 3 * N) N (.Ok a, h, more) := fun a =>
    ⟨(Grew.refl _).mono (Nat.zero_le _), trivial, Nat.le_add_right _ _⟩
  have err : ∀ {e}, StopOf e False →
      RuleSize h more (C.len + 3 * N) N (.Err e, h, more) := fun he =>
    ⟨(Grew.refl _).mono (Nat.zero_le _), StopOf.mono he False.elim, Nat.le_add_right _ _⟩
  unfold eval.query.astep.lists.lookup
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  cases n
  all_goals try exact post_fail
  rename_i t ks
  refine post_bind (post_true _) fun ks1 _ => ?_
  refine post_bind (eval_query_astep_lists_rep_copy hl { p with expr := t }) ?_
  rintro r ⟨e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err e3))
  have tabs : ∀ (ks : alloc.vec.Vec Usize) (rs : alloc.vec.Vec eval.query.table.Rep)
      (g : eval.query.astep.Gathered) (r : eval.query.table.Rep), Post (do
      let tables ← eval.query.astep.lists.lists_of a
      let (r2, heap1) ← eval.query.astep.lists.lookup_loop3 h ks rs g r tables 0#usize
      Result.ok (r2, heap1, more)) (RuleSize h more (C.len + 3 * N) N) := by
    intro ks rs g r
    refine post_bind (eval_query_astep_lists_lists_of (C := C) a e2) fun vs hv => ?_
    refine post_bind (eval_query_astep_lists_lookup_loop3 h ks rs g r vs hv.2) ?_
    rintro ⟨r2, h2⟩ ⟨g1, g2⟩
    have hb : vs.val.length * C.len ≤ C.len :=
      (Nat.mul_le_mul_right _ (hv.1.trans h1)).trans (by omega)
    exact post_ok.mpr ⟨g1.mono (by omega), g2.mono fun h => h.mono (by omega),
      Nat.le_add_right _ _⟩
  refine post_bind (post_true _) fun b _ => ?_
  split
  · refine post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ => ?_
    exact post_ok.mpr (none _)
  refine post_bind (post_true _) fun (ds, ks2) _ => ?_
  refine post_bind (eval_query_astep_lists_reps_in_order hl _) fun rs e4 => ?_
  refine post_branch (fun rs ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err e4))
  refine post_bind (post_true _) fun (b1, b2) _ => post_bind (post_true _) fun b3 _ => ?_
  split
  · refine post_bind (post_true _) fun g _ => ?_
    split
    · exact post_bind (post_true _) fun g _ => post_ok.mpr (none _)
    refine post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
      post_bind (post_true _) fun r _ => ?_
    exact tabs _ _ _ _
  split
  · refine post_bind (post_true _) fun g _ => ?_
    split
    · exact post_bind (post_true _) fun g _ => post_ok.mpr (none _)
    refine post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
      post_bind (post_true _) fun r _ => ?_
    exact tabs _ _ _ _
  · exact sr

/-! ## `unique` and `index` -/

theorem eval_query_astep_lists_key_places {c : eval.context.Ctx} (hc : ProgCap C c)
    (h : eval.heap.Heap) (i : Usize) :
    Post (eval.query.astep.lists.key_places c h i) fun r => Grew h C.keys r.2 ∧
      OnStop r.1 (Full (h.cells.val.length + C.keys)) ∧
      OnOk r.1 fun v => v.val.length ≤ C.keys := by
  unfold eval.query.astep.lists.key_places
  refine post_bind (eval_keyed_key_len hc h i) fun n hn => ?_
  unfold eval.query.astep.lists.key_places_loop
  refine post_loop (fun x => x.2.2.val ≤ n.val ∧ Grew h x.2.2.val x.1 ∧
    x.2.1.val.length = x.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, v, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.key_places_loop.body]
  lists_walk
  all_goals size_done

/-- What reading the keys adds: at most `k` cells and `k` places. -/
abbrev KeysAdd {T : Type} (h : eval.heap.Heap) (x : eval.query.astep.lists.KeyRun) (k : Nat)
    (r : core.result.Result T eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.lists.KeyRun) : Prop :=
  Grew h k r.2.1 ∧ OnStop r.1 (Full (h.cells.val.length + x.reads.val.length + 2 * k)) ∧
    r.2.2.reads.val.length ≤ x.reads.val.length + k

macro "keys_walk" : tactic => `(tactic| repeat' (post_step <;>
  (try dsimp only [uncurry] at *) <;>
  (try simp only [KeysAdd, onErr_ok, onErr_err, onStop_ok, onStop_err, onOk_ok, onOk_err,
    onSome_some, onSome_none, stopOf_stop, stopOf_need, vec_deref] at *) <;>
  (try casesm* _ ∧ _, Grew _ _ _)))

theorem eval_query_astep_lists_instance_keys_loop1 (v ks : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.lists.instance_keys_loop1 v ks 0#usize) fun r =>
      r.val.length ≤ v.val.length + ks.val.length := by
  unfold eval.query.astep.lists.instance_keys_loop1
  refine post_loop (fun x => x.2.val ≤ ks.val.length ∧
    x.1.val.length ≤ v.val.length + x.2.val) ⟨by simp, by simp⟩ ?_
  rintro ⟨w, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.instance_keys_loop1.body]
  size_auto

theorem eval_query_astep_lists_instance_keys {l : eval.query.astep.Look} (hc : ProgCap C l.ctx)
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (i : Usize)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.instance_keys h l i x) (KeysAdd h x C.keys) := by
  unfold eval.query.astep.lists.instance_keys
  keys_walk
  all_goals size_done

theorem eval_query_astep_lists_element_keys_loop0 {l : eval.query.astep.Look}
    (hc : ProgCap C l.ctx) (hl : RepsIn C cells l.reps) (h : eval.heap.Heap)
    (x : eval.query.astep.lists.KeyRun) (js : alloc.vec.Vec Usize) (b : Bool) :
    Post (eval.query.astep.lists.element_keys_loop0 h l.ctx.program l.ctx.annotations l.ctx.tables
      l.ctx.request l.reps x js b none 0#usize) fun r =>
        Grew h (js.val.length * C.keys) r.1 ∧
        r.2.1.reads.val.length ≤ x.reads.val.length + js.val.length * C.keys ∧
        OnSome r.2.2.2 fun e => StopOf e (Full (h.cells.val.length + x.reads.val.length +
          2 * (js.val.length * C.keys))) := by
  unfold eval.query.astep.lists.element_keys_loop0
  refine post_loop (fun x1 => x1.2.2.2.2.val ≤ js.val.length ∧
    Grew h (x1.2.2.2.2.val * C.keys) x1.1 ∧
    x1.2.1.reads.val.length ≤ x.reads.val.length + x1.2.2.2.2.val * C.keys ∧
    OnSome x1.2.2.2.1 fun e => StopOf e (Full (h.cells.val.length + x.reads.val.length +
      2 * (js.val.length * C.keys)))) ⟨by simp, (Grew.refl _).mono (by simp), by simp,
        show OnSome none _ from trivial⟩ ?_
  rintro ⟨h1, x1, b1, o, k⟩ ⟨a1, a2, a3, a4⟩
  have a5 : k.val < js.val.length → (k.val + 1) * C.keys ≤ js.val.length * C.keys :=
    fun h => Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at a5
  have a6 : k.val * C.keys ≤ js.val.length * C.keys := Nat.mul_le_mul_right _ a1
  have a7 : ∀ j : Usize, j.val = k.val + 1 → j.val * C.keys = k.val * C.keys + C.keys :=
    fun j h => by rw [h, Nat.succ_mul]
  simp only [eval.query.astep.lists.element_keys_loop0.body]
  keys_walk
  all_goals
    try have := a5 (by scalar_tac)
    try have := a7 _ (by assumption)
  all_goals size_done

theorem eval_query_astep_lists_element_keys_loop1 {l : eval.query.astep.Look}
    (hc : ProgCap C l.ctx) (hl : RepsIn C cells l.reps) (h : eval.heap.Heap)
    (x : eval.query.astep.lists.KeyRun) (js : alloc.vec.Vec Usize) (b : Bool) :
    Post (eval.query.astep.lists.element_keys_loop1 h l.ctx.program l.ctx.annotations l.ctx.tables
      l.ctx.request l.reps x js b none 0#usize) fun r =>
        Grew h (js.val.length * C.keys) r.1 ∧
        r.2.1.reads.val.length ≤ x.reads.val.length + js.val.length * C.keys ∧
        OnSome r.2.2.2 fun e => StopOf e (Full (h.cells.val.length + x.reads.val.length +
          2 * (js.val.length * C.keys))) :=
  eval_query_astep_lists_element_keys_loop0 hc hl h x js b

/-- What reading an element and its keys adds, for `i` instances with `k` keys each. -/
def elementKeys (i k : Nat) : Nat := 3 + (i + 1) * k

theorem eval_query_astep_lists_element_keys {l : eval.query.astep.Look} (hc : ProgCap C l.ctx)
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (v i : Usize)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.element_keys h l v i x) (KeysAdd h x (elementKeys C.insts C.keys)) := by
  have hm : ∀ js : alloc.vec.Vec Usize, js.val.length ≤ C.insts + 1 →
      js.val.length * C.keys + 3 ≤ elementKeys C.insts C.keys := fun js hj => by
    have := Nat.mul_le_mul_right C.keys hj
    unfold elementKeys
    omega
  have h3 : 3 ≤ elementKeys C.insts C.keys := Nat.le_add_right _ _
  have f1 := fun (js : alloc.vec.Vec Usize) (hj : js.val.length ≤ C.insts + 1) h x b =>
    post_and (eval_query_astep_lists_element_keys_loop0 (js := js) hc hl h x b) (post_iff.mpr fun _ _ => hm js hj)
  have f2 := fun (js : alloc.vec.Vec Usize) (hj : js.val.length ≤ C.insts + 1) h x b =>
    post_and (eval_query_astep_lists_element_keys_loop1 (js := js) hc hl h x b) (post_iff.mpr fun _ _ => hm js hj)
  generalize elementKeys C.insts C.keys = K at *
  have f3 := fun v => alloc_slice_Slice_to_vec core.clone.CloneUsize v fun _ => rfl
  unfold eval.query.astep.lists.element_keys
  keys_walk
  all_goals
    clear f1 f2 f3 hm hl hc
    try simp only [RepCap, RepIn, vec_new] at *
    first
      | (simp only [*, List.nil_append, List.length_singleton, List.length_nil]; omega)
      | size_done

theorem eval_query_astep_lists_keys_of_list {l : eval.query.astep.Look} (hc : ProgCap C l.ctx)
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (v : Usize)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.keys_of_list h l v x)
      (KeysAdd h x (listLen h.cells.val v.val * elementKeys C.insts C.keys)) := by
  unfold eval.query.astep.lists.keys_of_list
  refine post_bind (eval_query_astep_lists_length h v) fun n hn => ?_
  rw [← hn]
  clear hn
  have fe := fun h i x => eval_query_astep_lists_element_keys hc hl h v i x
  generalize elementKeys C.insts C.keys = K at *
  unfold eval.query.astep.lists.keys_of_list_loop
  refine post_loop (fun x1 => x1.2.2.val ≤ n.val ∧ Grew h (x1.2.2.val * K) x1.1 ∧
    x1.2.1.reads.val.length ≤ x.reads.val.length + x1.2.2.val * K)
    ⟨by simp, (Grew.refl _).mono (by simp), by simp⟩ ?_
  rintro ⟨h1, x1, k⟩ ⟨a1, a2, a3⟩
  have a5 : k.val < n.val → (k.val + 1) * K ≤ n.val * K := fun h => Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at a5
  have a6 : k.val * K ≤ n.val * K := Nat.mul_le_mul_right _ a1
  have a7 : ∀ j : Usize, j.val = k.val + 1 → j.val * K = k.val * K + K :=
    fun j h => by rw [h, Nat.succ_mul]
  simp only [eval.query.astep.lists.keys_of_list_loop.body]
  keys_walk
  all_goals
    try have := a5 (by scalar_tac)
    try have := a7 _ (by assumption)
  all_goals size_done

/-- The bound of the keys of one list of at most `n` elements. -/
theorem eval_query_astep_lists_keys_of_lists {l : eval.query.astep.Look} {n : Nat}
    (hc : ProgCap C l.ctx) (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (vs : Slice Usize)
    (h1 : vs.val.length ≤ 1) (hv : ListsIn n h.cells.val vs.val)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.keys_of_lists h l vs x)
      (KeysAdd h x (n * elementKeys C.insts C.keys)) := by
  have fs : ∀ v ∈ vs.val, _ := fun v hm => eval_query_astep_lists_keys_of_list hc hl h v x
  have fm : ∀ v ∈ vs.val, listLen h.cells.val v.val * elementKeys C.insts C.keys ≤
      n * elementKeys C.insts C.keys := fun v hm => Nat.mul_le_mul_right _ (hv v hm).2
  generalize elementKeys C.insts C.keys = K at *
  unfold eval.query.astep.lists.keys_of_lists eval.query.astep.lists.keys_of_lists_loop
  refine post_loop (fun y => (y.2.2.val = 0 ∧ y.1 = h ∧ y.2.1 = x) ∨
    (1 ≤ y.2.2.val ∧ Grew h (n * K) y.1 ∧
      y.2.1.reads.val.length ≤ x.reads.val.length + n * K)) (.inl ⟨rfl, rfl, rfl⟩) ?_
  rintro ⟨h2, x2, i⟩ (⟨a1, rfl, rfl⟩ | ⟨a1, a2, a3⟩)
  · simp only [eval.query.astep.lists.keys_of_lists_loop.body]
    keys_walk
    all_goals try exact List.mem_of_getElem? (by assumption)
    all_goals
      try have := fm _ (List.mem_of_getElem? (by assumption))
    all_goals first
      | (refine .inr ?_; size_done)
      | size_done
  · simp only [eval.query.astep.lists.keys_of_lists_loop.body]
    rw [ite_eq_right (by scalar_tac)]
    keys_walk
    size_done

theorem eval_query_astep_distinct (ps : Slice eval.outcome.Place) :
    Post (eval.query.astep.distinct ps) fun r => r.val.length ≤ ps.val.length := by
  unfold eval.query.astep.distinct
  refine post_bind (post_true _) fun t _ => ?_
  unfold eval.query.astep.distinct_loop
  refine post_loop (fun x => x.2.2.val ≤ ps.val.length ∧ x.1.val.length ≤ x.2.2.val)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, t, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.distinct_loop.body]
  size_auto

theorem eval_query_astep_lists_first_outcomes {l : eval.query.astep.Look}
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (ps : Slice eval.outcome.Place) :
    Post (eval.query.astep.lists.first_outcomes h l ps) fun r => Grew h (ps.val.length * 5) r.2 ∧
      OnStop r.1 (Full (h.cells.val.length + ps.val.length * 5)) ∧
      OnOk r.1 fun v => v.val.length = ps.val.length := by
  unfold eval.query.astep.lists.first_outcomes eval.query.astep.lists.first_outcomes_loop
  refine post_loop (fun x => x.2.2.val ≤ ps.val.length ∧ Grew h (x.2.2.val * 5) x.1 ∧
    x.2.1.val.length = x.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, v, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.first_outcomes_loop.body]
  lists_walk
  all_goals size_done

/-- The search of `unique` and `index`, when it runs. -/
def KeyedSearch (l : eval.query.astep.Look) (p : eval.outcome.Place) (x : Usize) (h : eval.heap.Heap)
    (more : alloc.vec.Vec eval.outcome.Place) (N : Nat) : Prop :=
  ∀ r b vs h1 x1 ds h2 es s, eval.query.astep.lists.rep_of l { p with expr := x } = .ok (.Ok r) →
    eval.query.table.Rep.is_top r = .ok b → eval.query.astep.lists.lists_of r = .ok vs →
    eval.query.astep.lists.keys_of_lists h l (alloc.vec.Vec.deref vs)
      ⟨alloc.vec.Vec.new eval.outcome.Place, b, true⟩ = .ok (.Ok (), h1, x1) →
    x1.reads.val.length ≤ Usize.max / 64 → x1.every = true → x1.any_top = false →
    eval.query.astep.distinct (alloc.vec.Vec.deref x1.reads) = .ok ds →
    eval.query.astep.lists.first_outcomes h1 l (alloc.vec.Vec.deref ds) = .ok (.Ok es, h2) →
    s.val = es.val →
    Post (eval.query.astep.search h2 l p .Pass s more)
      (SearchSize h2 es.val.length more.val.length N)

/-- The bound of `unique` and `index` over a list of at most `n` elements. -/
def keyedLen (n i c N : Nat) : Nat := 7 * (n * elementKeys i c) + 3 * N

theorem room_ok {n : Usize} (h : eval.query.table.step_room n = .ok (.Ok ())) :
    n.val ≤ Usize.max / 64 := by
  have key : Post (eval.query.table.step_room n) fun r => r = .Ok () → n.val ≤ Usize.max / 64 := by
    unfold eval.query.table.step_room eval.storage.step_room
    lists_walk
    · exact fun h => nomatch h
    · exact fun _ => by scalar_tac
  exact key.out h rfl

theorem eval_query_astep_lists_keyed {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1) (hc : ProgCap C l.ctx)
    (hl : RepsIn C h.cells.val l.reps) (hs : KeyedSearch l p x h more N) :
    Post (eval.query.astep.lists.keyed h l p x more)
      (RuleSize h more (keyedLen C.len C.insts C.keys N) N) := by
  have none : ∀ {h2 : eval.heap.Heap} a, Grew h (C.len * elementKeys C.insts C.keys) h2 →
      RuleSize h more (keyedLen C.len C.insts C.keys N) N (.Ok a, h2, more) := fun a hg =>
    ⟨hg.mono (by unfold keyedLen; omega), trivial, Nat.le_add_right _ _⟩
  have err : ∀ {h2 : eval.heap.Heap} {e K}, Grew h (6 * (C.len * elementKeys C.insts C.keys)) h2 →
      StopOf e (Full K) →
      K ≤ h.cells.val.length + 6 * (C.len * elementKeys C.insts C.keys) →
      RuleSize h more (keyedLen C.len C.insts C.keys N) N (.Err e, h2, more) := fun hg he hK =>
    ⟨hg.mono (by unfold keyedLen; omega), StopOf.mono he fun h => h.mono (by unfold keyedLen; omega),
      Nat.le_add_right _ _⟩
  unfold eval.query.astep.lists.keyed
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_rep_of hl { p with expr := x })) ?_
  rintro r ⟨e1, e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err (K := 0) ((Grew.refl _).mono (Nat.zero_le _))
      (StopOf.mono e3 False.elim) (Nat.zero_le _)))
  refine post_bind_eq fun b hb => ?_
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_lists_of (C := C) a e2)) fun vs hv => ?_
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_keys_of_lists (n := C.len) hc hl h
    (alloc.vec.Vec.deref vs) (by rw [vec_deref]; omega) (by rw [vec_deref]; exact hv.2.2) _)) ?_
  rintro ⟨r1, h2, x1⟩ ⟨f1, f2, f3, f4⟩
  dsimp only at f2 f3 f4
  simp only [vec_new, List.length_nil, Nat.add_zero, Nat.zero_add] at f3 f4
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err (f2.mono (by omega)) f3 (by omega)))
  refine post_bind (post_and (post_eq _) (eval_query_table_step_room _)) fun r2 hr => ?_
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · refine post_residual (post_ok.mpr (err (f2.mono (by omega)) hr.2 ?_))
    have : x1.reads.len.val = x1.reads.val.length := by simp
    omega
  dsimp only
  split
  swap
  · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
      post_ok.mpr (none _ f2)
  split
  · exact post_bind (post_true _) fun g _ => post_ok.mpr (none _ f2)
  refine post_bind (post_and (post_eq _) (eval_query_astep_distinct _)) fun ds hd => ?_
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_first_outcomes (C := C)
    (hl.mono f2.cells) h2 _)) ?_
  rintro ⟨r3, h3⟩ ⟨g1, g2, g3, g4⟩
  dsimp only at g2 g3 g4
  simp only [vec_deref] at g2 g3 g4 hd
  refine post_branch (fun es ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err ((f2.trans g2).mono (by omega)) g3
      (by have := f2.size; omega)))
  refine post_bind (hs _ _ _ _ _ _ _ _ _ e1 hb hv.1 f1 (room_ok hr.1) (by assumption)
    (by simpa using ‹¬ x1.any_top = true›) hd.1 g1 (vec_deref _)) ?_
  have g5 : es.val.length = ds.val.length := g4
  rintro ⟨r4, h4, m⟩ ⟨b1, b2, b3, b4⟩
  dsimp only at b1 b2 b3 b4
  have b5 := (f2.trans g2).trans b1
  have b6 := (f2.trans g2).size
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  · exact post_bind (post_true _) fun g _ => post_ok.mpr
      ⟨b5.mono (by unfold keyedLen; omega), trivial, b4⟩
  · exact post_residual (post_ok.mpr ⟨b5.mono (by unfold keyedLen; omega),
      StopOf.mono b2 fun h => h.mono (by unfold keyedLen; omega), b4⟩)

end Lemma.Size
