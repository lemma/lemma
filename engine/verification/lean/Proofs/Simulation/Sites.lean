module
public import Proofs.Simulation.Buffers

/-! The graph of the sites: the checked construction counts the rows before it fills them, and ends
next to the direct construction. -/

@[expose] public section

simulate Lemma.plan.scope.successor_rows_loop.body Lemma.plan.scope.successor_rows_loop
  Lemma.plan.scope.successor_rows

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link Lemma

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec Lemma.Link.RoomUnit query.graph

/-- A loop whose rounds keep the number of rows keeps it. -/
theorem loop_length {T : Type}
    {body : alloc.vec.Vec T × Usize → Result (ControlFlow (alloc.vec.Vec T × Usize) (alloc.vec.Vec T))}
    (round : ∀ v i flow, body (v,i) = ok flow → match flow with
      | .cont (w,_) | .done w => w.val.length = v.val.length)
    {v : alloc.vec.Vec T} {i : Usize} {w : alloc.vec.Vec T} (run : loop body (v,i) = ok w) :
    w.val.length = v.val.length := by
  obtain ⟨n,rounds⟩ := rounds_of_loop _ _ run
  clear run
  suffices ∀ s, Rounds body w n s → w.val.length = s.1.val.length from this _ rounds
  clear rounds
  induction n with
  | zero => rintro ⟨v,i⟩ (last | _); exact round v i _ last
  | succ n ih =>
    rintro ⟨v,i⟩ (_ | ⟨step,rest⟩)
    exact (ih _ rest).trans (round v i _ step)

/-- One more edge in a row keeps the number of rows. -/
theorem push_length {rows out : EdgeTable} {d : Usize} {edge : heap.Seg × Usize}
    (run : (do
      let (v,back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) rows d
      let w ← v.push edge
      ok (back w)) = ok out) : out.val.length = rows.val.length := by
  obtain ⟨⟨v,back⟩,atRow,rest⟩ := (bind_eq_ok ..).mp run
  obtain ⟨w,_,last⟩ := (bind_eq_ok ..).mp rest
  have get : rows.val[d.val]? = some v := by
    rw [alloc.vec.Vec.index_mut_slice_index] at atRow
    simp only [alloc.vec.Vec.index_mut_usize] at atRow
    obtain ⟨x,read,eq⟩ := (bind_eq_ok ..).mp atRow
    cases ok_injective eq
    exact (vec_index_usize_eq_ok_iff ..).mp read
  rw [vec_index_mut_ok get] at atRow
  cases ok_injective atRow
  cases ok_injective last
  simp

theorem fill_length (ctx : context.Ctx) {rows out : EdgeTable}
    (run : fill_site_edges ctx rows = ok out) : out.val.length = rows.val.length := by
  unfold fill_site_edges fill_site_edges_loop0 fill_site_edges_loop1 at run
  obtain ⟨mid,first,second⟩ := (bind_eq_ok ..).mp run
  refine (loop_length ?_ second).trans (loop_length ?_ first)
  · intro v i flow step
    simp only [fill_site_edges_loop1.body] at step
    split at step
    · obtain ⟨w,inner,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      cases ok_injective step
      unfold fill_site_edges_loop1_loop0 at inner
      refine loop_length ?_ inner
      intro v i flow step
      simp only [fill_site_edges_loop1_loop0.body] at step
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      split at step
      · obtain ⟨o,_,step⟩ := (bind_eq_ok ..).mp step
        obtain ⟨w,add,step⟩ := (bind_eq_ok ..).mp step
        obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
        cases ok_injective step
        cases o with
        | none => cases ok_injective add; rfl
        | some => exact push_length add
      · cases ok_injective step; rfl
    · cases ok_injective step; rfl
  · intro v i flow step
    simp only [fill_site_edges_loop0.body] at step
    split at step
    · obtain ⟨key,_,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨w,add,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      cases ok_injective step
      rcases hkey : key.key with ⟨kd,kn,kc⟩
      simp only [hkey] at add
      split at add
      · obtain ⟨o,_,add⟩ := (bind_eq_ok ..).mp add
        cases o with
        | none => cases ok_injective add; rfl
        | some => exact push_length add
      · cases ok_injective add; rfl
    · cases ok_injective step; rfl

theorem edges_length (ctx : context.Ctx) {edges : EdgeTable} (run : site_edges ctx = ok edges) :
    edges.val.length = ctx.program.definitions.val.length := by
  simp only [site_edges] at run
  obtain ⟨blank,made,fill⟩ := (bind_eq_ok ..).mp run
  obtain ⟨_,built,length,_⟩ := spec_imp_exists (site_edges_loop0_spec
    ctx.program.definitions.len (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp))
  cases ok_injective (made.symm.trans built)
  rw [fill_length ctx fill,length]
  simp

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

/-- An empty vector with room, of which the direct run makes one without. -/
theorem fresh_ends {T : Type} [Grows host m live T] (paid : Passed m prior)
    (here : live state prior) (count : Usize) :
    Sim m live prior (plan.premises.TableBuffer.Blanket.fresh T host state count)
      (ok ((core.result.Result.Ok (alloc.vec.Vec.new T) :
        core.result.Result (alloc.vec.Vec T) storage.Stop),())) :=
  Lemma.Simulation.T.plan.premises.TableBuffer.fresh paid here count

theorem site_rows_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    {edges : EdgeTable} (run : site_edges ctx = ok edges) :
    ∃ counts : SiteCounts, Sim m live prior (try_site_rows host ctx state)
      (ok ((core.result.Result.Ok (edges,counts) : core.result.Result _ storage.Stop),())) := by
  obtain ⟨zero,counts,blank,clear,count,_,rows,fill⟩ :=
    counted_sites ctx edges run (edges_length ctx run)
  refine ⟨counts,?_⟩
  unfold try_site_rows
  refine Sim.known (fresh_ends paid here _) (fun history a paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok,clear,count]
  refine Sim.known (fresh_ends paid here _) (fun history a paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  have made := T.plan.scope.successor_rows (T := heap.Seg × Usize) (storage := host) paid
    counts.deref (alloc.vec.Vec.new _) here
  rw [show plan.scope.successor_rows (directTables (T := SiteEdgeData)) counts.deref
    (alloc.vec.Vec.new _) () = ok (.Ok blank,()) from rows] at made
  refine Sim.known made (fun history a paid same => ?_) (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok,fill]
  returned

theorem sites_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    {edges : EdgeTable} {sites : alloc.vec.Vec Bool} (run : site_edges ctx = ok edges)
    (marks : site_definitions ctx edges.deref = ok sites) :
    Sim m live prior (try_sites host ctx state)
      (ok ((core.result.Result.Ok (edges,sites) : core.result.Result _ storage.Stop),())) := by
  obtain ⟨counts,rows⟩ := site_rows_ends (host := host) paid here ctx run
  obtain ⟨queue,clear,eqQueue⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize counts 0#usize 0#usize (by rfl))
  have empty : queue = alloc.vec.Vec.new Usize := by
    apply alloc.vec.Vec.ext
    apply List.eq_nil_of_length_eq_zero
    simp [eqQueue,List.resize_length]
  subst empty
  unfold try_sites
  refine Sim.known rows (fun history a paid same => ?_) (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok,plan.scope.reset,clear]
  refine Sim.known (fresh_ends paid here _) (fun history a paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  unfold site_definitions at marks
  simp only [uncurry,branch_ok,bind_ok,marks]
  returned

theorem adjacency_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx) :
    Sim m live prior (SiteEdges.Blanket.adjacency host state ctx)
      (Std.bind (site_edges ctx) fun v =>
        ok ((core.result.Result.Ok v : core.result.Result EdgeTable storage.Stop),())) := by
  intro d run
  obtain ⟨edges,built,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨counts,rows⟩ := site_rows_ends (host := host) paid here ctx built
  suffices ends : Sim m live prior (SiteEdges.Blanket.adjacency host state ctx)
    (ok ((core.result.Result.Ok edges : core.result.Result EdgeTable storage.Stop),())) from
      ends d last
  unfold SiteEdges.Blanket.adjacency
  refine Sim.known rows (fun history a paid same => ?_) (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  returned

theorem candidates_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (d l : Usize) :
    Sim m live prior (UnitBuffer.Blanket.candidates host state ctx d l)
      (Std.bind (unit_candidates ctx d l) fun v =>
        ok ((core.result.Result.Ok v : core.result.Result _ storage.Stop),())) := by
  unfold UnitBuffer.Blanket.candidates unit_candidates
  refine Sim.assoc (Sim.pure fun rank _ => ?_)
  intro r run
  obtain ⟨units,run,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨edges,built,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨sites,marks,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨c,u⟩,scan,run⟩ := (bind_eq_ok ..).mp run
  have value : c = .Ok units := by
    cases c with
    | Ok => exact congrArg _ (ok_injective run)
    | Err => simp at run
  subst value
  refine (Sim.known (γ := core.result.Result _ storage.Stop × M)
    (sites_ends (host := host) paid here ctx built marks) (fun history a paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped) :
      Sim m live prior _ (scan_units plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot (Usize × Usize × Usize)) ctx rank
        sites.deref ())) r (scan.trans last)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  exact Lemma.Simulation.T.eval.query.graph.scan_units (storage := host) paid ctx rank _ here

theorem unit_sites_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx) :
    Sim m live prior (UnitSites.Blanket.unit_sites host state ctx)
      (Std.bind (site_edges ctx) fun v =>
        Std.bind (alloc.vec.from_elem core.clone.CloneBool false ctx.program.definitions.len) fun w =>
          ok ((core.result.Result.Ok (v,w) : core.result.Result _ storage.Stop),())) := by
  intro d run
  obtain ⟨edges,built,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨counts,rows⟩ := site_rows_ends (host := host) paid here ctx built
  obtain ⟨targets,zero,last⟩ := (bind_eq_ok ..).mp run
  have same := alloc.vec.from_elem_spec core.clone.CloneBool false
    ctx.program.definitions.len (by rfl)
  rw [zero,spec_ok] at same
  obtain ⟨flags,fill,hf⟩ := spec_imp_exists (mark_empty ctx.program.definitions.len
    (alloc.vec.Vec.new Bool) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]))
  have eq : flags = targets := by apply alloc.vec.Vec.ext; exact hf.trans same.1.symm
  subst eq
  have filled : UnitSites.Blanket.unit_sites_loop ctx.program.definitions.len
    (alloc.vec.Vec.new Bool) = ok flags := fill
  suffices ends : Sim m live prior (UnitSites.Blanket.unit_sites host state ctx)
    (ok ((core.result.Result.Ok (edges,flags) : core.result.Result _ storage.Stop),())) from
      ends d last
  unfold UnitSites.Blanket.unit_sites
  refine Sim.known rows (fun history a paid same => ?_) (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  refine Sim.known (fresh_ends paid here _) (fun history a paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok,filled]
  returned

end Lemma.Simulation

open Lemma.Simulation

simulate Lemma.eval.query.graph.SiteEdges.adjacency by
  intros; exact adjacency_ends (by assumption) (by assumption) _
simulate Lemma.eval.query.graph.UnitBuffer.candidates by
  intros; exact candidates_ends (by assumption) (by assumption) _ _ _
simulate Lemma.eval.query.graph.UnitSites.unit_sites by
  intros; exact unit_sites_ends (by assumption) (by assumption) _
simulate Lemma.eval.query.astep.SearchStep.resume by
  intros
  exact resume_ends (Classical.choice Hosted.machine) (by assumption) (by assumption) _ _ _ _ _
simulate Lemma.eval.stacks.VisitBuffer.visit by
  intros
  exact visit_ends (Classical.choice Hosted.machine) (by assumption) (by assumption) _ _ _ _ _ _
