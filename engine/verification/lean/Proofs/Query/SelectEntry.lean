module
public import Proofs.Query.RustWorldNew
public import Proofs.Query.SelectLoop
public import Proofs.Query.MustSpec
public import Proofs.Query.EmptyRequest

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.CloseLoop

open Lemma.Link Lemma.Ir Lemma.Link.QueryTable Lemma.Link.HeapSpec
  Lemma.Link.CloseCalls Lemma.Link.QueryTop Lemma.Link.MustLoop
open Lemma.Link.WorldId (from_err)

variable {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {π : Place} {id : Usize}
  {vals : List eval.request.ReqVal} {M : eval.query.machine.Machine}

/-- The pending machine is ready for ordinary traversal from all selected
places that may still have a missing input. -/
def Ready (nodes : List ir.program.Node) (c : Ctx) (π : Place)
    (vals : List eval.request.ReqVal) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place)
    (r : core.result.Result Unit eval.storage.Stop × eval.query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  match r.1 with
  | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2 ps' ∧
      ∃ xs, MInv c (Seeds c π) .Pending vals r.2.2.2 ps' r.2.2.1.ways xs [] [] [] [] r.2.1 ∧
      ∀ σ, Seeds c π σ → MayBePresent (c.widening c.ann) σ → InC xs ps' σ
  | .Err s => s = .Index

theorem select_ordinary {heap1 : eval.heap.Heap}
    (step : WStep nodes c W heap ps W heap1 ps)
    (init : MInv c (Seeds c π) .Pending vals heap1 ps W.ways [] [] [] [] [] M)
    (empty : M.work.val = []) (hi : ps[id.val]? = some π)
    (pending : MayBePresent (c.widening c.ann) π)
    (can : CanValue (bare c) c.ann π) (plain : ¬ OneChoice π) :
    (do
      let (_, is) ← eval.query.table.IdSet.insert M.out.places id
      let v ← alloc.vec.Vec.push M.work id
      ok (core.result.Result.Ok (), { M with out := { M.out with places := is }, work := v }, W, heap1))
      ⦃ Ready nodes c π vals W heap ps ⦄ := by
  have big : Usize.max ≥ 2 ^ 31 := by scalar_tac
  refine spec_bind (idSet_insert_spec init.places id (by simp; omega)) ?_
  rintro ⟨added, is⟩ ⟨-, his⟩
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at his
  simp only [uncurry]
  refine spec_bind (alloc.vec.Vec.push_spec M.work id (by rw [empty]; simp; omega)) ?_
  intro v hv
  rw [spec_ok]
  rw [empty, List.nil_append] at hv
  have seed : Seeds c π π := ⟨pending, can, .inl ⟨plain,rfl⟩⟩
  refine ⟨ps, step, [id.val], ?_, ?_⟩
  · refine ⟨init.closure, his, ?_, ?_, by simp [hv], by simp [hv], ?_, ?_,
      init.givensNd, init.followed, init.folLt, by simp⟩
    · simpa using (List.getElem?_eq_some_iff.mp hi).1
    · intro i mem ρ hρ
      obtain rfl := List.mem_singleton.mp mem
      rw [hi] at hρ
      cases hρ
      exact ⟨π, seed, Pending.here pending⟩
    · simp [hv]
    · intro g hg
      exact (List.not_mem_nil (init.givens g hg).1).elim
  · rw [Seeds.ordinary pending can plain]
    rintro _ rfl _
    exact ⟨_, by simp, hi⟩

def choiceNode : ir.program.Node → Prop
  | .Choose _ bs _ => bs.val.length = 1
  | _ => False

theorem choice_shape {i : Nat} (hp : ExprRep nodes i π.expr) :
    ∃ n, nodes[i]? = some n ∧ (OneChoice π ↔ choiceNode n) := by
  obtain ⟨Φ,x⟩ := π
  change ExprRep nodes i x at hp
  cases hp with
  | @choose _ d bs t x bl ty h hd hb ht =>
    refine ⟨_, h, ?_⟩
    rw [choiceNode, Lemma.Link.s1_branches_length hb]
    simp [OneChoice, List.length_eq_one_iff]
  | _ => refine ⟨_, by assumption, ?_⟩; simp [OneChoice, choiceNode]

variable {es : List Entry} {e : Entry} (hS : Setup c c.ann) (hT : TotalLaw c es)
  (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)

include hS hT he hrep hδ

theorem select_choice {heap1 : eval.heap.Heap}
    {accepting : eval.query.world.World} {sets : eval.query.machine.Musts} {root : Usize}
    (step : WStep nodes c W heap ps W heap1 ps)
    (init : MInv c (Seeds c e.place) .Pending vals heap1 ps W.ways [] [] [] [] [] M)
    (hi : ps[id.val]? = some e.place) (done : WorldEnsure.Done W ps e.place)
    (pending : MayBePresent (c.widening c.ann) e.place)
    (can : CanValue (bare c) c.ann e.place)
    (solution : Solution heap false nodes (bare c) c.rowDepth e.place accepting heap1 (sets,root))
    (choice : OneChoice e.place) :
    (do
      let reads ← eval.query.world.World.reads_of W id
      eval.query.machine.Machine.select_loop M W heap1 accepting sets reads 0#usize)
      ⦃ Ready nodes c e.place vals W heap ps ⦄ := by
  refine spec_bind (choice_reads step.rep hi done choice) ?_
  rintro reads ⟨rs,hrs,hlt,hok⟩
  refine spec_mono (select_loop_spec hS hT he hrep hδ step.rep step.wf init hrs hlt hok
    choice pending can solution) ?_
  rintro ⟨r,M1,W1,heap2⟩ hr
  cases r with
  | Err s => exact hr
  | Ok _ =>
    obtain ⟨ps1,hst,xs,hI,vis⟩ := hr
    refine ⟨ps1,step.trans hst,xs,hI,?_⟩
    rintro σ ⟨_,_,⟨n,_⟩ | ⟨_,read,v⟩⟩ pres
    · exact absurd choice n
    · obtain ⟨j,hj,h⟩ := (hok σ).mp read
      exact vis j h σ hj v pres

/-- The selected branch could be traversed only after a finite accepting solution. -/
def Solved (nodes : List ir.program.Node) (c : Ctx) (π : Place) : Prop :=
  ∃ origin A heap result, Solution origin false nodes (bare c) c.rowDepth π A heap result

theorem select_spec (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    (init : MInv c (Seeds c e.place) .Pending vals heap ps W.ways [] [] [] [] [] M)
    (empty : M.work.val = []) (hi : ps[id.val]? = some e.place)
    (done : WorldEnsure.Done W ps e.place) (pending : MayBePresent (c.widening c.ann) e.place) :
    eval.query.machine.Machine.select M W heap id ⦃ out =>
      Ready nodes c e.place vals W heap ps out ∧
        ∀ x, out.1 = .Ok x → Solved nodes c e.place ⦄ := by
  unfold eval.query.machine.Machine.select
  refine spec_bind (QueryGraph.place_of_table hW.table hi) ?_
  intro entry hp
  rw [request_new_eq, bind_ok, eval.accepting, bind_ok]
  have hcw : CtxRep (mustCtx W.ctx) heap (worldOf c .Accepting).ctx :=
    ⟨hW.ctx.1, hW.ctx.2.1, emptyRequest_rep heap⟩
  have hw := hW.wfCtx
  have hwfm : WfCtx (mustCtx W.ctx) heap :=
    ⟨hw.1, hw.2.1, hw.2.2.1, emptyRequest_wf heap, hw.2.2.2.2⟩
  refine spec_bind (QueryContract.world_new_proof (heap := heap) (c := c) .Accepting hcw hwfm hW.small
    (fun _ => by simp [emptyRequest, alloc.vec.Vec.new])) ?_
  rintro A ⟨-,hk,hA⟩
  change WorldRep W.ctx.program.exprs.nodes.val c (worldOf c .Accepting) A heap [] at hA
  rw [hW.nodesEq] at hA
  refine spec_bind (viability_entry_spec hS hT he hrep hδ hA hk hwf hp) ?_
  rintro ⟨r,A1,heap1⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact ⟨hr,by simp⟩
  | Ok result =>
    obtain ⟨sets, root⟩ := result
    change Solution heap false nodes (bare c) c.rowDepth e.place A1 heap1 (sets,root) at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ext,wf1,small⟩ := hr.heap_extension
    refine spec_mono (P₀ := Ready nodes c e.place vals W heap ps) ?_ ?_
    rotate_left
    ·
      intro out ready
      exact ⟨ready, fun _ _ => ⟨_,_,_,_,hr⟩⟩
    have step : WStep nodes c W heap ps W heap1 ps :=
      ⟨ext, wf1, rfl, rfl, List.prefix_refl _, List.prefix_refl _, WorldMono.worldRep_mono hW ext wf1 small⟩
    have init1 := init.mono hW step
    refine spec_bind hr.entry_viable ?_
    intro b hb
    cases b with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true), spec_ok]
      exact ⟨ps, step, [], init1, fun σ s => absurd (hb.mpr s.2.1) (by decide)⟩
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨n,hn,iff⟩ := choice_shape (π := e.place) hp.2
      have idx : W.ctx.program.exprs.nodes.val[entry.expr.val]? = some n := by
        rw [hW.nodesEq]
        exact hn
      rw [vec_index_ok idx, bind_ok]
      have ordinary := select_ordinary step init1 empty hi pending (hb.mp rfl)
      have special := select_choice hS hT he hrep hδ step init1 hi done pending (hb.mp rfl) hr
      cases n with
      | Choose d bs ty =>
        by_cases one : alloc.vec.Vec.len bs = 1#usize
        · simp only [one, ↓reduceIte]
          apply special
          apply iff.mpr
          simp only [choiceNode]
          scalar_tac
        · simp only [ite_eq_right one]
          apply ordinary
          intro h
          have eq := iff.mp h
          rw [choiceNode] at eq
          apply one
          scalar_tac
      | _ => exact ordinary (fun yes => iff.mp yes)

open Lemma.Link.TableSpec

theorem viable_pending_with_solution {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {entry : eval.outcome.Place}
    (hp : PlaceRep nodes heap entry e.place) :
    eval.query.machine.viable_pending W heap entry ⦃ r => match r.1 with
      | .Ok cl => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          ClosedOver c vals r.2.2 ps' .Pending (Visited c e.place) cl ∧
          (MayBePresent (c.widening c.ann) e.place → Solved nodes c e.place)
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.viable_pending
  simp only [eval.query.machine.Machine.new, Std.bind_assoc, bind_ok]
  refine spec_bind idSet_new_spec ?_
  intro is his
  refine spec_bind TableSpec.new_spec ?_
  rintro kt ⟨hkt, hwkt⟩
  refine spec_bind (id_spec hW hp) ?_
  rintro ⟨r, W1⟩ ⟨hc1, hk1, hw1, ps1, hpre, hW1, hr⟩
  simp only [uncurry]
  have hst1 : WStep nodes c W heap ps W1 heap ps1 :=
    ⟨heapExtends_refl _, hwf, hc1, hk1, hpre, by rw [hw1], hW1⟩
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hI0 : MInv c (Seeds c e.place) .Pending vals heap ps1 W1.ways [] [] [] [] []
        { out := { closure := .Pending
                   givens := (alloc.vec.Vec.new eval.query.machine.GivenAt)
                   places := is }
          followed := kt
          work := (alloc.vec.Vec.new Usize) } := by
      refine ⟨rfl, his, by simp, by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        ⟨hwkt, List.nodup_nil, fun a b d => ?_⟩, by simp, by simp⟩
      simp [keyGet, hkt]
    refine spec_bind (follows_spec hS hT he hrep hδ hW1 hwf hI0.closure hr Reaches.here) ?_
    rintro ⟨r2, W2, heap1⟩ hr2
    simp only [uncurry]
    cases r2 with
    | Err s =>
      simp only [bind_ok, from_err, spec_ok]
      exact hr2
    | Ok b =>
      simp only [bind_ok]
      obtain ⟨ps2, hst2, hd, hb⟩ := hr2
      have hI2 := hI0.mono hW1 hst2
      have step := hst1.trans hst2
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨ps2, step, hI2.closed rfl (fun σ s => absurd (hb.mpr s.1) (by decide)), fun h => absurd (hb.mpr h) (by decide)⟩
      | true =>
        simp only [↓reduceIte]
        refine spec_bind (select_spec hS hT he hrep hδ hst2.rep hst2.wf hI2 rfl
          (QueryWays.pre_get hst2.places hr) (hd rfl) (hb.mp rfl)) ?_
        rintro ⟨r3,m3,W3,heap2⟩ ⟨hr3,solved⟩
        simp only [uncurry]
        cases r3 with
        | Err s =>
          simp only [bind_ok, from_err, spec_ok]
          exact hr3
        | Ok _ =>
          simp only [bind_ok]
          obtain ⟨ps3,hst3,xs3,hI3,hent⟩ := hr3
          have step3 := step.trans hst3
          have hvals3 : W3.ctx.request.values.val = vals := by rw [step3.ctx, hvals]
          refine spec_bind (close_loop_spec hS hT he hrep hδ (roots := Seeds c e.place)
            (fun _ seed => seed.reaches) hst3.rep (step3.kind.trans hkind) hst3.wf hvals3 hI3 hent) ?_
          rintro ⟨r4,m4,W4,heap3⟩ hr4
          simp only [uncurry]
          cases r4 with
          | Err s =>
            simp only [bind_ok, from_err, spec_ok]
            exact hr4
          | Ok _ =>
            simp only [bind_ok, spec_ok]
            obtain ⟨ps4,hst4,hcl⟩ := hr4
            exact ⟨ps4,step3.trans hst4,hcl,fun _ => solved _ rfl⟩

theorem viable_pending_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {entry : eval.outcome.Place}
    (hp : PlaceRep nodes heap entry e.place) :
    eval.query.machine.viable_pending W heap entry ⦃ r => match r.1 with
      | .Ok cl => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          ClosedOver c vals r.2.2 ps' .Pending (Visited c e.place) cl
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (viable_pending_with_solution hS hT he hrep hδ hW hkind hwf hvals hp) ?_
  rintro ⟨r,W1,heap1⟩ post
  cases r with
  | Err _ => exact post
  | Ok _ =>
    obtain ⟨ps',step,closed,-⟩ := post
    exact ⟨ps',step,closed⟩

end Lemma.Link.CloseLoop
