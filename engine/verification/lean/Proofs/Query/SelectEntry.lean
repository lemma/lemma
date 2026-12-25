module
public import Proofs.Query.PendingSolution
public import Proofs.Query.ClosureProjection
public import Proofs.Query.RustWorldNew
public import Proofs.Query.SelectLoop
public import Proofs.Query.RequiredSpec
public import Proofs.Query.EmptyRequest

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.CloseLoop
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.QueryTable Lemma.Link.HeapSpec
  Lemma.Link.CloseCalls Lemma.Link.QueryTop Lemma.Link.RequiredLoop
open Lemma.Link.WorldId (from_err)

variable {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {π : Place} {id : Usize}
  {vals : List eval.request.ReqVal} {M : eval.query.machine.Machine}

abbrev selectionResult (r : core.result.Result eval.query.machine.Requireds eval.storage.Stop × eval.query.machine.Machine ×
    eval.query.world.World × eval.heap.Heap × Unit) := (r.1,r.2.1,r.2.2.1,r.2.2.2.1)

/-- The pending machine is ready for ordinary traversal from all selected
places that may still have a missing input. -/
def Ready (sets : eval.query.machine.Requireds) (nodes : List ir.program.Node) (c : Ctx) (π : Place)
    (vals : List eval.request.ReqVal) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place)
    (r : core.result.Result eval.query.machine.Requireds eval.storage.Stop × eval.query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  match r.1 with
  | .Ok result => result = sets ∧ ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2 ps' ∧
      ∃ xs, MInv c (Seeds c π) .Pending vals r.2.2.2 ps' r.2.2.1.ways xs [] [] [] [] r.2.1 ∧
      ∀ σ, Seeds c π σ → MayBePresent (c.widening c.ann) σ → InC xs ps' σ
  | .Err s => s = .Index

theorem select_ordinary (sets : eval.query.machine.Requireds) {heap1 : eval.heap.Heap}
    (step : WStep nodes c W heap ps W heap1 ps)
    (init : MInv c (Seeds c π) .Pending vals heap1 ps W.ways [] [] [] [] [] M)
    (empty : M.work.val = []) (hi : ps[id.val]? = some π)
    (pending : MayBePresent (c.widening c.ann) π)
    (can : WideCan c c.ann π) (plain : ¬ OneChoice π) :
    seedSelection Lemma_irEvalQueryMachineRequiredBuffer M W heap1 id () sets ⦃ r =>
      Ready sets nodes c π vals W heap ps (selectionResult r) ⦄ := by
  unfold seedSelection
  erw [direct_insert_id, Std.bind_assoc]
  have big : Usize.max ≥ 2 ^ 31 := by scalar_tac
  refine spec_bind (idSet_insert_spec init.places id (by simp; omega)) ?_
  rintro ⟨added, is⟩ ⟨-, his⟩
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at his
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanTypingSlot.store,Std.bind_assoc]
  refine spec_bind (alloc.vec.Vec.push_spec M.work id (by rw [empty]; simp; omega)) ?_
  intro v hv
  simp only [spec_ok]
  rw [empty, List.nil_append] at hv
  have seed : Seeds c π π := ⟨pending, can, .inl ⟨plain,rfl⟩⟩
  refine ⟨rfl, ps, step, [id.val], ?_, ?_⟩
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
    {origin : SolveStart} {sets : eval.query.machine.Requireds} {root : Usize}
    (step : WStep nodes c W heap ps W heap1 ps)
    (init : MInv c (Seeds c e.place) .Pending vals heap1 ps W.ways [] [] [] [] [] M)
    (hi : ps[id.val]? = some e.place) (done : WorldEnsure.Done W ps e.place)
    (pending : MayBePresent (c.widening c.ann) e.place)
    (can : WideCan c c.ann e.place)
    (solution : Solution origin false nodes c none e.place W heap1 (sets,root))
    (choice : OneChoice e.place) :
    choiceSelection Lemma_irEvalQueryMachineRequiredBuffer M W heap1 id () sets ⦃ r =>
      Ready sets nodes c e.place vals W heap ps (selectionResult r) ⦄ := by
  obtain ⟨reads,run,rs,hrs,hlt,hok⟩ := spec_imp_exists (choice_reads step.rep hi done choice)
  have direct := direct_copy_result (call := W.try_reads_of QueryTable.directIds id ()) run
  unfold choiceSelection
  erw [direct,bind_ok]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_mono (select_loop_spec hS hT he hrep hδ step.rep step.wf init hrs hlt hok
    choice pending can solution) ?_
  rintro ⟨r,M1,W1,heap2,⟨⟩⟩ hr
  cases r with
  | Err s => exact hr
  | Ok _ =>
    obtain ⟨eq,ps1,hst,xs,hI,vis⟩ := hr
    refine ⟨eq,ps1,step.trans hst,xs,hI,?_⟩
    rintro σ ⟨_,_,⟨n,_⟩ | ⟨_,read,v⟩⟩ pres
    · exact absurd choice n
    · obtain ⟨j,hj,h⟩ := (hok σ).mp read
      exact vis j h σ hj v pres

/-- The selected branch could be traversed only after a finite widening solution. -/
def Solved (nodes : List ir.program.Node) (c : Ctx) (π : Place) : Prop :=
  ∃ origin A heap result, Solution origin false nodes c none π A heap result

omit hS hT he hrep hδ in
theorem Retained.solved {sets : Option eval.query.machine.Requireds} (result : Retained nodes c π W heap ps sets)
    (present : MayBePresent (c.widening c.ann) π) : Solved nodes c π := by
  cases sets with
  | none => exact (result present).elim
  | some ms =>
    obtain ⟨_,origin,W₀,h₀,_,id,sol,_⟩ := result
    exact ⟨origin,W₀,h₀,(ms,id),sol⟩

theorem select_spec (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    (init : MInv c (Seeds c e.place) .Pending vals heap ps W.ways [] [] [] [] [] M)
    (empty : M.work.val = []) (hi : ps[id.val]? = some e.place)
    (done : WorldEnsure.Done W ps e.place) (pending : MayBePresent (c.widening c.ann) e.place) :
    eval.query.machine.Machine.try_select Lemma_irEvalQueryMachineRequiredBuffer M W heap id () ⦃ out => match out.1 with
      | .Err s => s = .Index
      | .Ok ms => ∃ qs, WStep nodes c W heap ps out.2.2.1 out.2.2.2.1 qs ∧
          Saved nodes c e.place out.2.2.1 out.2.2.2.1 qs ms ∧
          ∃ xs, MInv c (Seeds c e.place) .Pending vals out.2.2.2.1 qs out.2.2.1.ways
            xs [] [] [] [] out.2.1 ∧
            ∀ σ, Seeds c e.place σ → MayBePresent (c.widening c.ann) σ → InC xs qs σ ⦄ := by
  rw [selection_eq]
  refine spec_bind (QueryGraph.place_of_table hW.table hi) ?_
  intro entry hp
  obtain ⟨⟨r,A1,heap1,⟨⟩⟩,run,hr⟩ :=
    spec_imp_exists (viability_entry_spec hS hT he hrep hδ hW hwf hp)
  simp only [run,bind_ok,uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok result =>
    obtain ⟨sets, root⟩ := result
    change Solution ⟨W,heap,ps⟩ false nodes c none e.place A1 heap1 (sets,root) at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨Z,S0,S,ps1,I,hi0,hc⟩ := hr
    dsimp only at I hi0 hc
    have sol : Solution ⟨W,heap,ps⟩ false nodes c none e.place A1 heap1 (sets,root) :=
      ⟨Z,S0,S,ps1,I,hi0,hc⟩
    have ext := I.rnd.extendsWorld
    obtain ⟨w, stage, cut, rep, _, _⟩ := I.rnd.st.world.ex
    have eq := stage.wide (fun h => by cases cut.mp h)
    subst w
    have step : WStep nodes c W heap ps A1 heap1 ps1 :=
      ⟨ext.heap, ext.wf, ext.ctx, ext.kind, ext.places, ext.ways, rep⟩
    have init1 := init.mono hW step
    have hi1 := QueryWays.pre_get ext.places hi
    have done1 : WorldEnsure.Done A1 ps1 e.place := by
      obtain ⟨j,loc,fin⟩ := done
      exact ⟨j,QueryWays.pre_get ext.places loc,ext.finished j fin⟩
    have here := WStep.refl ext.wf step.rep
    refine spec_mono (P₀ := fun r => Ready sets nodes c e.place vals A1 heap1 ps1 (selectionResult r)) ?_ ?_
    rotate_left
    · rintro ⟨r,m,w2,h2,⟨⟩⟩ ready
      cases r with
      | Err _ => exact ready
      | Ok _ =>
        obtain ⟨rfl,ps2,next,rest⟩ := ready
        exact ⟨ps2,step.trans next,⟨_,_,_,_,_,sol,step.rep.table,next,entry,hp,run⟩,rest⟩
    refine spec_bind sol.entry_viable ?_
    intro b hb
    cases b with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true), spec_ok]
      exact ⟨rfl, ps1, here, [], init1, fun σ s => absurd (hb.mpr s.2.1) (by decide)⟩
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨n,hn,iff⟩ := choice_shape (π := e.place) hp.2
      have idx : W.ctx.program.exprs.nodes.val[entry.expr.val]? = some n := by
        rw [hW.nodesEq]
        exact hn
      rw [vec_index_ok idx, bind_ok]
      have ordinary := select_ordinary sets here init1 empty hi1 pending (hb.mp rfl)
      have special := select_choice hS hT he hrep hδ here init1 hi1 done1 pending (hb.mp rfl) sol
      split
      · exact special (iff.mpr (by assumption))
      · exact ordinary (fun yes => by exact absurd (iff.mp yes) (by assumption))

open Lemma.Link.TableSpec

theorem viable_pending_with_solution {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {entry : eval.outcome.Place}
    (hp : PlaceRep nodes heap entry e.place) :
    eval.query.machine.viable_pending W heap entry ⦃ r => match r.1 with
      | .Ok result => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          ClosedOver c vals r.2.2 ps' .Pending (Visited c e.place) result.1 ∧
          Retained nodes c e.place r.2.1 r.2.2 ps' result.2
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.viable_pending eval.query.machine.try_viable_pending
  simp only [eval.query.machine.Machine.try_new, WorldStorage.try_id_eq, WorldStorage.direct_follows,
    Lemma.Link.QueryTable.direct_new_ids, Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
    Std.bind_assoc, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind idSet_new_spec ?_
  intro is his
  refine spec_bind TableSpec.new_spec ?_
  rintro kt ⟨hkt, hwkt⟩
  refine spec_bind (id_spec hW hp) ?_
  rintro ⟨r, W1⟩ ⟨hc1, hk1, hw1, ps1, hpre, hW1, hr⟩

  have hst1 : WStep nodes c W heap ps W1 heap ps1 :=
    ⟨heapExtends_refl _, hwf, hc1, hk1, hpre, by rw [hw1], hW1⟩
  cases r with
  | Err s =>
    simp only [uncurry, bind_ok, from_err, spec_ok]
    exact hr
  | Ok val =>
    simp only [Std.bind_assoc,bind_ok]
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

    cases r2 with
    | Err s =>
      simp only [uncurry, bind_ok, from_err, spec_ok]
      exact hr2
    | Ok b =>
      simp only [bind_ok]
      obtain ⟨ps2, hst2, hd, hb⟩ := hr2
      have hI2 := hI0.mono hW1 hst2
      have step := hst1.trans hst2
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, uncurry, bind_ok, spec_ok]
        exact ⟨ps2, step, hI2.closed rfl (fun σ s => absurd (hb.mpr s.1) (by decide)), fun h => absurd (hb.mpr h) (by decide)⟩
      | true =>
        simp only [↓reduceIte,Std.bind_assoc]
        refine spec_bind (select_spec hS hT he hrep hδ hst2.rep hst2.wf hI2 rfl
          (QueryWays.pre_get hst2.places hr) (hd rfl) (hb.mp rfl)) ?_
        rintro ⟨r3,m3,W3,heap2,⟨⟩⟩ hr3
        simp only [uncurry]
        cases r3 with
        | Err s =>
          simp only [uncurry, bind_ok, from_err, spec_ok]
          exact hr3
        | Ok _ =>
          simp only [WorldStorage.direct_finish,Std.bind_assoc,uncurry,bind_ok]
          obtain ⟨ps3,hst3,saved,xs3,hI3,hent⟩ := hr3
          have step3 := step.trans hst3
          have hvals3 : W3.ctx.request.values.val = vals := by rw [step3.ctx, hvals]
          refine spec_bind (close_loop_spec hS hT he hrep hδ (roots := Seeds c e.place)
            (fun _ seed => seed.reaches) hst3.rep (step3.kind.trans hkind) hst3.wf hvals3 hI3 hent) ?_
          rintro ⟨r4,m4,W4,heap3⟩ hr4

          cases r4 with
          | Err s =>
            simp only [uncurry, bind_ok, from_err, spec_ok]
            exact hr4
          | Ok _ =>
            simp only [uncurry, bind_ok, spec_ok]
            obtain ⟨ps4,hst4,hcl⟩ := hr4
            exact ⟨ps4,step3.trans hst4,hcl,hb.mp rfl,saved.advance hst4⟩

theorem viable_pending_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {entry : eval.outcome.Place}
    (hp : PlaceRep nodes heap entry e.place) :
    eval.query.machine.viable_pending W heap entry ⦃ r => match r.1 with
      | .Ok result => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          ClosedOver c vals r.2.2 ps' .Pending (Visited c e.place) result.1
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (viable_pending_with_solution hS hT he hrep hδ hW hkind hwf hvals hp) ?_
  rintro ⟨r,W1,heap1⟩ post
  cases r with
  | Err _ => exact post
  | Ok _ =>
    obtain ⟨ps',step,closed,-⟩ := post
    exact ⟨ps',step,closed⟩

end Lemma.Link.CloseLoop
