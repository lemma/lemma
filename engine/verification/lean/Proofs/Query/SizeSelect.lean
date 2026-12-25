module
public import Proofs.Query.ClosureProjection
public import Proofs.Query.StableWideQueryCost
public import Proofs.Query.StableWideSolve
public import Proofs.Query.StableWideStep
import all Aeneas.Data.List.List

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b k v g : Nat} {rt : Rate} {nodes : List ir.program.Node}
  {c : Ctx} {gl : Nat} {π : Place} {pi : eval.outcome.Place} {wd wd' wd'' : eval.query.world.World}
  {heap heap' heap'' : eval.heap.Heap} {ps ps' ps'' : List Place} {M : eval.query.machine.Machine}

open Lemma.Link.CloseLoop Lemma.Link.QueryTop Lemma.Link.RequiredLoop

theorem select_loop_goes_made (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hM : Met c S ps v M) {reads : eval.query.table.IdSet}
    (sets : eval.query.machine.Requireds)
    (hr : IdsMade c S ps (reads.items.val.map (·.val))) :
    Post (eval.query.machine.Machine.try_select_loop Lemma_irEvalQueryMachineRequiredBuffer M wd heap () sets reads 0#usize) fun r =>
      (OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.2.1 r.2.2.2.1 ps' ∧
        Met c S ps' v r.2.1) ∧ ∀ u, r.1 = .Ok u → u = sets := by
  unfold eval.query.machine.Machine.try_select_loop
  refine post_loop (fun x => ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps x.2.1 x.2.2.1 ps' ∧
    Met c S ps' v x.1) ⟨ps, .refl R, hM⟩ ?_
  rintro ⟨M1, W1, heap1, ⟨⟩, i⟩ ⟨ps1, g, hM1⟩
  dsimp only at g hM1 ⊢
  unfold eval.query.machine.Machine.try_select_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr ⟨⟨trivial, fun _ _ => ⟨ps1, g, hM1⟩⟩,fun _ h => by cases h; rfl⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun id hid => ?_
  obtain ⟨ρ, hρ, hm⟩ := hr id.val (List.mem_map_of_mem (List.mem_of_getElem? hid))
  refine post_bind (post_true _) fun viable _ => ?_
  split
  swap
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨ps1, g, hM1⟩
  erw [WorldStorage.direct_meet]
  simp only [Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (meet_goes (gl := gl) V g.rest hM1 (QueryWays.pre_get g.step.places hρ) hm) ?_
  rintro ⟨r, M2, W2, heap2⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have := g.size
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨ps2, g2, hM2⟩ := h2 f rfl
    exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨ps2, g.trans g2, hM2⟩
  · exact post_residual (post_ok.mpr ⟨⟨OnErr.mono h1 fun f => f.mono (by omega), fun _ h => by cases h⟩,
      fun _ h => by cases h⟩)

theorem select_loop_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hM : Met c S ps v M) {reads : eval.query.table.IdSet}
    (sets : eval.query.machine.Requireds)
    (hr : IdsMade c S ps (reads.items.val.map (·.val))) :
    Post (eval.query.machine.Machine.try_select_loop Lemma_irEvalQueryMachineRequiredBuffer M wd heap () sets reads 0#usize) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.2.1 r.2.2.2.1 ps' ∧
        Met c S ps' v r.2.1 := by
  exact post_mono (select_loop_goes_made (gl := gl) V R hM sets hr) (fun _ result => result.1)

def SelectedSize (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (b gl k : Nat) (wd : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (r : core.result.Result eval.query.machine.Requireds eval.storage.Stop × eval.query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  OnErr r.1 (Full (owes c S P rt b gl wd heap ps + k)) ∧
  ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl k wd heap ps r.2.2.1 r.2.2.2 ps' ∧
    Met c S ps' 0 r.2.1

theorem ordinary_goes_made (sets : eval.query.machine.Requireds) {id : Usize} (hi : ps'[id.val]? = some π)
    (hm : Late.MadeP (wide c) c.ann S π)
    (step : Goes C ctx nodes c S P rt b gl k wd heap ps wd' heap' ps')
    (empty : IdSetRep M.out.places []) (work : M.work.val = []) (givens : M.out.givens.val = []) :
    Post (seedSelection Lemma_irEvalQueryMachineRequiredBuffer M wd' heap' id () sets)
      (fun r => SelectedSize C ctx nodes c S P rt b gl k wd heap ps (selectionResult r) ∧
       ∀ u, r.1 = .Ok u → u = sets) := by
  unfold seedSelection
  simp only [direct_insert_id,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  have big := usize_big
  refine post_bind (post_spec (idSet_insert_spec empty id (by simp; omega))) ?_
  rintro ⟨added, is⟩ ⟨-, his⟩
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at his
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun w hw => ?_
  have hlen : is.items.val.length = 1 := by rw [← List.length_map (f := fun x : Usize => x.val), his.1]; rfl
  have made : IdsMade c S ps' [id.val] := by
    intro i mem
    rw [List.mem_singleton.mp mem]
    exact ⟨π, hi, hm⟩
  refine post_ok.mpr ⟨⟨trivial, fun _ _ => ⟨ps', step, ⟨_, his, made⟩, ?_, ?_, ?_⟩⟩,
    fun _ h => by cases h; rfl⟩
  · simpa [hw, work] using made
  · simp [hw, work, hlen]
  · simp [givens]

theorem ordinary_goes (sets : eval.query.machine.Requireds) {id : Usize} (hi : ps'[id.val]? = some π)
    (hm : Late.MadeP (wide c) c.ann S π)
    (step : Goes C ctx nodes c S P rt b gl k wd heap ps wd' heap' ps')
    (empty : IdSetRep M.out.places []) (work : M.work.val = []) (givens : M.out.givens.val = []) :
    Post (seedSelection Lemma_irEvalQueryMachineRequiredBuffer M wd' heap' id () sets)
      (fun r => SelectedSize C ctx nodes c S P rt b gl k wd heap ps (selectionResult r)) := by
  exact post_mono (ordinary_goes_made sets hi hm step empty work givens) (fun _ result => result.1)

def WideReady (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) : Prop :=
  ∃ k, CutEnv nodes c none ⟨C,ctx,S,c.widening c.ann,Late.MadeP (wide c) c.ann S⟩ P k

theorem select_charge_made {e : Entry} (ready : WideReady C ctx nodes c S P)
    (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hi : ps[id.val]? = some e.place)
    (hm : Late.MadeP (wide c) c.ann S e.place) (done : Done wd ps e.place)
    (empty : IdSetRep M.out.places []) (work : M.work.val = []) (givens : M.out.givens.val = []) :
    Post (eval.query.machine.Machine.try_select Lemma_irEvalQueryMachineRequiredBuffer M wd heap id ())
      (fun r => SelectedSize C ctx nodes c S P rt b gl (viabilityAllowance P C.insts) wd heap ps (selectionResult r) ∧
       ∀ u, r.1 = .Ok u → u.made.val.length ≤ P) := by
  have hn := R.rep.nodesEq
  subst nodes
  have hW := R.rep
  rw [selection_eq]
  refine post_bind (post_spec (QueryGraph.place_of_table hW.table hi)) fun entry hp => ?_
  obtain ⟨k,E⟩ := ready
  refine post_bind (widening_solve_made (gl := gl) V E (wide_visit V E rfl) R rfl (fun _ h => h) hp hm) ?_
  rintro ⟨r,W1,heap1,⟨⟩⟩ ⟨err,growth⟩
  dsimp only at err growth ⊢
  refine post_branch (fun v hv => ?_) (fun s hs => ?_) <;> subst r
  swap
  · exact post_residual (post_ok.mpr ⟨⟨err, fun _ h => by cases h⟩,fun _ h => by cases h⟩)
  obtain ⟨sets, root⟩ := v
  obtain ⟨⟨ps1,step⟩,count⟩ := growth _ rfl
  have hi1 := QueryWays.pre_get step.step.places hi
  have done1 : Done W1 ps1 e.place := by
    obtain ⟨j,hj,hf⟩ := done
    exact ⟨j, QueryWays.pre_get step.step.places hj, step.step.finished j hf⟩
  refine post_bind (post_true _) fun viable _ => ?_
  cases viable with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact post_ok.mpr ⟨⟨trivial, fun _ _ => ⟨ps1, step, ⟨[], empty, by simp [IdsMade]⟩,
      by simp [work, IdsMade], by simp [work], by simp [givens]⟩⟩,fun _ h => by cases h; exact count⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨n,hn,iff⟩ := choice_shape (π := e.place) hp.2
    rw [vec_index_ok hn, bind_ok]
    have ordinary := ordinary_goes_made sets hi1 hm step empty work givens
    split
    swap
    · exact post_mono ordinary fun _ h => ⟨h.1,fun u hu => (h.2 u hu).symm ▸ count⟩
    rename_i node
    have choice := iff.mpr node
    obtain ⟨reads,run,rs,hrs,hlt,hok⟩ := spec_imp_exists (choice_reads step.rest.rep hi1 done1 choice)
    have direct := direct_copy_result (call := W1.try_reads_of QueryTable.directIds id ()) run
    unfold choiceSelection
    erw [direct,bind_ok]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    have hI : Met c S ps1 0 M := ⟨⟨[], empty, by simp [IdsMade]⟩,
      by simp [work, IdsMade], by simp [work], by simp [givens]⟩
    have readsMade : IdsMade c S ps1 (reads.items.val.map (·.val)) := by
      intro i mem
      rw [hrs.1] at mem
      have hρ := List.getElem?_eq_getElem (hlt i mem)
      exact ⟨_, hρ, (Late.kept_of (stage_wide V.setup).fam.ranked V.table).read hm
        ((Late.mayRead_whole _).mpr ((hok _).mpr ⟨_,hρ,mem⟩))⟩
    refine post_mono (select_loop_goes_made (gl := gl) V step.rest hI sets readsMade) ?_
    rintro r ⟨⟨err, suc⟩,same⟩
    refine ⟨⟨OnErr.mono err (fun h => h.mono step.size), fun u hu => ?_⟩,
      fun u hu => (same u hu).symm ▸ count⟩
    obtain ⟨ps1,g,m⟩ := suc u hu
    exact ⟨ps1,step.trans g,m⟩

theorem select_charge {e : Entry} (ready : WideReady C ctx nodes c S P)
    (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hi : ps[id.val]? = some e.place)
    (hm : Late.MadeP (wide c) c.ann S e.place) (done : Done wd ps e.place)
    (empty : IdSetRep M.out.places []) (work : M.work.val = []) (givens : M.out.givens.val = []) :
    Post (eval.query.machine.Machine.try_select Lemma_irEvalQueryMachineRequiredBuffer M wd heap id ())
      (fun r => SelectedSize C ctx nodes c S P rt b gl (viabilityAllowance P C.insts) wd heap ps (selectionResult r)) := by
  exact post_mono (select_charge_made (e := e) (gl := gl) ready V R hi hm done empty work givens) (fun _ result => result.1)

theorem select_goes_made {e : Entry} (ready : WideReady C ctx nodes c S P)
    (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hi : ps[id.val]? = some e.place)
    (hm : Late.MadeP (wide c) c.ann S e.place) (done : Done wd ps e.place)
    (empty : IdSetRep M.out.places []) (work : M.work.val = []) (givens : M.out.givens.val = []) :
    Post (eval.query.machine.Machine.try_select Lemma_irEvalQueryMachineRequiredBuffer M wd heap id ())
      (fun r => SelectedSize C ctx nodes c S P rt b gl (selectionCost P C.insts) wd heap ps (selectionResult r) ∧
       ∀ u, r.1 = .Ok u → u.made.val.length ≤ P) := by
  have one : 1 ≤ P := V.places (gs := [e.place]) (by simp) fun ρ h => by
    rw [List.mem_singleton.mp h]
    exact hm
  have paid := viability_le_selection (i := C.insts) one
  refine post_mono (select_charge_made (e := e) (gl := gl) ready V R hi hm done empty work givens) ?_
  rintro r ⟨⟨err,suc⟩,count⟩
  refine ⟨⟨err.mono (fun full => full.mono (Nat.add_le_add_left paid _)),?_⟩,count⟩
  intro u hu
  obtain ⟨ps',go,met⟩ := suc u hu
  exact ⟨ps',go.mono paid,met⟩

theorem select_goes {e : Entry} (ready : WideReady C ctx nodes c S P)
    (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hi : ps[id.val]? = some e.place)
    (hm : Late.MadeP (wide c) c.ann S e.place) (done : Done wd ps e.place)
    (empty : IdSetRep M.out.places []) (work : M.work.val = []) (givens : M.out.givens.val = []) :
    Post (eval.query.machine.Machine.try_select Lemma_irEvalQueryMachineRequiredBuffer M wd heap id ())
      (fun r => SelectedSize C ctx nodes c S P rt b gl (selectionCost P C.insts) wd heap ps (selectionResult r)) := by
  exact post_mono (select_goes_made (e := e) (gl := gl) ready V R hi hm done empty work givens) (fun _ result => result.1)

theorem pending_goes_made {es : List Entry} {e : Entry} (hT : TotalLaw c es) (he : e ∈ es) {U : Nat} (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt b)
    (ready : WideReady C ctx nodes c S P) (R : Rest C ctx nodes c S wd heap ps) (hkind : wd.kind = .Widening) (K : Keyed c wd)
    (hp : PlaceRep nodes heap pi e.place) (hm : Late.MadeP (wide c) c.ann S e.place) :
    Post (eval.query.machine.viable_pending wd heap pi) fun r =>
      OnErr r.1 (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps + (pendingCost c e.place P C.insts))) ∧
      ∀ u, r.1 = .Ok u → (∀ ms, u.2 = some ms → ms.made.val.length ≤ P) ∧
      u.1.givens.val.length ≤ P ∧ ∃ ps', Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U)
        (pendingCost c e.place P C.insts) wd heap ps r.2.1 r.2.2 ps' := by
  unfold pendingCost
  have V' := V.mono (Nat.le_add_right b (walkAdds C U))
  unfold eval.query.machine.viable_pending
  refine post_bind (P := fun r => OnErr r.1
    (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps +
      (pendingCost c e.place P C.insts))) ∧
    ∀ u, r.1 = .Ok u → (∀ ms, u.2 = some ms → ms.made.val.length ≤ P) ∧
      u.1.givens.val.length ≤ P ∧ ∃ ps', Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U)
      (pendingCost c e.place P C.insts) wd heap ps r.2.1 r.2.2.1 ps') ?_ ?_
  swap
  · rintro ⟨r,t,h,⟨⟩⟩ out
    exact post_ok.mpr out
  unfold pendingCost eval.query.machine.try_viable_pending
  simp only [WorldStorage.try_id_eq,WorldStorage.direct_follows,eval.query.machine.Machine.try_new,
    Lemma.Link.QueryTable.direct_new_ids, Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
    Std.bind_assoc, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_spec idSet_new_spec) fun is his => post_bind (post_true _) fun kt _ => ?_
  refine post_bind (id_goes (gl := readsAdds C U) (c := c) (S := S) (P := P) (rt := rt) (b := b + walkAdds C U) R hp) ?_
  rintro ⟨r, W1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h1 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps1, g1, hi⟩ := h2 id rfl
  have s1 := g1.size
  let M : eval.query.machine.Machine :=
    { out := { closure := .Pending, givens := alloc.vec.Vec.new eval.query.machine.GivenAt, places := is }
      followed := kt
      work := alloc.vec.Vec.new Usize }
  refine post_bind (post_and (post_spec (follows_spec V.setup hT he V.rep V.step g1.rest.rep
    g1.rest.wf (M := M) (k := .Pending) rfl hi Reaches.here))
    (follows_goes (gl := readsAdds C U) V' g1.rest hi hm)) ?_
  rintro ⟨r2, W2, heap2⟩ ⟨follows, err, suc⟩
  dsimp only at follows err suc ⊢
  refine post_branch (fun f hr => ?_) (fun s hr => ?_) <;> subst r2
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono err fun h => h.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps2, g2⟩ := suc f rfl
  have g12 := g1.trans g2
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine post_ok.mpr ⟨trivial, fun cl h => ⟨?_,?_, ps2, g12.mono (by omega)⟩⟩
    all_goals cases h; simp [alloc.vec.Vec.new]
  | true =>
    simp only [↓reduceIte]
    obtain ⟨ps2', st, done, follow⟩ := follows
    have present : MayBePresent (c.widening c.ann) e.place := follow.mp rfl
    simp only [ite_eq_left present, ← Nat.add_assoc 1 (selectionCost P C.insts) (P * 2)]
    obtain rfl := places_unique st.rep.table g2.rest.rep.table
    refine post_bind (select_goes_made (gl := readsAdds C U) (e := e) ready V' g2.rest (M := M)
      (QueryWays.pre_get g2.step.places hi) hm (done rfl) his rfl rfl) ?_
    rintro ⟨r3,M3,W3,heap3,⟨⟩⟩ ⟨⟨err3,suc3⟩,made⟩
    dsimp only at err3 suc3 ⊢
    refine post_branch (fun u hr => ?_) (fun s hr => ?_) <;> subst r3
    swap
    · have hsize := g12.size
      exact post_residual (post_ok.mpr ⟨OnErr.mono err3 fun h => h.mono (by omega), fun _ h => by cases h⟩)
    obtain ⟨ps3,g3,met⟩ := suc3 u rfl
    simp only [WorldStorage.direct_finish,Std.bind_assoc,uncurry,bind_ok]
    refine post_bind (finish_goes hU V hkind K (g12.trans g3) met) ?_
    rintro ⟨r4,M4,W4,heap4⟩ ⟨err4,suc4⟩
    dsimp only at err4 suc4 ⊢
    refine post_branch (fun u hr => ?_) (fun s hr => ?_) <;> subst r4
    · exact post_ok.mpr ⟨trivial, fun _ h => by cases h; exact ⟨fun _ h => by cases h; exact made _ rfl,suc4 _ rfl⟩⟩
    · exact post_residual (post_ok.mpr ⟨err4, fun _ h => by cases h⟩)

theorem pending_goes {es : List Entry} {e : Entry} (hT : TotalLaw c es) (he : e ∈ es) {U : Nat} (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt b)
    (ready : WideReady C ctx nodes c S P) (R : Rest C ctx nodes c S wd heap ps) (hkind : wd.kind = .Widening) (K : Keyed c wd)
    (hp : PlaceRep nodes heap pi e.place) (hm : Late.MadeP (wide c) c.ann S e.place) :
    Post (eval.query.machine.viable_pending wd heap pi) fun r =>
      OnErr r.1 (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps + (pendingCost c e.place P C.insts))) ∧
      ∀ u, r.1 = .Ok u → u.1.givens.val.length ≤ P ∧ ∃ ps', Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U)
        (pendingCost c e.place P C.insts) wd heap ps r.2.1 r.2.2 ps' := by
  refine post_mono (pending_goes_made hT he hU V ready R hkind K hp hm) ?_
  exact fun _ h => ⟨h.1,fun u hu => (h.2 u hu).2⟩

end Lemma.Size
