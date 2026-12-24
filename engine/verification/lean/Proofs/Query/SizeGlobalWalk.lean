module
public import Proofs.Query.GlobalDirect

public import Proofs.Query.SizeWide
public import Proofs.Query.GlobalReadWrites
public import Proofs.Query.SizeGlobal
public import Proofs.Query.WorkCaps

/-! The sizes of `World::global_reads`: the walk visits each instance once, every instance that it meets is
a made instance, and an instance is visited again only after a made place more is finished. -/

@[expose] public section

open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record Lemma.Link.Globals
open Lemma.Link.TableSpec
open Lemma.Link.RoomUnit (vals3)
open Lemma.Link.QueryWorld (NUGate)
open Lemma.Ir.Hnf (nameableUnits)

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b g : Nat} {rt : Rate} {nodes : List ir.program.Node} {c : Ctx}
  {π : Place} {pi : eval.outcome.Place} {wd wd' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place}

theorem owed_add (wd : eval.query.world.World) (heap : eval.heap.Heap) :
    owed c S P rt (b + g) wd heap ps = owed c S P rt b wd heap ps + (P - wd.finished.val.count true) * g := by
  unfold owed; rw [Nat.mul_add]; omega

/-- A rule at a place leaves what a world may still add. -/
theorem move_spare {A : Annotations} {w₀ : World} {w : Late.World} {K0 M0 e N : Nat} {id n : Nat}
    (M : Move nodes c w id wd heap ps wd' heap' ps' n)
    (hm : wd.met.entries.val.length ≤ wd'.met.entries.val.length) :
    weightedSpare w₀ A S C e P N K0 M0 wd' ps' [] ≤ weightedSpare w₀ A S C e P N K0 M0 wd ps [] := by
  refine weightedSpare_keeps (le_of_eq ?_) hm M.step.places ⟨fun _ => Move.askedAt M, fun i hi => ?_⟩
  · unfold stepsLeft headWaits
    rw [M.finished, M.step.waiting, count_app_false, count_app_false]
    simp
  · rw [M.finished, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi

/-- The world after a rule at a place, when no place waits or is asked for. -/
theorem Rested.move {id : Usize} (R : Rest C ctx nodes c S wd heap ps) {n : Nat}
    (M : Move nodes c (wide c) id.val wd heap ps wd' heap' ps' n) (hc : Idle wd') (hw : Held C ctx wd' heap')
    (hgl : wd'.globals = wd.globals) :
    Rest C ctx nodes c S wd' heap' ps' ∧ GStep nodes wd heap ps wd' heap' ps' := by
  obtain ⟨h1, h2⟩ := idle_after R.rep M hc
  exact ⟨⟨h1, h2.wf, R.made.move R.rep.toWorldCore M, R.elems.move M, hw, R.outs, R.table⟩, h2, hgl⟩

/-- **`World::global_step`** -/
theorem global_step_owed (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π) {Q : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) Q I rs) {i : Usize}
    (hI : InstanceRep nodes heap i.val I) {d l : Nat} {units : Slice (Usize × Usize × Usize)}
    (hu : UnitsOk c d l units.val) {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    (hg : globalChildren C units.val.length ≤ g) :
    Post (eval.query.world.World.global_step Lemma_irEvalQueryWorldRoundBuffer wd heap i units leads ()) fun r =>
      OnErr r.1 (Full (owed c S P rt (b + g) wd heap ps + g)) ∧
        ∀ t, r.1 = .Ok t → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2.1 ps' ∧
          owed c S P rt (b + g) r.2.1 r.2.2.1 ps' ≤ owed c S P rt (b + g) wd heap ps + g ∧ GStep nodes wd heap ps r.2.1 r.2.2.1 ps' ∧
          Stepped nodes c d l r.2.2.1 ps' I t.1.val t.2 ∧ t.1.val.length ≤ globalApps C + globalRows C := by
  unfold eval.query.world.World.global_step eval.query.world.World.global_step_loop
  refine post_loop (fun x => ∃ ps', Rest C ctx nodes c S x.1 x.2.1 ps' ∧
      GStep nodes wd heap ps x.1 x.2.1 ps' ∧ (x.2.2.2 = none → owed c S P rt (b + g) x.1 x.2.1 ps' ≤ owed c S P rt (b + g) wd heap ps) ∧
      ∀ t, x.2.2.2 = some t → owed c S P rt (b + g) x.1 x.2.1 ps' ≤ owed c S P rt (b + g) wd heap ps + g ∧
        Stepped nodes c d l x.2.1 ps' I t.1.val t.2 ∧ t.1.val.length ≤ globalApps C + globalRows C)
    ⟨ps, R, .refl R,
      fun _ => Nat.le_refl _, fun _ h => by cases h⟩ ?_
  rintro ⟨W1, heap1, ⟨⟩, out⟩ ⟨ps1, R1, hst, hn, ho⟩
  dsimp only at R1 hst hn ho
  unfold eval.query.world.World.global_step_loop.body
  simp only [direct_new_ids, Std.bind_assoc, uncurry, bind_ok,
    Lemma.Link.QueryWorld.branch_ok']
  cases out with
  | some t =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    refine post_ok.mpr ⟨trivial, fun t' h => ?_⟩
    cases h
    obtain ⟨h1, h2, h3⟩ := ho t rfl
    exact ⟨ps1, R1, h1, hst, h2, h3⟩
  | none =>
  simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
  have hn := hn rfl
  obtain ⟨R0, E, K⟩ := exists_known R1.rep.toWorldCore hst.wf R1.rep.idle.2.2.1 (id := id.val)
    fun v hv => by
      rw [R1.rep.idle.2.2.2 v (List.mem_of_getElem? hv)]
      simp
  have A : At nodes c (wide c) R0 E id.val π pi W1 heap1 ps1 :=
    ⟨K, QueryWays.pre_get hst.places hπ, hm.1, heapExtends_place hst.heap hpi⟩
  refine post_bind (post_spec idSet_new_spec) fun s0 hs0 => ?_
  have hcalm := global_children_calm W1 heap1 i units leads s0 ⟨R1.rep.idle.2.2.1, R1.rep.idle.2.2.2⟩
  refine post_bind (post_and (post_spec (hcalm.spec (global_children_spec V.setup V.rep A hnl hi
    (heapExtends_instance hst.heap hI) hu hL (PlacesOf.empty hs0))))
    (eval_query_world_World_try_global_children R1.held i units leads s0)) ?_
  rintro ⟨r, W2, heap2, mine, ⟨⟩⟩ ⟨⟨hr, hc⟩, ⟨e2, z2⟩, hl, -⟩
  dsimp only at hr hc e2 z2 hl ⊢
  have z2 := z2.mono hg
  have y2 := z2.size
  cases r with
  | Ok children =>
    obtain ⟨ps2, n, M, -, h1, h2, h3⟩ := hr
    obtain ⟨R2, hst2⟩ := R1.move M hc z2.caps z2.globals
    have hcnt : W2.finished.val.count true = W1.finished.val.count true := by
      rw [M.finished]; exact count_app_false _ _
    refine post_ok.mpr ⟨ps2, R2, hst.trans hst2, (fun h => by cases h), ?_⟩
    rintro t ⟨⟩
    refine ⟨?_, ⟨h1, h2, h3⟩, hl⟩
    dsimp only
    have hsp := move_spare (w₀ := c.widening c.ann) (A := c.ann) (S := S) (P := P) (K0 := rt.step) (M0 := rt.path)
      (C := rt.caps) (e := rt.parts) (N := rt.runs) M z2.met
    unfold owed wideDue at hn ⊢
    rw [hcnt]
    omega
  | Err h =>
  have y1 := hn
  have hle := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := b + g) W1 heap1 ps1
  cases h with
  | Stop s =>
    exact post_ok.mpr ⟨Full.mono (e2 s rfl) (by omega), fun _ h => by cases h⟩
  | Need q =>
    obtain ⟨ps2, n, M, -, -, hneed, -⟩ := hr
    obtain ⟨R2, hst2⟩ := R1.move M hc z2.caps z2.globals
    have hcnt : W2.finished.val.count true = W1.finished.val.count true := by
      rw [M.finished]; exact count_app_false _ _
    obtain ⟨ρ, hp, hgρ, -, hunf, hin⟩ := hneed q List.mem_cons_self
    have hmρ : Late.MadeP (wide c) c.ann S ρ := ⟨hgρ, hin _ (Late.madeCheck_world V.table) hm.2⟩
    have hunf' : ∀ i : Nat, ps2[i]? = some ρ → W2.finished.val[i]? ≠ some true := fun i hi h => by
      rw [hunf i hi] at h; cases h
    have hroom := Rested.room V R2 hmρ hunf'
    have hle2 : owed c S P rt b W2 heap2 ps2 + (P - W2.finished.val.count true) * g ≤ owed c S P rt (b + g) W1 heap1 ps1 + g := by
      have hsp := move_spare (w₀ := c.widening c.ann) (A := c.ann) (S := S) (P := P) (K0 := rt.step)
        (M0 := rt.path) (C := rt.caps) (e := rt.parts) (N := rt.runs) M z2.met
      rw [← owed_add]; unfold owed wideDue; rw [hcnt]; omega
    have hg1 : g ≤ (P - W2.finished.val.count true) * g := Nat.le_mul_of_pos_left _ (by omega)
    simp only [try_ensure_direct, Std.bind_assoc,uncurry,bind_ok]
    refine post_bind (ensure_owed V R2 hp hmρ) ?_
    rintro ⟨r, W3, heap3⟩ ⟨e3, h3⟩
    dsimp only at e3 h3 ⊢
    refine post_branch (fun id' hr => ?_) (fun e hr => ?_) <;> subst hr
    swap
    · exact post_residual (post_ok.mpr ⟨Full.mono e3 (by omega), fun _ h => by cases h⟩)
    obtain ⟨ps3, R3, g1, hst3, -, -, g2⟩ := h3 _ rfl
    have g2 := g2 hunf'
    refine post_ok.mpr ⟨ps3, R3, (hst.trans hst2).trans hst3, fun _ => ?_, fun _ h => by cases h⟩
    have h4 : (P - W3.finished.val.count true) * g + g ≤ (P - W2.finished.val.count true) * g := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    dsimp only
    rw [owed_add]
    omega

/-- The instances of the walk are made. -/
theorem reach_made (V : WideEnv C ctx nodes c S P rt b) {Q : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) Q I rs) (hm : Late.MadeP (wide c) c.ann S π) :
    Late.MadeI (wide c) c.ann S I :=
  (reach_within V.setup hi none π.expr π _ (Late.madeCheck_world V.table) hm.2).instance'.holds

/-- The instances met are at most the made ones. -/
theorem met_length (V : WideEnv C ctx nodes c S P rt b) (hwf : WfHeap nodes heap)
    (hm : Late.MadeP (wide c) c.ann S π) {xs : List Usize} (hn : xs.Nodup)
    (h : ∀ x ∈ xs, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧ InstanceRep nodes heap x.val I) :
    xs.length ≤ C.walk := by
  have key : ∀ xs : List Usize, xs.Nodup → (∀ x ∈ xs, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧
      InstanceRep nodes heap x.val I) → ∃ is : List Instance, is.length = xs.length ∧ is.Nodup ∧
      ∀ i ∈ is, Late.MadeI (wide c) c.ann S i ∧ ∃ x ∈ xs, InstanceRep nodes heap x.val i := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => ⟨[], rfl, List.nodup_nil, by simp⟩
    | cons x xs ih =>
      intro hn h
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
      obtain ⟨is, g1, g2, g3⟩ := ih h2 fun y hy => h y (List.mem_cons_of_mem _ hy)
      obtain ⟨κ, I, rs, hi, hI⟩ := h x List.mem_cons_self
      refine ⟨I :: is, by simp [g1], List.nodup_cons.mpr ⟨fun hmem => ?_, g2⟩, fun i hi' => ?_⟩
      · obtain ⟨-, y, hy, hyr⟩ := g3 I hmem
        have := hwf.2.2.2.2.2.1 _ _ _ hI hyr
        exact h1 (UScalar.eq_of_val_eq this ▸ hy)
      · rcases List.mem_cons.mp hi' with rfl | hi'
        · exact ⟨reach_made V hi hm, x, List.mem_cons_self, hI⟩
        · obtain ⟨k1, y, hy, k2⟩ := g3 i hi'
          exact ⟨k1, y, List.mem_cons_of_mem _ hy, k2⟩
  obtain ⟨is, h1, h2, h3⟩ := key xs hn h
  rw [← h1]
  exact V.insts h2 fun i hi => (h3 i hi).1

/-- **`World::try_global_walk`** -/
theorem global_walk_owed (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val) {leads : Slice Bool}
    (hL : LeadsOk c d l leads.val) (hg : globalChildren C units.val.length ≤ g)
    {gw : eval.query.world.GlobalWalk} (hix : Indexed gw.index gw.insts.val)
    (hin : ∀ x ∈ gw.insts.val, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧ InstanceRep nodes heap x.val I)
    (h0 : gw.steps.val = []) :
    Post (eval.query.world.World.try_global_walk Lemma_irEvalQueryWorldRoundBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) wd heap units leads gw ()) fun r =>
      OnErr r.1 (Full (owed c S P rt (b + g) wd heap ps + C.walk * g)) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2.1 ps' ∧
          owed c S P rt (b + g) r.2.1 r.2.2.1 ps' ≤ owed c S P rt (b + g) wd heap ps + C.walk * g ∧
          GStep nodes wd heap ps r.2.1 r.2.2.1 ps' := by
  unfold eval.query.world.World.try_global_walk eval.query.world.World.try_global_walk_loop
  refine post_loop (fun x => ∃ ps', Rest C ctx nodes c S x.1 x.2.1 ps' ∧ GStep nodes wd heap ps x.1 x.2.1 ps' ∧
      owed c S P rt (b + g) x.1 x.2.1 ps' ≤ owed c S P rt (b + g) wd heap ps + x.2.2.2.2.val * g ∧
      Indexed x.2.2.1.index x.2.2.1.insts.val ∧
      (∀ y ∈ x.2.2.1.insts.val, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧
        InstanceRep nodes x.2.1 y.val I) ∧ x.2.2.1.steps.val.length ≤ x.2.2.2.2.val * g ∧
      x.2.2.2.2.val ≤ x.2.2.1.insts.val.length)
    ⟨ps, R, .refl R,
      by simp, hix, hin, by simp [h0], by simp⟩ ?_
  rintro ⟨W1, heap1, gw1, ⟨⟩, k⟩ ⟨ps1, R1, hst, h1, h2, h3, h4, h5⟩
  dsimp only at R1 hst h1 h2 h3 h4 h5
  have hmet := met_length V R1.wf hm h2.nodup h3
  have hkg : k.val * g ≤ C.walk * g := Nat.mul_le_mul_right _ (h5.trans hmet)
  unfold eval.query.world.World.try_global_walk_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, R1, by dsimp only; omega, hst⟩⟩
  rename_i hlt
  have hlt' : k.val < gw1.insts.val.length := by simpa using hlt
  have hkg1 : k.val * g + g ≤ C.walk * g := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  refine post_bind (post_and (post_spec (Machine.room_spec _)) (eval_storage_room _)) ?_
  rintro r0 ⟨hr0, e0⟩
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · refine post_residual (post_ok.mpr ⟨Full.mono e0 ?_, fun _ h => by cases h⟩)
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    omega
  have hsl : gw1.steps.val.length ≤ heapRoom := by simpa using hr0
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun x hx => ?_
  obtain ⟨κ, I, rs, hi, hI⟩ := h3 x (List.mem_of_getElem? hx)
  refine post_bind (global_step_owed V R1 (QueryWays.pre_get hst.places hπ)
    (heapExtends_place hst.heap hpi) hm hnl hi hI hu hL hg) ?_
  rintro ⟨r, W2, heap2, ⟨⟩⟩ ⟨e2, h6⟩
  dsimp only at e2 h6 ⊢
  refine post_branch (fun t hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono e2 (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps2, R2, g1, hst2, ⟨-, hkids, hcl⟩, hlen⟩ := h6 t rfl
  obtain ⟨children, mine⟩ := t
  dsimp only at hkids hcl hlen ⊢
  simp only [Lemma_irPlanTypingSlot, Lemma_irPlanTypingSlot.store, Std.bind_assoc,
    uncurry, bind_ok, Lemma.Link.QueryWorld.branch_ok']
  refine post_bind (post_true _) fun o1 _ => ?_
  have hdv : (alloc.vec.Vec.deref children).val = children.val := by simp [alloc.vec.Vec.deref]
  have hcell : ∀ {i : Nat} {J : Instance}, InstanceRep nodes heap2 i J → i < heap2.cells.val.length := by
    intro i J h
    cases h
    exact (List.getElem?_eq_some_iff.mp (by assumption)).1
  have hbig := usize_big
  refine post_bind (post_spec (global_steps_spec R2.rep.placesRoom k (alloc.vec.Vec.deref children)
    { gw1 with own := o1 } (alloc.vec.Vec.len_ineq heap2.cells) h2 (fun y hy => ?_)
    (by
      rw [hdv]
      intro a ha
      obtain ⟨J, ρ, -, h2, h3⟩ := hkids.1 a ha
      exact ⟨hcell h2, _, h3⟩) (by rw [hdv]; dsimp only; omega))) ?_
  · obtain ⟨_, J, _, -, hJ⟩ := h3 y hy
    exact hcell (heapExtends_instance hst2.heap hJ)
  rintro ⟨res, gw2, ⟨⟩⟩ ⟨hs, -, hix1, hpre, hfrom, new, hsteps, hnew⟩
  dsimp only at hs
  subst res
  simp only [uncurry, Lemma.Link.QueryWorld.branch_ok', bind_ok]
  rw [hdv] at hfrom hnew
  dsimp only at hpre hfrom hsteps
  refine post_bind (HAdd_hAdd _ _) fun k2 hk2 => post_ok.mpr ?_
  have hk2' : k2.val = k.val + 1 := by simpa using hk2
  have hpl := hpre.length_le
  refine ⟨ps2, R2, hst.trans hst2, ?_, hix1, fun y hy => ?_, ?_, by dsimp only; omega⟩
  · dsimp only
    rw [hk2', Nat.succ_mul]; omega
  · rcases hfrom y hy with h | ⟨a, ha, rfl⟩
    · obtain ⟨κ', J, rs', h1, h2⟩ := h3 y h
      exact ⟨κ', J, rs', h1, heapExtends_instance hst2.heap h2⟩
    · obtain ⟨J, ρ, h1, h2, -⟩ := hkids.1 a ha
      exact ⟨_, J, _, h1.reach (planned_of V.setup) V.setup.intake hi, h2⟩
  · dsimp only
    have h7 := hnew.length_eq
    have h8 : globalApps C + globalRows C ≤ g := le_trans (by unfold globalChildren; omega) hg
    rw [hsteps, List.length_append, hk2', Nat.succ_mul]
    omega

/-! ## The reads -/

/-- The widening world over a longer heap. -/
theorem Rested.longer (R : Rest C ctx nodes c S wd heap ps) (he : HeapExtends heap heap')
    (hwf : WfHeap nodes heap') (hsm : CellsSmall heap') : Rest C ctx nodes c S wd heap' ps :=
  ⟨WorldMono.worldRep_mono R.rep he hwf hsm, hwf, R.made, ⟨R.elems.1, fun i r h1 h2 => (R.elems.2.1 i r h1 h2).mono he,
    fun r hr => (R.elems.2.2 r hr).mono he⟩, R.held.mono he.1, R.outs, R.table⟩

/-- What a call of `unit_places` adds. -/
def unitAdds (C : Caps) (g : Nat) : Nat := C.walk * g + 1

/-- **`World::unit_places`** -/
theorem unit_places_owed (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    (hg : globalChildren C units.val.length ≤ g) :
    Post (WorldStorage.unitPlaces wd heap units) fun r =>
      OnErr r.1 (Full (owed c S P rt (b + g) wd heap ps + unitAdds C g)) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2 ps' ∧
          owed c S P rt (b + g) r.2.1 r.2.2 ps' ≤ owed c S P rt (b + g) wd heap ps + unitAdds C g ∧
          GStep nodes wd heap ps r.2.1 r.2.2 ps' := by
  have hbig := usize_big
  have hctx : CtxRep wd.ctx heap c := R.rep.ctx
  have hV := RoomUnit.vEnv_of_rep hctx R.rep.wfCtx V.rep V.setup.planned.hshaped
  have hwe : WfExprs nodes := by rw [← R.rep.nodesEq]; exact R.rep.wfCtx.1.1
  unfold WorldStorage.unitPlaces unitAdds
  obtain ⟨edges, t0, t1, leads, e1, e2, e3, e4, hL⟩ := unit_leads V.setup V.rep hctx R.rep.wfCtx hu
  simp only [eval.query.world.World.try_unit_places,Lemma_irEvalQueryGraphUnitSites.unit_sites,
    e1,e2,Std.bind_assoc,uncurry,bind_ok,QueryWorld.branch_ok',alloc.vec.Vec.deref_mut,lift,e3]
  rw [show ({ slice := t1.slice } : alloc.vec.Vec Bool) = t1 from rfl, e4, bind_ok]
  have hle := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := b + g) wd heap ps
  refine post_bind (post_and (post_spec (Machine.room_spec _)) (eval_storage_room _)) ?_
  rintro r0 ⟨hr0, e0⟩
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · simp only [WorldId.from_err,bind_ok,uncurry]
    refine post_ok.mpr ⟨Full.mono e0 ?_, fun _ h => by cases h⟩
    unfold held at hle
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    omega
  have hcl : heap.cells.val.length ≤ heapRoom := by simpa using hr0
  have hrootn : NatRep wd.ctx.program.root c.prog.root := hV.prog.2.2
  obtain ⟨root, heap1, hmk, hext, hlen1, hwf1, hrootr, hsm⟩ := Machine.make_instance_small
    (Machine.gvInternAt_of hwe) R.wf (by omega) R.rep.small hrootn (.nil R.wf.1 : PathRep heap (0#usize).val [])
  simp only [Lemma_irEvalStepsApplicationBuffer.instance,hmk,uncurry,bind_ok,
    Lemma_irEvalTableIndexBuffer.index,Lemma_irPlanTypingSlot.store,Lemma_irEvalTableIndexBuffer.remember,
    Std.bind_assoc,QueryWorld.branch_ok']
  have R1 := R.longer hext hwf1 hsm
  have h1 : owed c S P rt (b + g) wd heap1 ps ≤ owed c S P rt (b + g) wd heap ps + 1 := by
    unfold owed wideDue held; omega
  refine post_bind (post_spec TableSpec.new_spec) ?_
  rintro kt ⟨hkte, hktw⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v hvv => ?_
  have hvv' : v.val = [root] := by rw [hvv]; simp [alloc.vec.Vec.new]
  have hix0 : Indexed kt [] := ⟨hktw, by simp [hkte], by simp [hkte]⟩
  refine post_bind (post_spec (hix0.insert root 0#usize (by simp) (by simp; omega) (by simp))) ?_
  rintro ⟨x, kt1⟩ hix1
  dsimp only at hix1 ⊢
  refine post_bind (global_walk_owed V R1 hπ (heapExtends_place hext hpi) hm hnl hu hL hg
    (by dsimp only; rw [hvv']; exact hix1) (fun x hx => ?_) (by simp [alloc.vec.Vec.new])) ?_
  · dsimp only at hx
    rw [hvv', List.mem_singleton] at hx
    subst hx
    exact ⟨[], _, [], .root, hrootr⟩
  rintro ⟨r, W2, heap2, gw, ⟨⟩⟩ ⟨e5, h5⟩
  dsimp only at e5 h5 ⊢
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · simp only [WorldId.from_err,bind_ok,uncurry]
    exact post_ok.mpr ⟨Full.mono e5 (by omega), fun _ h => by cases h⟩
  obtain ⟨ps2, R2, h6, hst⟩ := h5 _ rfl
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,QueryWorld.branch_ok']
  refine post_bind (post_true _) fun t _ => post_bind (direct_own_writes _ t) ?_
  rintro ⟨res1,out1,⟨⟩⟩ ⟨marks,yes⟩
  change res1 = _ at yes
  subst res1
  simp only [bind_ok,QueryWorld.branch_ok',Std.bind_assoc]
  refine post_bind (post_true _) fun _ _ => post_bind (direct_edge_writes _ _ out1) ?_
  rintro ⟨res2,out2,⟨⟩⟩ ⟨u,yes⟩
  change res2 = _ at yes
  subst res2
  simp only [uncurry,bind_ok,QueryWorld.branch_ok']
  exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps2, R2, by dsimp only; omega,
    ⟨⟨heapExtends_trans hext hst.heap, hst.wf, hst.ctx, hst.kind, hst.places, hst.ways, hst.finished⟩,
      hst.globals⟩⟩⟩

/-- **`World::keep_globals`** -/
theorem keep_globals_owed (R : Rest C ctx nodes c S wd heap ps) (hkind : wd.kind = .Widening) (d l : Usize)
    (hnew : keyGet wd.globals d.val l.val 0 = none) {out : eval.query.table.IdSet}
    (ho : PlacesOf ps out (GlobalRead (c.widening c.ann) d.val l.val)) :
    Post (WorldStorage.keepGlobals wd d l out) fun r => OnErr r.1 (Full (owed c S P rt b wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → Rest C ctx nodes c S r.2 heap ps ∧ owed c S P rt b r.2 heap ps ≤ owed c S P rt b wd heap ps + 1 ∧
        HStep nodes wd heap ps r.2 heap ps ∧
        ∃ v, Inserted wd.globals (d, l, 0#usize) v (true, r.2.globals) := by
  have hsize : Post (WorldStorage.keepGlobals wd d l out) fun r =>
      OnErr r.1 (Full (owed c S P rt b wd heap ps)) ∧ held r.2 heap ≤ held wd heap + 1 ∧
        ∀ u, r.1 = .Ok u → ∃ v, Inserted wd.globals (d, l, 0#usize) v (true, r.2.globals) := by
    unfold WorldStorage.keepGlobals eval.query.world.World.try_keep_globals
    simp only [Std.bind_assoc]
    refine post_bind (post_and (post_spec (Machine.room_spec _)) (eval_storage_room _)) ?_
    rintro r0 ⟨hr0, h0⟩
    refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
    swap
    · simp only [WorldId.from_err,bind_ok,uncurry]
      refine post_ok.mpr ⟨Full.mono h0 ?_, by dsimp only; omega, fun _ h => by cases h⟩
      have := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := b) wd heap ps
      unfold held at this
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      omega
    have hgl : wd.global_sets.val.length ≤ heapRoom := by simpa using hr0
    have hbig := usize_big
    obtain ⟨⟨hgw, hge⟩, -⟩ := R.rep.globals hkind
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,Std.bind_assoc]
    refine post_bind (post_spec (insert_spec' wd.globals (d, l, 0#usize) _ hgw fun _ => by omega)) ?_
    rintro ⟨fresh, kt⟩ ⟨hins, -⟩
    have hfresh : fresh = true := by
      rcases hins with ⟨h, -⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
      · exact h
      · exfalso
        rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none] at hnew
        exact hnew e he (by simp [keyIs, hek])
    subst hfresh
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Link.WorldStorage.try_copy_eq,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
      Std.bind_assoc]
    refine post_bind (post_true _) fun is _ => post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v hv => ?_
    refine post_ok.mpr ⟨trivial, ?_, fun _ _ => ⟨_, hins⟩⟩
    unfold held
    dsimp only
    rw [hv]
    simp
    omega
  refine post_mono (post_and (post_spec (keep_globals_spec R.rep hkind d l ho)) hsize) ?_
  rintro ⟨r, W1⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  refine ⟨h2, fun u hr => ?_⟩
  have hk := h4 u hr
  subst hr
  obtain ⟨g, s, rfl, hW⟩ := h1
  exact ⟨⟨hW, R.wf, R.made, R.elems, ⟨R.held.same, R.held.prog, R.held.records, R.held.prev, R.held.finished, R.held.named⟩, R.outs, R.table⟩, by
      have e := Nat.add_le_add_right h3 (weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path wd ps [] +
        (P - wd.finished.val.count true) * b)
      refine le_trans (le_of_eq ?_) (e.trans (le_of_eq ?_)) <;> unfold owed wideDue
      · exact Nat.add_assoc _ _ _
      · omega,
    ⟨heapExtends_refl _, R.wf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩, hk⟩

/-- The units that a member may name, and the integers of the numbers that decide whether it names some. -/
def UnitsCap (ctx : eval.context.Ctx) (U : Nat) : Prop :=
  ∀ d l, Post (eval.query.graph.nameable_units ctx d l) fun r =>
    OnErr r (Full U) ∧ ∀ v, r = .Ok v → v.val.length ≤ U

/-- What a step of the walk to the units that a member names adds, when it names at most `U`: there is no walk
when it names none. -/
def walkAdds (C : Caps) (U : Nat) : Nat := if U = 0 then 0 else globalChildren C U

/-- What a call of `global_reads` adds, when a member names at most `U` units. -/
def readsAdds (C : Caps) (U : Nat) : Nat := (if U = 0 then 0 else unitAdds C (walkAdds C U)) + U + 1

/-- The key of a member that a definition has. -/
theorem member_key {D : Definition} {m : MemberDecl} {d l : Nat} (hD : c.prog.definitions[d]? = some D)
    (hm : D.member l = some m) : (d, l, 0) ∈ QueryGraph.memberKeys c.prog.definitions 0 := by
  have hl : m.label = l := by simpa using List.find?_some hm
  simpa [hl] using member_key_at (List.mem_of_find?_eq_some hm) 0 hD

/-- Each global read that a world records is one of a member of the program. -/
def Keyed (c : Ctx) (wd : eval.query.world.World) : Prop :=
  ∀ e ∈ wd.globals.entries.val,
    (e.key.1.val, e.key.2.1.val, e.key.2.2.val) ∈ QueryGraph.memberKeys c.prog.definitions 0

/-- The world records the reads of at most each member. -/
theorem Keyed.length (K : Keyed c wd) (hwf : WfKeyTable wd.globals) :
    wd.globals.entries.val.length ≤ c.prog.memberCount := by
  have h1 := QueryGraph.memberKeys_length c.prog.definitions 0
  unfold Program.memberCount
  rw [← h1, ← List.length_map (f := fun e : eval.table.KeyEntry => (e.key.1.val, e.key.2.1.val, e.key.2.2.val))]
  refine (hwf.1.subperm fun k hk => ?_).length_le
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact K e he

/-- What a world holds and may still add (`owed`), and `a` for each member whose global reads it does not
record yet. -/
noncomputable def owes (c : Ctx) (S : Start) (P : Nat) (rt : Rate) (b a : Nat) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Nat :=
  owed c S P rt b wd heap ps + (c.prog.memberCount - wd.globals.entries.val.length) * a

theorem held_le_owes {a : Nat} (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) :
    held wd heap ≤ owes c S P rt b a wd heap ps :=
  (held_le_owed wd heap ps).trans (Nat.le_add_right _ _)

/-- The reads of a member that the world records now were owed. -/
theorem owes_keep {a : Nat} {d l v : Usize} (K : Keyed c wd) (hwf : WfKeyTable wd'.globals)
    (hmem : ∃ D m, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (hins : Inserted wd.globals (d, l, 0#usize) v (true, wd'.globals))
    (h : owed c S P rt b wd' heap' ps' ≤ owed c S P rt b wd heap ps + a) :
    owes c S P rt b a wd' heap' ps' ≤ owes c S P rt b a wd heap ps ∧ Keyed c wd' := by
  have he : wd'.globals.entries.val = wd.globals.entries.val ++ [{ key := (d, l, 0#usize), value := v }] := by
    rcases hins with ⟨-, -, he⟩ | ⟨h, -⟩
    · exact he
    · cases h
  have K' : Keyed c wd' := by
    intro e hm
    rw [he] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact K e hm
    · rw [List.mem_singleton.mp hm]
      obtain ⟨D, m, hD, hmm⟩ := hmem
      exact member_key hD hmm
  have hl := K'.length hwf
  rw [he, List.length_append, List.length_singleton] at hl
  refine ⟨?_, K'⟩
  unfold owes
  rw [he, List.length_append, List.length_singleton]
  have : (c.prog.memberCount - (wd.globals.entries.val.length + 1)) * a + a ≤
      (c.prog.memberCount - wd.globals.entries.val.length) * a := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- A member whose reads the world does not record yet has its part of what is owed. -/
theorem owes_room {a : Nat} {d l : Usize} (K : Keyed c wd) (hwf : WfKeyTable wd.globals)
    (hmem : ∃ D m, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (hnew : keyGet wd.globals d.val l.val 0 = none) :
    owed c S P rt b wd heap ps + a ≤ owes c S P rt b a wd heap ps := by
  have h1 := QueryGraph.memberKeys_length c.prog.definitions 0
  obtain ⟨D, m, hD, hmm⟩ := hmem
  have hl : wd.globals.entries.val.length + 1 ≤ c.prog.memberCount := by
    unfold Program.memberCount
    rw [← h1, ← List.length_map (f := fun e : eval.table.KeyEntry => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)),
      ← List.length_cons (a := (d.val, l.val, 0))]
    refine ((List.nodup_cons.mpr ⟨fun h => ?_, hwf.1⟩).subperm fun k hk => ?_).length_le
    · obtain ⟨e, he, hk⟩ := List.mem_map.mp h
      rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none] at hnew
      simp only [Prod.mk.injEq] at hk
      exact hnew e he (by simp [keyIs, hk])
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact member_key hD hmm
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
        exact K e he
  unfold owes
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _

/-- **`World::global_reads`**: it walks only for a member whose reads the world does not record yet. -/
theorem global_reads_owed {U : Nat} (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt b)
    (R : Rest C ctx nodes c S wd heap ps) (hkind : wd.kind = .Widening) (K : Keyed c wd) {i : Nat} {Φ : Frame} {d l : Usize}
    {fb : Option Expr} (hπ : ps[i]? = some ⟨Φ, .given l.val fb⟩)
    (hm : Late.MadeP (wide c) c.ann S ⟨Φ, .given l.val fb⟩) (hd : Φ.instance.definition = d.val)
    (hmem : ∃ D m, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    Post (eval.query.world.World.global_reads wd heap d l) fun r =>
      OnErr r.1 (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps)) ∧
        ∀ s, r.1 = .Ok s → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2 ps' ∧
          owes c S P rt (b + walkAdds C U) (readsAdds C U) r.2.1 r.2.2 ps' ≤
            owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps ∧
          HStep nodes wd heap ps r.2.1 r.2.2 ps' ∧ Keyed c r.2.1 ∧
          PlacesOf ps' s (GlobalRead (c.widening c.ann) d.val l.val) := by
  have hbg := hm.1
  have hW := R.rep
  have hV := RoomUnit.vEnv_of_rep hW.ctx hW.wfCtx V.rep V.setup.planned.hshaped
  have hrefl : HStep nodes wd heap ps wd heap ps := ⟨heapExtends_refl _, R.wf, rfl, rfl,
    List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩
  unfold eval.query.world.World.global_reads eval.query.world.World.try_global_reads
  simp only [Std.bind_assoc, WorldStorage.direct_nameable,
    WorldStorage.direct_unit_places, WorldStorage.direct_keep_globals, WorldStorage.try_copy_eq,
    QueryTable.direct_new_ids, uncurry, bind_ok]
  refine post_bind (post_spec (TableSpec.get_spec wd.globals (d, l, 0#usize) (hW.globals hkind).1.1)) ?_
  intro o ho
  cases o with
  | some k =>
    obtain ⟨s, xs, h1, h2, h3, h4⟩ := (hW.globals hkind).2 d.val l.val k.val (by simpa using ho.symm)
    have hs : PlacesOf ps s (GlobalRead (c.widening c.ann) d.val l.val) :=
      ⟨xs, h2, h3, fun ρ => (h4 ρ).symm⟩
    dsimp only
    simp only [HeapSpec.vec_index_ok h1, bind_ok, Std.bind_assoc, uncurry]
    refine post_bind (post_spec (hs.copy hW.placesRoom)) fun s1 hs1 => ?_
    exact post_ok.mpr ⟨trivial, fun s hs => by cases hs; exact ⟨ps, R, Nat.le_refl _, hrefl, K, hs1⟩⟩
  | none =>
  simp only [Std.bind_assoc]
  have hnew : keyGet wd.globals d.val l.val 0 = none := by simpa using ho.symm
  have hone := owes_room (S := S) (P := P) (rt := rt) (b := b + walkAdds C U) (a := readsAdds C U)
    (heap := heap) (ps := ps) K (hW.globals hkind).1.1 hmem hnew
  have hra : readsAdds C U = (if U = 0 then 0 else unitAdds C (walkAdds C U)) + U + 1 := rfl
  refine post_bind (post_and (post_spec (QueryWorld.nameable_units_spec hV d l hmem)) (R.held.same ▸ hU d l)) ?_
  rintro r ⟨hr, e1, hl⟩
  refine post_branch (fun units h => ?_) (fun e h => ?_) <;> subst h
  swap
  · simp only [WorldId.from_err, bind_ok, uncurry]
    exact post_ok.mpr ⟨Full.mono e1 (by omega), fun _ h => by cases h⟩
  have hl := hl units rfl
  replace hr : units.val.map vals3 = if NUGate c.prog c.ann d.val l.val then
    nameableUnits c.prog c.ann d.val l.val else [] := hr
  dsimp only
  by_cases hne : units.val = []
  · have hemp : alloc.vec.Vec.is_empty units = ok true := by simp [alloc.vec.Vec.is_empty, hne]
    rw [hemp, bind_ok, ite_eq_left rfl]
    simp only [Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine post_bind (post_spec idSet_new_spec) fun s0 hs0 => ?_
    have hs : PlacesOf ps s0 (GlobalRead (c.widening c.ann) d.val l.val) :=
      (PlacesOf.empty hs0).congr fun ρ => iff_of_false (no_global hr hne ρ) not_false
    refine post_bind (keep_globals_owed (c := c) (S := S) (P := P) (rt := rt) (b := b + walkAdds C U) R hkind d l hnew hs) ?_
    rintro ⟨r1, W1⟩ ⟨e2, h2⟩
    dsimp only at e2 h2 ⊢
    refine post_branch (fun _ h => ?_) (fun e h => ?_) <;> subst h
    swap
    · simp only [WorldId.from_err, bind_ok, uncurry]
      exact post_ok.mpr ⟨Full.mono e2 (by omega), fun _ h => by cases h⟩
    obtain ⟨h3, h4, h5, _, h6⟩ := h2 _ rfl
    obtain ⟨h7, h8⟩ := owes_keep (heap := heap) (ps := ps) (a := readsAdds C U) K ((h3.rep.globals (h5.kind.trans hkind)).1.1) hmem h6
      (h4.trans (by omega))
    simp only [bind_ok, uncurry]
    exact post_ok.mpr ⟨trivial, fun s hs' => by
      cases hs'; exact ⟨ps, h3, h7, h5, h8, hs⟩⟩
  · have hemp : alloc.vec.Vec.is_empty units = ok false := by
      simp [alloc.vec.Vec.is_empty, hne]
    rw [hemp, bind_ok, ite_eq_right (by simp)]
    simp only [Std.bind_assoc]
    obtain ⟨hgate, hu, hcg⟩ := units_gate hr hne
    have hnl := gate_no_leaf hgate hd (Φ := Φ) (fb := fb)
    obtain ⟨pi, hpiv, hpi⟩ := Lemma.Link.forall₂_getElem?' hW.table.1 hπ
    have hil := (List.getElem?_eq_some_iff.mp hπ).1
    have hpr := hW.placesRoom
    have himax : i ≤ Usize.max := by have := usize_big; omega
    obtain ⟨id, hid⟩ : ∃ id : Usize, id.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
    subst hid
    have hdv : (alloc.vec.Vec.deref units).val = units.val := by simp [alloc.vec.Vec.deref]
    have hU0 : U ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero (by omega))
    rw [ite_eq_right hU0] at hra
    have hg : globalChildren C (alloc.vec.Vec.deref units).val.length ≤ walkAdds C U := by
      rw [hdv]; unfold walkAdds; rw [ite_eq_right hU0]; unfold globalChildren; omega
    refine post_bind (post_and (post_spec (unit_places_spec V.setup V.rep V.step hW hkind R.wf hπ hpi (Late.goodP_whole.mp hbg) hnl hu
      hcg)) (unit_places_owed V R hπ hpi hm hnl hu hg)) ?_
    rintro ⟨r1, W1, heap1⟩ ⟨h1, e2, h2⟩
    dsimp only at h1 e2 h2 ⊢
    refine post_branch (fun out h => ?_) (fun e h => ?_) <;> subst h
    swap
    · simp only [WorldId.from_err, bind_ok, uncurry]
      exact post_ok.mpr ⟨Full.mono e2 (by omega), fun _ h => by cases h⟩
    obtain ⟨ps1, R1, h3, hst1⟩ := h2 _ rfl
    obtain ⟨ps1', hW1, -, hs⟩ := h1
    obtain rfl := places_unique R1.rep.table hW1.table
    simp only [Std.bind_assoc]
    refine post_bind (keep_globals_owed (c := c) (S := S) (P := P) (rt := rt) (b := b + walkAdds C U) R1 (hst1.kind.trans hkind) d l
      (by rw [hst1.globals]; exact hnew) hs) ?_
    rintro ⟨r2, W2⟩ ⟨e4, h4⟩
    dsimp only at e4 h4 ⊢
    refine post_branch (fun _ h => ?_) (fun e h => ?_) <;> subst h
    swap
    · simp only [WorldId.from_err, bind_ok, uncurry]
      exact post_ok.mpr ⟨Full.mono e4 (by omega), fun _ h => by cases h⟩
    obtain ⟨h5, h6, h7, _, h8⟩ := h4 _ rfl
    obtain ⟨h9, h10⟩ := owes_keep (wd := wd) (heap := heap) (ps := ps) (a := readsAdds C U) K
      ((h5.rep.globals (h7.kind.trans (hst1.kind.trans hkind))).1.1) hmem (by rw [← hst1.globals]; exact h8)
      (h6.trans (by omega))
    simp only [bind_ok, uncurry]
    exact post_ok.mpr ⟨trivial, fun s hs' => by
      cases hs'; exact ⟨_, h5, h9, hst1.toHStep.trans h7, h10, hs⟩⟩

end Lemma.Size
