module
public import Proofs.Query.SizeLate
public import Proofs.Query.SizeRules
public import Proofs.Query.DirectRun
public import Proofs.Query.DispatchEquation

public import Proofs.Query.StableStep
public import Proofs.WorksFinite

/-! The sizes of the abstract step of a place in its world (`World::give_reps`, `World::run_astep` and
`try_astep`): each run but the last asks for a place more, so a call has at most one run more than the
places that it adds to those asked for (`Ran`), and these are among the places that the rule may want
(`World.asked`). -/

@[expose] public section

open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Link.QuerySearch (ReadRepsRep RepsAt)

variable {C : Caps} {ctx : eval.context.Ctx}

/-! ## The sets given -/

theorem eval_query_world_World_try_give_rep {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (rs : eval.query.astep.ReadReps) :
    Post (eval.query.world.World.try_give_rep Lemma_irEvalQueryWorldReadBuffer w p rs ()) fun r => Adds C ctx w h 1 r.1 r.2.1 h := by
  rw [Lemma.Link.WorldStorage.provide_eq]
  world_auto

theorem eval_query_world_try_give_reps {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (ps : Slice eval.outcome.Place) (rs : eval.query.astep.ReadReps) :
    Post (eval.query.world.try_give_reps Lemma_irEvalQueryWorldReadBuffer w ps rs ()) fun r =>
      Adds C ctx w h ps.val.length r.1 r.2.1 h := by
  unfold eval.query.world.try_give_reps eval.query.world.try_give_reps_loop
  world_loop (fun (w1, _, _, _, j) => j.val ≤ ps.val.length ∧ Fit C ctx w h (j.val * 1) w1 h)
  rintro ⟨w1, rs1, ⟨⟩, ms, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.try_give_reps_loop.body, Lemma_irEvalQueryWorldReadBuffer,
    Lemma_irPlanTypingSlot, Lemma_irPlanTypingSlot.store, eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, Std.bind_assoc]
  world_auto

/-! ## The runs -/

theorem Aeneas_Std_alloc_vec_Vec_extend_from_slice (v : alloc.vec.Vec eval.outcome.Place)
    (s : Slice eval.outcome.Place) :
    Post (alloc.vec.Vec.extend_from_slice eval.outcome.Place.Insts.CoreCloneClone v s)
      fun r => r.val.length = v.val.length + s.val.length := by
  by_cases h : v.val.length + s.val.length ≤ Usize.max
  · exact post_mono (post_spec (extend_places_spec v s h)) fun r hr => by rw [hr]; simp
  · unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_right (by simpa using h)]
    exact post_fail

/-- The caps of the records of the made places of a world. -/
structure CapsOf (C : Caps) (P I F L T : Nat) : Prop where
  places : P ≤ C.places
  walk : I ≤ C.walk
  insts : F = C.insts
  lists : C.lists = 1
  len : L = C.len
  elems : T ≤ C.elems

variable {w : Late.World} {w₀ : World} {S : Start} {P I N W L K : Nat}
  {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {wd : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- The finished places of a world are made. -/
def MadeAll (w : Late.World) (A : Annotations) (S : Start) (wd : eval.query.world.World)
    (ps : List Place) : Prop :=
  ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → wd.finished.val[i]? = some true → Late.MadeP w A S ρ

theorem MadeAll.move {wd' : eval.query.world.World} {heap' : eval.heap.Heap} {ps' : List Place}
    {j n : Nat} (h : MadeAll w c.ann S wd ps) (hc : WorldCore nodes c w wd heap ps)
    (M : Move nodes c w j wd heap ps wd' heap' ps' n) : MadeAll w c.ann S wd' ps' := by
  intro i ρ hi hf
  rw [M.finished] at hf
  obtain ⟨hil, hf⟩ := WorldId.getElem?_rep_false hf
  rw [hc.finishedLen] at hil
  exact h i ρ (QueryWays.pre_get_lt M.step.places hil hi) hf

theorem MadeAll.of {p : eval.outcome.Place} {ρ : Place} (h : MadeAll w c.ann S wd ps)
    (hf : Finished nodes wd heap ps p) (hp : PlaceRep nodes heap p ρ) : Late.MadeP w c.ann S ρ := by
  obtain ⟨σ, i, hp', hi, hf⟩ := hf
  obtain rfl := Lists.placeFun hp hp'
  exact h i _ hi hf

/-- Distinct made places are at most as many as the world bounds. -/
theorem made_length (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) {gs : List Place}
    (hn : gs.Nodup) (h : ∀ ρ ∈ gs, Late.MadeP w c.ann S ρ) : gs.length ≤ P := by
  rw [← List.toFinset_card_of_nodup hn, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun a ha => hs.made (h a (by simpa using ha))) B.places.1).trans B.places.2

/-- What one run of the abstract step adds. -/
def runLen (C : Caps) (e P N : Nat) : Nat := astepLen C e P N + (C.len + N + C.insts) + 1

theorem astepLen_mono {C : Caps} {e m m' N : Nat} (h : m ≤ m') : astepLen C e m N ≤ astepLen C e m' N := by
  unfold astepLen; omega

/-! ## The places asked for -/

/-- The number of places that the rule of the place of an id asked for. -/
def askedAt (wd : eval.query.world.World) (id : Nat) : Nat :=
  ((wd.asked.val[id]?).map (·.val.length)).getD 0

theorem _root_.Lemma.Ir.Wants.mono {c : Ctx} {Out Out' : Place → Outcome → Prop} {π ρ : Place} (h : Wants c Out π ρ)
    (ho : ∀ r o, Out r o → Out' r o) : Wants c Out' π ρ := by
  cases h with
  | read hs hk hp => exact .read hs hk fun j hj r x h1 h2 => ho _ _ (hp j hj r x h1 h2)
  | element hb hv hl hm => exact .element hb (ho _ _ hv) hl hm
  | pick hx hv hl ht hm => exact .pick hx (ho _ _ hv) hl ht hm
  | key hx hv hl ht hi hk hm =>
    exact .key hx (ho _ _ hv) hl ht (hi.imp id fun ⟨ρ, h1, h2⟩ => ⟨ρ, h1, ho _ _ h2⟩) hk hm

theorem within_made {A : Annotations} (hs : Seen w w₀ A S) {ρ : Place} (hm : Late.MadeP w A S π)
    (hg : Late.GoodP w A ρ) (h : Late.Within w A π ρ) : Late.MadeP w A S ρ :=
  ⟨hg, h _ (Late.madeCheck_world hs.table) hm.2⟩

/-- The places asked for are among those that the rule may want. -/
theorem asked_le (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) {i : Nat}
    (hW : WorldCore nodes c w wd heap ps) (hwf : WfHeap nodes heap) (hπ : ps[i]? = some π)
    (hm : Late.MadeP w c.ann S π)
    (hn : ∀ v : alloc.vec.Vec eval.outcome.Place, wd.asked.val[i]? = some v → v.val.Nodup) :
    askedAt wd i ≤ (w₀.asked c.ann S π).ncard := by
  unfold askedAt
  cases hv : wd.asked.val[i]? with
  | none => exact Nat.zero_le _
  | some v =>
  obtain ⟨ρs, h1, h2⟩ := exists_reps (Q := fun ρ => ρ ∈ w₀.asked c.ann S π) (xs := v.val) fun q hq => by
    obtain ⟨ρ, h3, h4, h5⟩ := hW.asked i v hv q hq
    obtain ⟨h5, h6⟩ := h5 π hπ
    refine ⟨ρ, h3, hs.made (within_made hs hm h4 h5), ?_⟩
    rw [hs.ctx]
    exact h6.mono fun r o h => hs.out h.1 h.2
  have hwe : WfExprs nodes := by rw [← hW.nodesEq]; exact hW.wfCtx.1.1
  have hnd := reps_nodup hwe hwf h1 (hn v hv)
  show v.val.length ≤ _
  rw [h1.length_eq, ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha => h2 a (by simpa using ha)) (B.places.1.subset fun _ h => h.1)

theorem Move.askedAt {i j n : Nat} {wd' : eval.query.world.World} {heap' : eval.heap.Heap}
    {ps' : List Place} (M : Move nodes c w j wd heap ps wd' heap' ps' n) : askedAt wd i ≤ askedAt wd' i := by
  unfold Size.askedAt
  cases hv : wd.asked.val[i]? with
  | none => exact Nat.zero_le _
  | some v =>
    obtain ⟨v', h1, h2⟩ := M.grown i v hv
    rw [h1]
    exact h2

/-- A call that does not stop keeps the places asked for. -/
theorem post_askedAt {T : Type} {i : Nat} {wd' : eval.query.world.World} {heap' : eval.heap.Heap}
    {r : core.result.Result T eval.query.table.Halt} {Q : T → List Place → Prop}
    (h : WorldEnsure.Post nodes c w R E i π wd heap ps r wd' heap' Q) (hr : ∀ s, r ≠ .Err (.Stop s)) :
    askedAt wd i ≤ askedAt wd' i := by
  cases r with
  | Ok t => obtain ⟨_, _, M, -⟩ := h; exact Move.askedAt M
  | Err e =>
  cases e with
  | Need q => obtain ⟨_, _, M, -⟩ := h; exact Move.askedAt M
  | Stop s => exact absurd rfl (hr s)

/-- A call for the place of `id` adds at most `k`, and `J` for each place more that its rule asks for, of at
most `q`. -/
def Ran (C : Caps) (ctx : eval.context.Ctx) (q J id : Nat) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (k : Nat) {T : Type} (r : core.result.Result T eval.query.table.Halt)
    (wd' : eval.query.world.World) (heap' : eval.heap.Heap) : Prop :=
  ∃ d, askedAt wd id + d ≤ q ∧ Adds C ctx wd heap (k + d * J) r wd' heap' ∧
    ((∀ s, r ≠ .Err (.Stop s)) → askedAt wd id + d ≤ askedAt wd' id)

/-- A run pays only for candidate sets of places that its rule can ask for. -/
theorem asked_runLen (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    (B : Bounds w₀ c.ann S P I N W L K) (e : Nat) (π : Place) :
    runLen { C with insts := askedInstances w₀ c.ann S π } e P N ≤ runLen C e P N := by
  have le := (askedInstances_le B π).trans hC.insts.le
  unfold runLen
  rw [astepLen_excess C e P N _ le]
  dsimp only
  omega

/-- One run of `World::run_astep`. -/
theorem run_body (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) {known : eval.paths.Followed}
    (hk : KnownOk nodes heap w π known) (hmet : known.met.val.length ≤ P)
    {W1 : eval.query.world.World} {heap1 : eval.heap.Heap}
    (hw : Held C ctx W1 heap1) {rr1 : eval.query.astep.ReadReps} {out : Option eval.query.astep.AResult}
    (h1 : Run nodes c w R E id.val π wd heap ps known W1 heap1 rr1 out) :
    Post (eval.query.world.run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi W1 heap1 () rr1 out) fun r =>
      match r with
      | .done r => Adds C ctx W1 heap1 (runLen { C with insts := askedInstances w₀ c.ann S π } e P N) r.1 r.2.1 r.2.2.1
      | .cont x => Fit C ctx W1 heap1 (runLen { C with insts := askedInstances w₀ c.ann S π } e P N) x.1 x.2.1 := by
  have hbig := usize_big
  have hpr := A.known.core.placesRoom
  obtain ⟨ps1, n, gv, v, M1, K1, -, hfit, hv, hvr, hR, hgv, hfo, -⟩ := h1
  have A1 := A.next M1 K1
  have hM1 := hM.move A.known.core M1
  have hgl := given_length A M1 hvr hR.1.2.1 (K1.asked v hv).2
  have hgm : ∀ ρ ∈ gv, Late.MadeP w c.ann S ρ := fun ρ hρ => by
    obtain ⟨p, hp, hr⟩ := mem_of_rep hvr hρ
    exact hM1.of ((K1.asked v hv).2 p hp) hr
  have hn := A1.known.core.nodesEq
  have hcx := hw.same
  have P1 := repsAt_of hS hrep hδ A1 hfit hR hgv (by omega)
  have hwf := A1.known.wf
  have hl : RepsIn C heap1.cells.val rr1 := fun r hr => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    obtain ⟨ρ, hρ, hrr⟩ := Lemma.Ir.forall₂_getElem? hR.2 hj
    have hρ' := List.mem_of_getElem? hρ
    have := rep_caps hS.fam hs B hwf (hgm ρ hρ') (hgv ρ hρ').1 hrr
    unfold RepCap
    rw [hC.lists, ← hC.len, ← hC.insts]
    exact this
  have hstep : Post (eval.query.astep.abstract_step W1.ctx heap1 rr1 pi
      (alloc.vec.Vec.new eval.outcome.Place))
      (RuleSize heap1 (alloc.vec.Vec.new eval.outcome.Place) (astepLen { C with insts := askedInstances w₀ c.ann S π } e P N)
        (C.len + N + askedInstances w₀ c.ann S π)) := by
    have hbig4 : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨b, hie, hb⟩ := spec_imp_exists
      (is_element_spec (ctx := W1.ctx) hn hwf A1.rep)
    cases b with
    | true =>
      rw [Lemma.Link.QueryLists.dispatch_eq]
      unfold Lemma.Link.QueryLists.stepView
      rw [hie, bind_ok]
      simp only [↓reduceIte]
      exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ => post_ok.mpr
        ⟨(Grew.refl _).mono (Nat.zero_le _), trivial, Nat.le_add_right _ _⟩
    | false =>
      have hel : ¬ π.IsElement := fun h => by simpa using hb.mpr h
      have T : StepAt w w₀ c.ann S W1.ctx rr1 heap1 gv R pi π N W L K :=
        { world := hS.qworld A1.known.table
          reps := P1
          place := by
            have := QueryAStep.placeAt_of_good (ctx := W1.ctx) hS.fam.hyp (by rw [hn]; exact A1.rep) A1.good hel
            exact this
          known := by rw [hn, hfo]; exact hk.mono M1.step.heap
          seen := hs
          made := hm
          sets := hgm
          bounds := B.toRuleBounds }
      have asked : ∀ ρ ∈ gv, ρ ∈ w₀.asked c.ann S π := by
        intro ρ hρ
        obtain ⟨p,hp,rep⟩ := mem_of_rep hvr hρ
        obtain ⟨σ,rep',-,read⟩ := K1.core.asked id.val v hv p hp
        obtain rfl := Lists.placeFun rep rep'
        have want := (read π (QueryWays.pre_get M1.step.places A.at_)).2
        refine ⟨hs.made (hgm _ hρ),?_⟩
        rw [hs.ctx]
        exact want.mono fun r o h => hs.out h.1 h.2
      have le := T.gathered_le_asked B asked
      refine post_mono (T.gathered_size (e := e) (Nat.le_of_eq hC.lists) hw.cap hl
        (by unfold WorldEnsure.Fit at hfit; omega) (by simp [alloc.vec.Vec.new])
        fun nd hnd => ?_) fun r hr =>
          hr.mono ((astepLen_instances C _ _ _ le).trans
            (astepLen_mono (by rw [hfo]; exact hmet))) (Nat.add_le_add_left le _)
      have hg := hS.ctx ▸ Works.good_hasExpr A1.good.1
      exact he _ nd _ (hn ▸ hnd) A1.rep.2 hg
  have hlen0 : (alloc.vec.Vec.new eval.outcome.Place).val.length = 0 := by simp [alloc.vec.Vec.new]
  unfold RuleSize at hstep
  rw [hlen0] at hstep
  unfold runLen
  dsimp only
  generalize astepLen { C with insts := askedInstances w₀ c.ann S π } e P N = k1 at hstep ⊢
  generalize C.len + N + askedInstances w₀ c.ann S π = k2 at hstep ⊢
  clear P1 hl hgm hgl hM1 A1 hgv hR hvr hv K1 M1 A hk hM hm he hC B hs hS hrep hδ
  simp only [eval.query.world.run_astep_loop.body]
  cases out with
  | some t =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact post_ok.mpr ⟨trivial, .refl hw _⟩
  | none =>
  simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
  simp only [
    Lemma_irEvalQueryAstepDispatchBuffer.dispatch, Std.bind_assoc, bind_ok, uncurry]
  refine post_ok_bind (post_bind hstep ?_)
  rintro ⟨r, heap2, more⟩ ⟨hg, hr, hl⟩
  dsimp only [uncurry] at hg hr hl ⊢
  have hp := hg.cells
  have hz := hg.size
  have give := fun w hw ps rs => eval_query_world_try_give_reps (C := C) (ctx := ctx) (w := w)
    (h := heap2) hw ps rs
  have hw2 := hw.mono hp
  have push := fun x => post_mono (Aeneas_Std_alloc_vec_Vec_push
    (alloc.vec.Vec.new eval.outcome.Place) x) (Q := fun v => v.val.length = 1) fun v hv => by
      rw [hv, vec_new]; rfl
  clear hstep hg
  simp only [Lemma_irEvalQueryWorldReadBuffer, Lemma_irPlanTypingSlot, Lemma_irPlanTypingSlot.store,
    Lemma_irEvalQueryWorldRunBuffer.extend_places, Lemma_irEvalQueryWorldRunBuffer.snapshot,
    eval.query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc,
    uncurry, bind_ok]
  size_walk
  all_goals size_end

/-- The places given are those asked for, which the rule may want. -/
theorem run_given (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    {known : eval.paths.Followed} {W1 : eval.query.world.World} {heap1 : eval.heap.Heap}
    {rr1 : eval.query.astep.ReadReps} {out : Option eval.query.astep.AResult}
    (h1 : Run nodes c w R E id.val π wd heap ps known W1 heap1 rr1 out) :
    rr1.places.val.length ≤ ps.length ∧ rr1.places.val.length = askedAt W1 id.val ∧
      askedAt W1 id.val ≤ (w₀.asked c.ann S π).ncard := by
  obtain ⟨ps1, n, gv, v, M1, K1, -, -, hv, hvr, hR, -, -, -⟩ := h1
  have hl : rr1.places.val.length = gv.length := hR.1.1.length_eq
  refine ⟨hl ▸ given_length A M1 hvr hR.1.2.1 (K1.asked v hv).2, ?_, ?_⟩
  · rw [hl, ← hvr.length_eq]; simp [askedAt, hv]
  · exact asked_le hs B K1.core K1.wf (QueryWays.pre_get M1.step.places A.at_) hm fun v hv => (K1.asked v hv).1

/-- A run goes on from where it is. -/
theorem run_restart (A : At nodes c w R E id.val π pi wd heap ps) {known : eval.paths.Followed}
    (hk : KnownOk nodes heap w π known) {W1 : eval.query.world.World} {heap1 : eval.heap.Heap}
    {rr1 : eval.query.astep.ReadReps} {out : Option eval.query.astep.AResult}
    (h1 : Run nodes c w R E id.val π wd heap ps known W1 heap1 rr1 out) :
    ∃ ps1, At nodes c w R E id.val π pi W1 heap1 ps1 ∧ KnownOk nodes heap1 w π known ∧
      Run nodes c w R E id.val π W1 heap1 ps1 known W1 heap1 rr1 out := by
  obtain ⟨ps1, n, gv, v, M1, K1, -, h⟩ := h1
  exact ⟨ps1, A.next M1 K1, hk.mono M1.step.heap, ps1, 0, gv, v, Move.refl K1.core K1.wf _, K1, rfl, h⟩

/-- **`World::run_astep`** adds what one run adds for each place more that it asks for, and once more. -/
theorem run_astep_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known) (hmet : known.met.val.length ≤ P)
    {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} (hw : Held C ctx W1 heap1)
    {rr : eval.query.astep.ReadReps}
    (h0 : Run nodes c w R E id.val π wd heap ps known W1 heap1 rr none) :
    Post (eval.query.world.run_astep Lemma_irEvalQueryWorldRunBuffer W1 heap1 id pi rr ()) fun r =>
      Ran C ctx (w₀.asked c.ann S π).ncard (runLen { C with insts := askedInstances w₀ c.ann S π } e P N) id.val W1 heap1
        (runLen { C with insts := askedInstances w₀ c.ann S π } e P N)
        r.1 r.2.1 r.2.2.1 := by
  obtain ⟨-, l0, -⟩ := run_given hs B A hm h0
  unfold eval.query.world.run_astep eval.query.world.run_astep_loop
  refine post_loop (fun x => Run nodes c w R E id.val π wd heap ps known x.1 x.2.1 x.2.2.2.1 x.2.2.2.2 ∧
    askedAt W1 id.val ≤ x.2.2.2.1.places.val.length ∧
    ∃ i, i + askedAt W1 id.val ≤ x.2.2.2.1.places.val.length + (if x.2.2.2.2.isNone then 0 else 1) ∧
      Fit C ctx W1 heap1 (i * runLen { C with insts := askedInstances w₀ c.ann S π } e P N) x.1 x.2.1)
    ⟨h0, l0.ge, 0, by dsimp only; omega, .refl hw _⟩ ?_
  rintro ⟨W2, heap2, ⟨⟩, rr2, out⟩ ⟨h1, hge, i, hi, hf⟩
  obtain ⟨l1, l2, l3⟩ := run_given hs B A hm h1
  dsimp only at l1 l2 l3 hi hge hf ⊢
  cases out with
  | some t =>
    simp only [eval.query.world.run_astep_loop.body, core.option.Option.is_none,
      Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    refine post_ok.mpr ⟨i - 1, by omega, ⟨trivial, ?_⟩, fun _ => by dsimp only; omega⟩
    rw [Nat.add_comm, ← Nat.succ_mul]
    exact hf.all (by omega)
  | none =>
  simp only [Option.isNone_none, ↓reduceIte, Nat.add_zero] at hi
  obtain ⟨ps2, A2, hk2, h2⟩ := run_restart A hk h1
  refine post_mono (post_and (post_and (post_spec (run_body_spec hS hrep hδ A hcut hk h1))
    (post_spec (run_body_spec hS hrep hδ A2 hcut hk2 h2)))
    (run_body hS hrep hδ hs B hC he A hm hM hk hmet hf.caps h1)) ?_
  rintro (⟨W3, heap3, ⟨⟩, rr3, out3⟩ | ⟨r, W3, heap3, ⟨⟩⟩) ⟨⟨a, a2⟩, b⟩
  · obtain ⟨h3, hlt⟩ := a
    dsimp only at h3 hlt b ⊢
    obtain ⟨l4, -, -⟩ := run_given hs B A hm h3
    unfold left at hlt
    refine ⟨h3, ?_, i + 1, ?_, hf.round b rfl⟩ <;> cases out3 <;> simp at hlt ⊢ <;> omega
  · refine ⟨i, by omega, ?_, fun hr => ?_⟩
    · rw [Nat.add_comm, ← Nat.succ_mul]
      exact ⟨b.1.mono fun h => h.round hf.size (Nat.lt_succ_self _), hf.round b.2 rfl⟩
    · have := post_askedAt a2 hr
      dsimp only at this ⊢
      omega

/-- What the abstract step of a made place reads is made. -/
theorem reads_made (F : FamWorld w c.ann) (hs : Seen w w₀ c.ann S) (hm : Late.MadeP w c.ann S π)
    {D : ARep} {sr : List Place} (h : StepHyp w π D sr) : ∀ ρ ∈ sr, Late.MadeP w c.ann S ρ := by
  intro ρ hρ
  obtain ⟨M, rs, o, h1, h2, h3⟩ := h.choose_spec.2.2.2.2.1 ρ hρ
  exact (Late.kept_of F.ranked hs.table).read hm (mayReadOwn_mayRead (.step h1 h2 h3))

/-- **`try_astep`**. -/
theorem astep_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) (hfit : WorldEnsure.Fit heap 0) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known) (hmet : known.met.val.length ≤ P)
    (hw : Held C ctx wd heap) :
    Post (Lemma.Link.WorldStorage.runStep wd heap id pi known) fun r =>
      Ran C ctx (w₀.asked c.ann S π).ncard (runLen { C with insts := askedInstances w₀ c.ann S π } e P N) id.val wd heap
        (P + runLen { C with insts := askedInstances w₀ c.ann S π } e P N)
        r.1 r.2.1 r.2.2 ∧ OnOk r.1 fun t => t.reads.val.length ≤ P := by
  unfold Lemma.Link.WorldStorage.runStep
  simp only [eval.query.world.try_astep, Lemma_irEvalQueryWorldRunBuffer,
    Lemma_irEvalQueryWorldRunBuffer.start_reads, Lemma_irEvalQueryWorldRunBuffer.snapshot,
    eval.query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc, uncurry, bind_ok]
  refine post_bind (post_spec (with_followed_spec nodes heap R known)) ?_
  rintro rr ⟨hrr, rfl⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun v hv => ?_
  have hvl : v.val.length ≤ P := by
    obtain ⟨hvnd, hvf⟩ := A.known.asked v hv
    obtain ⟨gv, hvr, -⟩ := exists_reps (A.known.core.asked id.val v hv)
    rw [hvr.length_eq]
    refine made_length hs B (reps_nodup A.exprs A.known.wf hvr hvnd) fun ρ hρ => ?_
    obtain ⟨p, hp, hr⟩ := mem_of_rep hvr hρ
    exact hM.of (hvf p hp) hr
  refine post_bind (alloc_slice_Slice_to_vec _ _ fun _ => rfl) fun asked has => ?_
  have has : (alloc.vec.Vec.deref asked).val = v.val := by rw [Lemma.Proofs.deref_val, has, Lemma.Proofs.deref_val]
  refine post_bind (post_and (post_spec (give_first_spec A hfit hv has hrr))
    (eval_query_world_try_give_reps hw _ _)) ?_
  rintro ⟨r, W1, rr1, ⟨⟩⟩ ⟨h1, h2, h3⟩
  rw [has] at h2 h3
  dsimp only [uncurry] at h1 h2 h3 ⊢
  have h3' := h3.mono hvl
  have h0 := asked_le hs B A.known.core A.known.wf A.at_ hm fun v hv => (A.known.asked v hv).1
  refine post_branch (fun ms hr => ?_) (fun e hr => ?_) <;> subst hr
  all_goals simp only [Std.bind_assoc]
  · refine post_bind (post_true _) fun b _ => ?_
    split
    · refine post_bind (post_and (post_spec (run_astep_spec hS hrep hδ A hcut hk h1.2))
        (run_astep_size hS hrep hδ hs B hC he A hm hM hcut hk hmet h3'.caps h1.2)) ?_
      rintro ⟨r, W2, heap2, ⟨⟩⟩ ⟨a, d, d1, ⟨b1, b2⟩, d2⟩
      apply post_ok.mpr
      dsimp only at a b1 b2 d2 ⊢
      obtain ⟨ps1, n1, gv1, v1, M1, -⟩ := h1.2
      have hge := Move.askedAt (i := id.val) M1
      refine ⟨⟨d, by omega, ⟨b1.mono fun h => h.mono (by have := h3'.size; omega),
        (h3'.trans b2).mono (by omega)⟩, fun h => by have := d2 h; omega⟩, ?_⟩
      cases r with
      | Err e => trivial
      | Ok t =>
        obtain ⟨-, -, -, -, D, sr, -, a1, a2, a3⟩ := a
        show t.reads.val.length ≤ P
        rw [a1.length_eq]
        exact made_length hs B a2 (reads_made hS.fam hs hm a3)
    · simp only [Std.bind_assoc]
      refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
        post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_fail_bind
  · apply post_residual
    simp only [bind_ok,uncurry]
    refine post_ok.mpr ⟨⟨0, by omega, ⟨StopOf.mono h2 fun h => h.mono (by omega),
      h3'.mono (by omega)⟩, fun hr => ?_⟩, trivial⟩
    cases e with
    | Need q => exact h1.elim
    | Stop s => exact absurd rfl (hr s)

/-- What the rule of a place from the sets that it reads adds. -/
def stepOfLen (C : Caps) (e P N : Nat) : Nat := P + runLen C e P N + 1

/-- **`World::step_of`**. -/
theorem step_of_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) (hfit : WorldEnsure.Fit heap 0) {known : eval.paths.Followed}
    (hk : KnownOk nodes heap w π known) (hmet : known.met.val.length ≤ P)
    (hw : Held C ctx wd heap)
    (price : { n : Nat // runLen { C with insts := askedInstances w₀ c.ann S π } e P N ≤ n }) :
    Post (Lemma.Link.WorldStorage.directStep wd heap id pi known) fun r =>
      Ran C ctx (w₀.asked c.ann S π).ncard price.val id.val wd heap (stepOfLen C e P N)
        r.1 r.2.1 r.2.2 ∧ OnOk r.1 fun t => t.reads.val.length ≤ P + C.insts + 1 := by
  rw [Lemma.Link.WorldStorage.step_eq]
  unfold stepOfLen
  refine post_bind (post_and (post_spec (late_operand_spec hS A))
    (Link_WorldStorage_directOperand hw pi)) ?_
  rintro ⟨r, W1⟩ ⟨h1, ⟨h2, h3⟩, h4⟩
  dsimp only [uncurry] at h1 h2 h3 h4 ⊢
  have h0 := asked_le hs B A.known.core A.known.wf A.at_ hm fun v hv => (A.known.asked v hv).1
  have hge := post_askedAt h1
  cases r with
  | Err e => exact post_ok.mpr ⟨⟨0, by omega, ⟨StopOf.mono h2 fun h => h.mono (by omega),
      h3.mono (by omega)⟩, fun hr => hge fun s h => hr s (by cases h; rfl)⟩, trivial⟩
  | Ok o =>
  replace hge := hge fun s h => by cases h
  obtain ⟨ps1, n, M1, K1, ho⟩ := h1
  have A1 := A.next M1 K1
  cases o with
  | none =>
    refine post_mono (astep_size hS hrep hδ hs B hC he A1 hm (hM.move A.known.core M1) hfit
      (fun e l ds ty he hc => ?_) hk hmet h3.caps) ?_
    · obtain ⟨h1, h2⟩ := ho hc.1 e l ds ty he
      refine not_cutAt_of_not_top hS.fam (fun hp => ?_) hc
      rw [(Lemma.Ir.AbsStep.rep_isTop h2).mpr hp] at h1
      cases h1
    · rintro r ⟨⟨d0, d1, ⟨a, b⟩, d2⟩, d⟩
      have cost := asked_runLen hC B e π
      have extra := Nat.mul_le_mul_left d0 price.property
      refine ⟨⟨d0, by omega, ⟨a.mono fun h => h.mono (by have := h3.size; omega),
        (h3.trans b).mono (by omega)⟩, fun h => by have := d2 h; omega⟩, ?_⟩
      obtain ⟨r, r2⟩ := r
      cases r with
      | Ok t => exact Nat.le_trans (m := P) d (by omega)
      | Err e => trivial
  | some t =>
    obtain ⟨op, l, orep⟩ := t
    have budget : 2 * C.insts + 1 ≤ runLen C e P N := by unfold runLen astepLen; omega
    refine post_bind (post_and (post_spec (late_project_spec hS A1 hfit ho))
      (eval_query_world_World_late_project h3.caps op l orep h4)) ?_
    rintro ⟨r,t,h,⟨⟩⟩ ⟨a1, ⟨a, b⟩, d⟩
    apply post_ok.mpr
    refine ⟨⟨0, by omega, ⟨a.mono fun h => h.mono (by have := h3.size; omega), (h3.trans b).mono (by omega)⟩,
      fun h => hge.trans (post_askedAt a1 h)⟩, ?_⟩
    cases r with
    | Ok t => exact Nat.le_trans (m := 1 + C.insts) d (by omega)
    | Err e => trivial

/-! Uniform specializations preserve the existing bounds and callers. -/

theorem step_of_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) (hfit : WorldEnsure.Fit heap 0) {known : eval.paths.Followed}
    (hk : KnownOk nodes heap w π known) (hmet : known.met.val.length ≤ P)
    (hw : Held C ctx wd heap) :
    Post (Lemma.Link.WorldStorage.directStep wd heap id pi known) fun r =>
      Ran C ctx (w₀.asked c.ann S π).ncard (runLen C e P N) id.val wd heap (stepOfLen C e P N)
        r.1 r.2.1 r.2.2 ∧ OnOk r.1 fun t => t.reads.val.length ≤ P + C.insts + 1 :=
  step_of_size_priced hS hrep hδ hs B hC he A hm hM hfit hk hmet hw
    ⟨runLen C e P N, asked_runLen hC B e π⟩

end Lemma.Size
