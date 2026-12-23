module
public import Proofs.Query.DirectRun
public import Proofs.Query.DirectRecords

public import Proofs.Query.WorldAStep
public import Proofs.Query.ComputeDefs
public import Proofs.Query.RuleUnsettled

/-! **`World::run_astep` and `try_astep`** (`world.rs`): the abstract step run over the sets of
outcomes given, with more sets after each run that needs places. The places given are distinct and
finished, so there are at most as many runs as places. -/

@[expose] public section

open Classical

open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.QuerySearch (ReadRepsRep repLen partsLen RepsAt)
open Lemma.Link.QueryAStep (AStepPost abstract_step_spec qWorld_widening stepHyp_of_sets)

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## Lists of places -/

theorem places_nodup {xs : List eval.outcome.Place} {ys : List Place}
    (h : List.Forall₂ (PlaceRep nodes heap) xs ys) (hnd : ys.Nodup) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons x y xs ys hr t ih =>
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hx => ?_, ih hnd'⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    obtain ⟨y', hy', hr'⟩ := Lemma.Ir.forall₂_getElem? t hk
    cases Lists.placeFun hr hr'
    exact hy (List.mem_of_getElem? hy')

theorem reps_nodup (hwe : WfExprs nodes) (hw : WfHeap nodes heap) {xs : List eval.outcome.Place}
    {ys : List Place} (h : List.Forall₂ (PlaceRep nodes heap) xs ys) (hnd : xs.Nodup) :
    ys.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons x y xs ys hr t ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hy => ?_, ih hnd'⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    obtain ⟨x', hx', hr'⟩ := Lemma.Link.forall₂_getElem?' t hk
    obtain ⟨hf, he⟩ := Machine.placeRep_inj hwe hw hr hr'
    have e : x = x' := place_ext (by rw [hf]) (by rw [he])
    subst e
    exact hx (List.mem_of_getElem? hx')

theorem exists_reps {Q : Place → Prop} :
    ∀ {xs : List eval.outcome.Place}, (∀ p ∈ xs, ∃ ρ, PlaceRep nodes heap p ρ ∧ Q ρ) →
      ∃ ys, List.Forall₂ (PlaceRep nodes heap) xs ys ∧ ∀ ρ ∈ ys, Q ρ
  | [], _ => ⟨[], .nil, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨ρ, hρ, hq⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hq'⟩ := exists_reps (xs := xs) fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact ⟨ρ :: ys, .cons hρ hys, List.forall_mem_cons.mpr ⟨hq, hq'⟩⟩

theorem rep_of_mem {xs : List eval.outcome.Place} {ys : List Place}
    (h : List.Forall₂ (PlaceRep nodes heap) xs ys) {p : eval.outcome.Place} (hp : p ∈ xs) :
    ∃ ρ ∈ ys, PlaceRep nodes heap p ρ := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
  obtain ⟨y, hy, hr⟩ := Lemma.Ir.forall₂_getElem? h hk
  exact ⟨y, List.mem_of_getElem? hy, hr⟩

theorem mem_of_rep {xs : List eval.outcome.Place} {ys : List Place}
    (h : List.Forall₂ (PlaceRep nodes heap) xs ys) {ρ : Place} (hρ : ρ ∈ ys) :
    ∃ p ∈ xs, PlaceRep nodes heap p ρ := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hρ
  obtain ⟨y, hy, hr⟩ := Lemma.Link.forall₂_getElem?' h hk
  exact ⟨y, List.mem_of_getElem? hy, hr⟩

theorem nodup_sub_length {xs ys : List Place} (hn : xs.Nodup) (h : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := (hn.subperm h).length_le

/-- The ids of a rep are cells of the heap, each once in its part. -/
theorem repLen_le {r : eval.query.table.Rep} {B : ARep} (h : RepRep nodes heap r B) :
    repLen r ≤ 3 * heap.cells.val.length := by
  have hset : ∀ {β : Type} {s : eval.query.table.IdSet} {g : Nat → β → Prop} {l : List β}
      {xs : List Nat}, IdSetRep s xs → List.Forall₂ g xs l →
      (∀ i b, g i b → i < heap.cells.val.length) →
      s.items.val.length ≤ heap.cells.val.length := by
    intro β s g l xs hs hf hg
    rw [idSetRep_length hs]
    refine nodup_lt_length hs.2.1 fun x hx => ?_
    clear hs
    induction hf with
    | nil => simp at hx
    | cons h1 _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg _ _ h1
      · exact ih hx
  have hparts : ∀ {p : eval.query.table.Parts} {P : AParts}, PartsRep nodes heap p P →
      partsLen p ≤ 3 * heap.cells.val.length := by
    rintro p P ⟨⟨ls, h1, h2⟩, ⟨is, h3, h4⟩, ⟨os, h5, h6⟩⟩
    have a1 := hset h1 h2 fun _ _ h => Lemma.Link.ValueRep.lt h
    have a2 := hset h3 h4 fun _ _ h => Lemma.Link.ValueRep.lt h
    have a3 := hset h5 h6 fun _ _ h => Lemma.Link.ValueRep.lt h
    unfold partsLen
    omega
  cases r <;> cases B <;> simp only [RepRep] at h
  · exact hparts h
  · simp [repLen]
  · exact hparts h.2

theorem KnownOk.mono {w : Late.World} {heap' : eval.heap.Heap} {f : eval.paths.Followed}
    (h : KnownOk nodes heap w π f) (he : HeapExtends heap heap') : KnownOk nodes heap' w π f :=
  ⟨fun Φ l fb rv D m h1 h2 h3 h4 h5 => (h.1 Φ l fb rv D m h1 h2 h3 h4 h5).mono he, h.2⟩

/-! ## A run -/

/-- The sets given of `gv`, of finished places, as the abstract step reads them. -/
theorem repsAt_of (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) {rr : eval.query.astep.ReadReps}
    {gv : List Place} (hR : ReadRepsRep nodes heap rr gv R)
    (hgv : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ) ∧ Late.GoodP w c.ann ρ)
    (hlen : gv.length ≤ Usize.max / 4) : RepsAt w c.ann ⟨W.ctx, rr⟩ heap gv R :=
  { env := ⟨hS.fam, by rw [hS.ctx], by rw [hS.ctx]; exact hrep, by rw [hS.ctx]; exact hδ,
      A.known.core.ctx, A.known.core.wfCtx, A.known.core.small⟩
    rows := hS.fixed
    reps := by rw [A.known.core.nodesEq]; exact hR
    recs := fun ρ h => (hgv ρ h).1
    goods := fun ρ h => (hgv ρ h).2
    repLen := fun x hx => by
      have hbig := usize_big
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      obtain ⟨ρ, -, hr⟩ := Lemma.Ir.forall₂_getElem? hR.2 hk
      have := repLen_le hr
      unfold Fit at hfit
      omega
    psLen := hlen }

/-- The abstract step over the sets given of `gv`, of finished places. -/
theorem astep_run (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) {rr : eval.query.astep.ReadReps}
    {gv : List Place} (hR : ReadRepsRep nodes heap rr gv R)
    (hgv : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ) ∧ Late.GoodP w c.ann ρ)
    (hlen : gv.length ≤ Usize.max / 4)
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π rr.followed)
    (more : alloc.vec.Vec eval.outcome.Place) (hmore : more.val.length ≤ heapRoom) :
    eval.query.astep.abstract_step W.ctx heap rr pi more ⦃ r =>
      AStepPost nodes w c.ann heap gv π more r ⦄ := by
  have hn := A.known.core.nodesEq
  have h := abstract_step_spec (hS.qworld A.known.table) (repsAt_of hS hrep hδ A hfit hR hgv hlen)
    (place := pi) (π := π) (by rw [hn]; exact A.rep)
    A.good (by rw [hn]; exact hk) hcut hfit hmore
  rwa [hn] at h

/-- The result of the abstract step, as `compute` takes it. -/
def RunOk (nodes : List ir.program.Node) (w : Late.World) (π : Place) (heap : eval.heap.Heap)
    (t : eval.query.astep.AResult) : Prop :=
  ∃ C sr, RepRep nodes heap t.rep C ∧ List.Forall₂ (PlaceRep nodes heap) t.reads.val sr ∧
    sr.Nodup ∧ StepHyp w π C sr

/-- Where `run_astep` is: the sets given are those of the places asked for at `π`. -/
def Run (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec) (id : Nat) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (known : eval.paths.Followed) (W1 : eval.query.world.World) (heap1 : eval.heap.Heap)
    (rr : eval.query.astep.ReadReps) (out : Option eval.query.astep.AResult) : Prop :=
  ∃ ps1 n gv v, Move nodes c w id W heap ps W1 heap1 ps1 n ∧ Known nodes c w R E id W1 heap1 ps1 ∧
    n = 0 ∧ Fit heap1 0 ∧ W1.asked.val[id]? = some v ∧ List.Forall₂ (PlaceRep nodes heap1) v.val gv ∧
    ReadRepsRep nodes heap1 rr gv R ∧
    (∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ) ∧ Late.GoodP w c.ann ρ) ∧
    rr.followed = known ∧ ∀ t, out = some t → RunOk nodes w π heap1 t

/-- The places given are places that the world had when the rule began. -/
theorem given_length (A : At nodes c w R E id.val π pi W heap ps) {W1 : eval.query.world.World}
    {heap1 : eval.heap.Heap} {ps1 : List Place} {n : Nat}
    (M : Move nodes c w id.val W heap ps W1 heap1 ps1 n) {v : List eval.outcome.Place}
    {gv : List Place} (hv : List.Forall₂ (PlaceRep nodes heap1) v gv) (hnd : gv.Nodup)
    (hf : ∀ p ∈ v, Finished nodes W1 heap1 ps1 p) : gv.length ≤ ps.length :=
  nodup_sub_length hnd fun ρ hρ => by
    obtain ⟨p, hp, hr⟩ := mem_of_rep hv hρ
    exact (hf p hp).old M A.known.core hr

/-- What is left to run: the places not given yet, and the step itself. -/
def left (ps : List Place) (rr : eval.query.astep.ReadReps) (out : Option eval.query.astep.AResult) :
    Nat := 2 * (ps.length - rr.places.val.length) + if out.isNone then 1 else 0

/-- A retry carries its host through dispatch, the two ordered appends, the
    scan of finished operands and the copy of the pending suffix. -/
structure TurnAccess {M : Type} (buf : eval.query.world.RunBuffer M) (active : M → Prop)
    (denied : eval.storage.Stop → Prop) (bound : Nat)
    (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Usize) (π : Place) (pi : eval.outcome.Place) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (known : eval.paths.Followed)
    (funded : eval.query.world.World → eval.heap.Heap → eval.query.astep.ReadReps → Prop) : Prop where
  dispatch : ∀ {s t h qs n rr gv}, active s → funded t h rr →
    Move nodes c w id.val W heap ps t h qs n → n = 0 → At nodes c w R E id.val π pi t h qs →
    Fit h 0 → ReadRepsRep nodes h rr gv R →
    (∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ) ∧ Late.GoodP w c.ann ρ) →
    gv.length ≤ ps.length → gv.length ≤ Usize.max / 4 → rr.followed = known →
    (∀ ρ ∈ gv, ∃ p, Finished nodes t h qs p ∧ PlaceRep nodes h p ρ) →
    buf.astepDispatchBufferInst.dispatch s t.ctx h rr pi (alloc.vec.Vec.new eval.outcome.Place)
      ⦃ r => (active r.2.1 ∧
        eval.query.astep.abstract_step t.ctx h rr pi (alloc.vec.Vec.new eval.outcome.Place) =
          ok (r.1,r.2.2.1,r.2.2.2) ∧ AStepPost nodes w c.ann h gv π (alloc.vec.Vec.new eval.outcome.Place)
        (r.1,r.2.2.1,r.2.2.2) ∧ ∀ q, r.1 = .Err (.Need q) →
          gv.length + r.2.2.2.val.length + 1 ≤ bound ∧ qs.length + r.2.2.2.val.length + 1 ≤ bound) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄
  store : ∀ {s} (p : eval.outcome.Place) {dst : alloc.vec.Vec eval.outcome.Place}, active s →
    (alloc.vec.Vec.new eval.outcome.Place).push p = ok dst → 1 ≤ bound →
    (∃ next, buf.ReadBufferInst.plantypingSlotSelfPlaceInst.store s (alloc.vec.Vec.new _) p =
        ok (.Ok (),next,dst) ∧ active next) ∨
    ∃ reason last discarded, buf.ReadBufferInst.plantypingSlotSelfPlaceInst.store s (alloc.vec.Vec.new _) p =
        ok (.Err reason,last,discarded) ∧ denied reason
  extend : ∀ {s} (v : alloc.vec.Vec eval.outcome.Place) (xs : Slice eval.outcome.Place)
    {dst : alloc.vec.Vec eval.outcome.Place}, active s →
    alloc.vec.Vec.extend_from_slice eval.outcome.Place.Insts.CoreCloneClone v xs = ok dst →
    v.val.length + xs.val.length ≤ bound → v.val.length + xs.val.length ≤ Usize.max →
    (∃ next, buf.extend_places s v xs = ok (.Ok (),next,dst) ∧ active next) ∨
    ∃ reason last discarded, buf.extend_places s v xs = ok (.Err reason,last,discarded) ∧ denied reason
  give : ∀ {s t h qs n rr gv xs rs}, active s →
    Move nodes c w id.val W heap ps t h qs n → Open nodes c w R E t h qs →
    List.Forall₂ (PlaceRep nodes h) (Slice.val xs) rs →
    ReadRepsRep nodes h rr gv R → (gv ++ rs).Nodup → gv.length + xs.val.length + 2 ≤ Usize.max →
    gv.length + rs.length ≤ bound → qs.length + rs.length ≤ bound →
    eval.query.world.try_give_reps buf.ReadBufferInst t xs rr s ⦃ r =>
      (active r.2.2.2 ∧ eval.query.world.try_give_reps Lemma_irEvalQueryWorldReadBuffer t xs rr () =
        ok (r.1,r.2.1,r.2.2.1,())) ∨ ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄
  snapshot : ∀ {s} (xs : Slice eval.outcome.Place) {dst : alloc.vec.Vec eval.outcome.Place},
    active s → alloc.slice.Slice.to_vec eval.outcome.Place.Insts.CoreCloneClone xs = ok dst →
    xs.val.length ≤ bound →
    (∃ next, buf.snapshot s xs = ok (.Ok dst,next) ∧ active next) ∨
    ∃ reason last, buf.snapshot s xs = ok (.Err reason,last) ∧ denied reason

theorem direct_access (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known) :
    TurnAccess Lemma_irEvalQueryWorldRunBuffer (fun _ => True) (fun _ => False)
      (2 * Usize.max + 1) nodes c w R E id π pi W heap ps known (fun _ _ _ => True) := by
  constructor
  · intro s t h qs n rr gv _ _ M _ atPlace fit reps good _ len followed _
    simp only [Lemma_irEvalQueryAstepDispatchBuffer.dispatch]
    obtain ⟨⟨run,h1,more⟩,call,result⟩ := spec_imp_exists (astep_run hS hrep hδ atPlace fit reps good len hcut
      (by rw [followed]; exact hk.mono M.step.heap) (alloc.vec.Vec.new eval.outcome.Place) (by simp [alloc.vec.Vec.new]))
    simp only [call,bind_ok,uncurry,spec_ok]
    refine .inl ⟨trivial,trivial,result,fun _ _ => ?_⟩
    have := atPlace.known.core.placesRoom
    have := more.property
    have := usize_big
    omega
  · intro s p dst _ push _
    exact .inl ⟨s,by simp [Lemma_irPlanTypingSlot.store,push],trivial⟩
  · intro s v xs dst _ extend _ _
    exact .inl ⟨s,by simp [Lemma_irEvalQueryWorldRunBuffer.extend_places,extend],trivial⟩
  · intro s t h qs n rr gv xs rs _ M O hp reps distinct enough len few
    obtain ⟨r,run,-⟩ := spec_imp_exists (give_reps_spec O id.val hp reps distinct enough)
    cases s
    rw [show Lemma_irEvalQueryWorldRunBuffer.ReadBufferInst = Lemma_irEvalQueryWorldReadBuffer by rfl,
      run,spec_ok]
    exact .inl ⟨trivial,by cases r; rfl⟩
  · intro s xs dst _ copy _
    exact .inl ⟨s,by simp [Lemma_irEvalQueryWorldRunBuffer.snapshot,copy],trivial⟩

set_option maxHeartbeats 2100000 in
/-- One run of `World::run_astep`. -/
theorem run_body_using {M : Type} {buf : eval.query.world.RunBuffer M} {bound : Nat}
    {active : M → Prop} {denied : eval.storage.Stop → Prop} {state : M}
    (hS : Stage c w)
    (A : At nodes c w R E id.val π pi W heap ps) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    {W1 : eval.query.world.World} {heap1 : eval.heap.Heap}
    {rr1 : eval.query.astep.ReadReps} {out : Option eval.query.astep.AResult}
    {funded : eval.query.world.World → eval.heap.Heap → eval.query.astep.ReadReps → Prop}
    (access : TurnAccess buf active denied bound nodes c w R E id π pi W heap ps known funded)
    (start : active state)
    (h1 : Run nodes c w R E id.val π W heap ps known W1 heap1 rr1 out)
    (covered : out = none → funded W1 heap1 rr1) :
    eval.query.world.run_astep_loop.body buf id pi W1 heap1 state rr1 out ⦃ r =>
      match r with
      | .done r => (active r.2.2.2 ∧
          (eval.query.world.run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi W1 heap1 () rr1 out =
              ok (.done (r.1,r.2.1,r.2.2.1,()))) ∧
          Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t _ =>
          RunOk nodes w π r.2.2.1 t) ∨ ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason
      | .cont x => active x.2.2.1 ∧
          (eval.query.world.run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi W1 heap1 () rr1 out =
              ok (.cont (x.1,x.2.1,(),x.2.2.2))) ∧ Run nodes c w R E id.val π W heap ps known x.1 x.2.1 x.2.2.2.1 x.2.2.2.2 ∧
          left ps x.2.2.2.1 x.2.2.2.2 < left ps rr1 out ⦄ := by
  have hbig := usize_big
  have hpr := A.known.core.placesRoom
  generalize eqBody : eval.query.world.run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi W1 heap1 () rr1 out = direct
  unfold eval.query.world.run_astep_loop.body at eqBody
  unfold left
  obtain ⟨ps1, n, gv, v, M1, K1, stable, hfit, hv, hvr, hR, hgv, hfo, hout⟩ := h1
  unfold eval.query.world.run_astep_loop.body
  cases out with
  | some t =>
    simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte, spec_ok,
      Option.isNone_some]
    exact .inl ⟨start,eqBody.symm,ps1, n, M1, K1, hout t rfl⟩
  | none =>
  simp only [core.option.Option.is_none, ↓reduceIte, lift, bind_ok, Option.isNone_none]
  have A1 := A.next M1 K1
  have hgnd : gv.Nodup := hR.1.2.1
  have hgl := given_length A M1 hvr hgnd (K1.asked v hv).2
  have hrl : rr1.places.val.length = gv.length := hR.1.1.length_eq
  have hvl : v.val.length = gv.length := hvr.length_eq
  have done : ∀ ρ ∈ gv, ∃ p, Finished nodes W1 heap1 ps1 p ∧ PlaceRep nodes heap1 p ρ := by
    intro ρ hρ
    obtain ⟨p,hp,rep⟩ := mem_of_rep hvr hρ
    exact ⟨p,(K1.asked v hv).2 p hp,rep⟩
  have few : gv.length ≤ Usize.max / 4 := by omega
  obtain ⟨⟨run,s1,heap2,more⟩,turn,answer⟩ := spec_imp_exists
    (access.dispatch start (covered rfl) M1 stable A1 hfit hR hgv hgl few hfo done)
  rw [turn,bind_ok]
  rcases answer with ⟨a1,ordinary,⟨hK,herr,hok⟩,cost⟩ | ⟨reason,rfl,stop⟩
  case inr =>
    simp only [uncurry,spec_ok]
    exact .inr ⟨reason,rfl,stop⟩
  dsimp only at hK herr hok cost a1
  simp only [uncurry]
  dsimp only at ordinary
  have replay : Lemma_irEvalQueryAstepDispatchBuffer.dispatch () W1.ctx heap1 rr1 pi
      (alloc.vec.Vec.new eval.outcome.Place) = ok (run,(),heap2,more) := by
    simp only [Lemma_irEvalQueryAstepDispatchBuffer.dispatch,ordinary,uncurry,bind_ok]
  simp only [core.option.Option.is_none, ↓reduceIte, lift, bind_ok, Option.isNone_none] at eqBody
  rcases run with t | (q | s)
  case Err.Stop => simp only [spec_ok]; exact .inl ⟨a1,by rw [replay,bind_ok] at eqBody; exact eqBody.symm,herr _ rfl⟩
  all_goals
    simp only
    obtain ⟨r,test,hr⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap2.cells))
    rw [test,bind_ok]
    rcases r with result | h
    case Err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      dsimp only at hr
      subst hr
      exact .inl ⟨a1,by simp only [replay,uncurry,bind_ok,test,core.result.Result.Insts.CoreOpsTry.branch,from_halt] at eqBody; exact eqBody.symm,rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hfit2 : Fit heap2 0 := by unfold Fit; simpa using hr
    obtain ⟨M2, A2⟩ := A1.grow hK.1 hK.2.1 hK.2.2
    have M12 := M1.trans M2
    have hvr2 := hvr.imp fun _ _ h => heapExtends_place hK.1 h
    have hR2 := QuerySearch.readRepsRep_mono hK.1 hR
  · simp only [spec_ok]
    refine ⟨a1,by simp only [replay,uncurry,bind_ok,test,core.result.Result.Insts.CoreOpsTry.branch] at eqBody; exact eqBody.symm,⟨ps1, n + 0, gv, v,
      ⟨{ M12.step with core := { M12.step.core with } }, M12.finished, M12.records, M12.asked, M12.laterIn, M12.grown⟩,
      ⟨⟨{ A2.known.core with }, A2.known.wf, A2.known.wanted, A2.known.recs, A2.known.table,
        A2.known.prev, A2.known.fresh⟩, A2.known.asked⟩, by omega, hfit2, hv, hvr2, hR2, hgv, hfo, ?_⟩, by simp⟩
    rintro _ ⟨⟩
    obtain ⟨-, C, rds, h1, h2, h3, h4⟩ := hok t rfl
    exact ⟨C, rds, h1, h2, h3, stepHyp_of_sets hS.fam A.good hcut h4⟩
  obtain ⟨σ, σs, tl, hq, hmore, htl, hσnd, hasks⟩ := herr _ rfl
  have hmore : more.val = tl := by rw [hmore]; simp [alloc.vec.Vec.new]
  obtain ⟨r,test2,hr⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len more))
  rw [test2,bind_ok]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    dsimp only at hr
    subst hr
    exact .inl ⟨a1,by simp only [replay,uncurry,bind_ok,test,test2,core.result.Result.Insts.CoreOpsTry.branch,from_halt] at eqBody; exact eqBody.symm,rfl⟩
  | Ok _ =>
  simp only [bind_ok]
  have hml : tl.length ≤ heapRoom := by rw [← hmore]; simpa using hr
  obtain ⟨n0, hn0, hn0v⟩ := Lemma.Link.gv_push_ok (alloc.vec.Vec.new eval.outcome.Place) q
    (by simp [alloc.vec.Vec.new]; omega)
  have hn0v : n0.val = [q] := by rw [hn0v]; simp [alloc.vec.Vec.new]
  obtain ⟨needed, hne, hnev⟩ := spec_imp_exists (extend_places_spec n0 (alloc.vec.Vec.deref more) (by
    rw [hn0v]; simp [alloc.vec.Vec.deref, hmore]; omega))
  have hnev : needed.val = q :: tl := by
    rw [hnev, hn0v]; simp [alloc.vec.Vec.deref, hmore]
  obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (extend_places_spec v (alloc.vec.Vec.deref needed) (by
    simp [alloc.vec.Vec.deref, hnev]; omega))
  have hv1v : v1.val = v.val ++ q :: tl := by rw [hv1v]; simp [alloc.vec.Vec.deref, hnev]
  obtain ⟨reads,places⟩ := cost q rfl
  rw [hmore] at reads places
  rcases access.store q a1 hn0 (by omega) with ⟨s2,push,a2⟩ | ⟨err,_,_,push,stop⟩
  case inr =>
    simp only [push,bind_ok,uncurry,eval.query.astep.lists.allocated,from_halt,spec_ok]
    exact .inr ⟨err,rfl,stop⟩
  simp only [push,bind_ok,uncurry,eval.query.astep.lists.allocated]
  rcases access.extend n0 _ a2 hne (by simp [hn0v,hmore,alloc.vec.Vec.deref]; omega)
    (by simp [hn0v,hmore,alloc.vec.Vec.deref]; omega) with ⟨s3,ext,a3⟩ | ⟨err,_,_,ext,stop⟩
  case inr =>
    simp only [ext,bind_ok,uncurry,from_halt,spec_ok]
    exact .inr ⟨err,rfl,stop⟩
  simp only [ext,bind_ok,uncurry,vec_index_mut_ok hv]
  rcases access.extend v _ a3 hv1 (by simp [hvl,hnev,alloc.vec.Vec.deref]; omega)
    (by simp [hvl,hnev,alloc.vec.Vec.deref]; omega) with ⟨s4,ext1,a4⟩ | ⟨err,_,_,ext1,stop⟩
  case inr =>
    simp only [ext1,bind_ok,uncurry,from_halt,spec_ok]
    exact .inr ⟨err,rfl,stop⟩
  simp only [ext1,bind_ok,uncurry]
  have hnr : List.Forall₂ (PlaceRep nodes heap2) (alloc.vec.Vec.deref needed).val (σ :: σs) := by
    rw [show (alloc.vec.Vec.deref needed).val = q :: tl by simp [alloc.vec.Vec.deref, hnev]]
    exact .cons hq htl
  have hv1r : List.Forall₂ (PlaceRep nodes heap2) v1.val (gv ++ σ :: σs) := by
    rw [hv1v]; exact List.rel_append hvr2 (.cons hq htl)
  have hgnd' : (gv ++ σ :: σs).Nodup := by
    rw [List.nodup_append]
    refine ⟨hgnd, hσnd, ?_⟩
    rintro a ha b hb rfl
    exact (hasks a hb).1 ha
  have hidl : id.val < W1.asked.val.length := (List.getElem?_eq_some_iff.mp hv).1
  set W2 : eval.query.world.World :=
    { W1 with asked := W1.asked.set id v1, runs := core.num.Usize.saturating_add W1.runs 1#usize }
    with hW2
  have hask2 : W2.asked.val[id.val]? = some v1 := by simp [hW2, hidl]
  have hask2' : ∀ i : Nat, i ≠ id.val → W2.asked.val[i]? = W1.asked.val[i]? := by
    intro i hi
    simp [hW2, List.getElem?_set_ne (Ne.symm hi)]
  have hgood : ∀ ρ ∈ gv ++ σ :: σs, Late.GoodP w c.ann ρ := by
    intro ρ hρ
    rcases List.mem_append.mp hρ with h | h
    · exact (hgv ρ h).2
    · exact (hasks ρ h).2.1.1
  have hcore2 : WorldCore nodes c w W2 heap2 ps1 :=
    { A2.known.core with
      askedLen := by simp [hW2, A2.known.core.askedLen]
      asked := fun i w hw p hp => by
        by_cases hi : i = id.val
        · subst hi
          rw [hask2] at hw
          cases hw
          obtain ⟨ρ, hρ, hr⟩ := rep_of_mem hv1r hp
          refine ⟨ρ, hr, hgood ρ hρ, fun τ hτ => ?_⟩
          cases A2.at_.symm.trans hτ
          rcases List.mem_append.mp hρ with h | h
          · obtain ⟨p', hp', hr'⟩ := mem_of_rep hvr2 h
            obtain ⟨ρ', h1, -, h2⟩ := A2.known.core.asked id.val v hv p' hp'
            cases Lists.placeFun h1 hr'
            exact h2 _ A2.at_
          · exact ⟨(hasks ρ h).2.1.2.2, (hasks ρ h).2.2⟩
        · rw [hask2' i hi] at hw
          exact A2.known.core.asked i w hw p hp }
  have O2 : Open nodes c w R E W2 heap2 ps1 :=
    ⟨hcore2, A2.known.wf, A2.known.wanted, A2.known.recs, A2.known.table, A2.known.prev,
      A2.known.fresh⟩
  have M3 : Move nodes c w id.val W1 heap2 ps1 W2 heap2 ps1 0 :=
    ⟨{ A2.refl.step with core := hcore2 }, A2.refl.finished, A2.refl.records,
      fun i w hi hw => Or.inl (by rw [← hask2' i hi]; exact hw), fun _ h => Or.inl h, fun i w hw => by
        by_cases hi : i = id.val
        · subst hi
          rw [hv] at hw
          cases hw
          exact ⟨v1, hask2, by rw [hv1v, List.length_append]; exact Nat.le_add_right _ _⟩
        · exact ⟨w, by rw [hask2' i hi]; exact hw, Nat.le_refl _⟩⟩
  have enough : gv.length + (alloc.vec.Vec.deref needed).val.length + 2 ≤ Usize.max := by
    simp [alloc.vec.Vec.deref,hnev]; omega
  have lengths := htl.length_eq
  refine spec_bind (access.give a4 (M12.trans M3) O2 hnr hR2 hgnd' enough
    (by simp; omega) (by simp; omega)) ?_
  rintro ⟨r,W3,rr3,s5⟩ (⟨a5,call⟩ | ⟨reason,rfl,stop⟩)
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .inr ⟨reason,rfl,stop⟩
  have replayed := by
    have eq := eqBody
    simp only [replay,uncurry,bind_ok,test,test2,core.result.Result.Insts.CoreOpsTry.branch,
      Lemma_irPlanTypingSlot.store,hn0,eval.query.astep.lists.allocated,
      Lemma_irEvalQueryWorldRunBuffer.extend_places,hne,vec_index_mut_ok hv,hv1] at eq
    exact eq
  have result := give_reps_spec O2 id.val hnr hR2 hgnd' enough
  dsimp only at call a5
  rw [call,spec_ok] at result
  rw [hW2] at call
  have hr3 := result
  dsimp only at hr3
  simp only [uncurry]
  cases r with
  | Err e =>
    cases e with
    | Need q => exact hr3.elim
    | Stop s =>
      simp only [bind_ok, from_halt, spec_ok]
      exact .inl ⟨a5,by have eq := replayed; simp only [call,uncurry,bind_ok,from_halt] at eq; exact eq.symm,hr3⟩
  | Ok missing =>
  simp only [bind_ok]
  obtain ⟨-, ps3, m, gs3, G, O3, hR3, hfo3, -, hmsl, hgs3, hms, hall, hnil, hsubl⟩ := hr3
  have hnl : (alloc.vec.Vec.deref needed).val.length = tl.length + 1 := by
    simp [alloc.vec.Vec.deref, hnev]
  have hσl : tl.length = σs.length := htl.length_eq
  have M := (M12.trans M3).trans G.1
  have hask3 : W3.asked.val[id.val]? = some v1 := by
    rw [G.2, List.getElem?_append_left (by simpa [hW2] using hidl)]
    exact hask2
  have hv1nd : v1.val.Nodup := places_nodup hv1r hgnd'
  have hneedmem : ∀ p, p ∈ (alloc.vec.Vec.deref needed).val ↔ p ∈ q :: tl := by
    intro p; simp [alloc.vec.Vec.deref, hnev]
  have hfinv : ∀ p ∈ v1.val, Finished nodes W3 heap2 ps3 p ∨ p ∈ missing.val := by
    intro p hp
    rw [hv1v] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl ((((K1.asked v hv).2 p hp).move M2).move M3 |>.move G.1)
    · exact (hall p (by rw [List.take_length]; exact (hneedmem p).mpr hp)).symm
  by_cases hme : missing.val = []
  · have hemp : alloc.vec.Vec.is_empty missing = ok true := by simp [alloc.vec.Vec.is_empty, hme]
    simp only [hemp, bind_ok, ↓reduceIte, spec_ok, Option.isNone_none]
    obtain ⟨hgs,noGrowth⟩ := hnil hme
    rw [show (alloc.vec.Vec.deref needed).val.length = (σ :: σs).length from
      hnl.trans (by rw [hσl]; rfl),
      List.take_length] at hgs
    subst hgs
    have hfin : ∀ p ∈ v1.val, Finished nodes W3 heap2 ps3 p := fun p hp =>
      (hfinv p hp).resolve_right (by rw [hme]; simp)
    have hl3 := given_length A M hv1r hgnd' hfin
    refine ⟨a5,by have eq := replayed; simp only [call,uncurry,bind_ok,hemp,↓reduceIte] at eq; exact eq.symm,⟨ps3, _, _, v1, M, ⟨O3, fun w hw => ?_⟩, by omega, hfit2, hask3, hv1r, hR3,
      fun ρ hρ => ⟨?_, hgood ρ hρ⟩, hfo3.trans hfo, fun t ht => by cases ht⟩, ?_⟩
    · rw [hask3] at hw
      cases hw
      exact ⟨hv1nd, hfin⟩
    · rcases hgs3 ρ hρ with h | ⟨-, h⟩
      · exact (hgv ρ h).1
      · exact h
    · have : rr3.places.val.length = (gv ++ σ :: σs).length := hR3.1.1.length_eq
      simp only [List.length_append, List.length_cons] at this hl3
      omega
  · have hemp : alloc.vec.Vec.is_empty missing = ok false := by
      simp [alloc.vec.Vec.is_empty, hme]
    obtain ⟨p0, l, hpl⟩ := List.exists_cons_of_ne_nil hme
    obtain ⟨s, hs, w, hw, hwv⟩ := rest_ok hpl
    have hp0 : missing.val[(0#usize : Usize).val]? = some p0 := by rw [hpl]; rfl
    simp only [hemp, bind_ok, Bool.false_eq_true, ↓reduceIte, hs]
    rcases access.snapshot s a5 hw (by
      have size := congrArg List.length hwv
      have : s.val = l := by
        obtain ⟨copy,cp,eq⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
          eval.outcome.Place.Insts.CoreCloneClone s (fun _ _ => rfl))
        rw [hw,ok.injEq] at cp
        subst copy
        exact (congrArg Slice.val eq).trans hwv
      rw [this]
      rw [hpl,List.length_cons] at hmsl
      omega) with ⟨s6,snap,a6⟩ | ⟨err,_,snap,stop⟩
    case inr =>
      simp only [snap,uncurry,bind_ok,from_halt,spec_ok]
      exact .inr ⟨err,rfl,stop⟩
    simp only [snap,uncurry,bind_ok,vec_index_ok hp0,spec_ok]
    refine .inl ⟨a6,?_,?_⟩
    · have eq := replayed
      simp only [call,uncurry,bind_ok,hemp,Bool.false_eq_true,↓reduceIte,hs,
        Lemma_irEvalQueryWorldRunBuffer.snapshot,hw,vec_index_ok hp0] at eq
      exact eq.symm
    have hml3 : w.val.length + 1 = missing.val.length := by rw [hpl, hwv]; simp
    refine post_need M (by omega) ?_ (fun x hx => ?_) fun a ha => ?_
    · rw [hwv, ← hpl]
      exact hsubl.nodup ((places_nodup hnr hσnd).sublist (List.take_sublist _ _))
    · rw [hwv, ← hpl] at hx
      obtain ⟨hxm, ρ, hxr, hxl⟩ := hms x hx
      obtain ⟨ρ', hρ', hxr'⟩ := rep_of_mem hnr hxm
      cases Lists.placeFun hxr hxr'
      exact ⟨ρ, hxr, (hasks ρ hρ').2.1.1, (hasks ρ hρ').2.1.2.1, hxl, (hasks ρ hρ').2.1.2.2⟩
    · rw [hask3] at ha
      cases ha
      exact ⟨hv1nd, fun p hp => by rw [hwv, ← hpl]; exact hfinv p hp⟩

set_option maxHeartbeats 1000000 in
theorem run_body_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known) {W1 : eval.query.world.World} {heap1 : eval.heap.Heap}
    {rr1 : eval.query.astep.ReadReps} {out : Option eval.query.astep.AResult}
    (h1 : Run nodes c w R E id.val π W heap ps known W1 heap1 rr1 out) :
    eval.query.world.run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi W1 heap1 () rr1 out ⦃ r =>
      match r with
      | .done r => Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t _ =>
          RunOk nodes w π r.2.2.1 t
      | .cont x => Run nodes c w R E id.val π W heap ps known x.1 x.2.1 x.2.2.2.1 x.2.2.2.2 ∧
          left ps x.2.2.2.1 x.2.2.2.2 < left ps rr1 out ⦄ := by
  refine spec_mono (run_body_using hS A hcut (direct_access hS hrep hδ hcut hk)
    (state := ()) trivial h1 (by simp)) ?_
  rintro (state | result) h
  · exact h.2.2
  · exact (h.resolve_right fun ⟨_,_,absurd⟩ => absurd).2.2

theorem run_astep_using {M : Type} {buf : eval.query.world.RunBuffer M} {bound : Nat}
    {active : M → Prop} {denied : eval.storage.Stop → Prop} {state : M}
    (hS : Stage c w)
    (A : At nodes c w R E id.val π pi W heap ps) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    {funded : eval.query.world.World → eval.heap.Heap → eval.query.astep.ReadReps → Prop}
    (access : TurnAccess buf active denied bound nodes c w R E id π pi W heap ps known funded)
    (start : active state) {W0 : eval.query.world.World}
    {rr : eval.query.astep.ReadReps}
    (h0 : Run nodes c w R E id.val π W heap ps known W0 heap rr none)
    (initial : funded W0 heap rr)
    (advance : ∀ {t h a u k b}, funded t h a →
      Run nodes c w R E id.val π W heap ps known t h a none →
      eval.query.world.run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi t h () a none =
        ok (.cont (u,k,(),b,none)) →
      Run nodes c w R E id.val π W heap ps known u k b none →
      left ps b none < left ps a none → funded u k b) :
    eval.query.world.run_astep buf W0 heap id pi rr state ⦃ r =>
      (active r.2.2.2 ∧
        (eval.query.world.run_astep_loop Lemma_irEvalQueryWorldRunBuffer W0 heap id pi () rr none =
            ok (r.1,r.2.1,r.2.2.1,())) ∧
        Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t _ => RunOk nodes w π r.2.2.1 t) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄ := by
  generalize first : eval.query.world.run_astep_loop Lemma_irEvalQueryWorldRunBuffer W0 heap id pi () rr none = direct
  unfold eval.query.world.run_astep eval.query.world.run_astep_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.heap.Heap × M × eval.query.astep.ReadReps ×
        Option eval.query.astep.AResult => left ps x.2.2.2.1 x.2.2.2.2)
    (inv := fun x => active x.2.2.1 ∧
      (eval.query.world.run_astep_loop Lemma_irEvalQueryWorldRunBuffer x.1 x.2.1 id pi () x.2.2.2.1 x.2.2.2.2 =
          direct) ∧ Run nodes c w R E id.val π W heap ps known x.1 x.2.1 x.2.2.2.1 x.2.2.2.2 ∧
      (x.2.2.2.2 = none → funded x.1 x.2.1 x.2.2.2.1))
  · rintro ⟨W1, heap1, s1, rr1, out⟩ ⟨here,same,h,covered⟩
    refine spec_mono (run_body_using hS A hcut access here h covered) fun r hr => ?_
    cases r
    · refine ⟨⟨hr.1,?_,hr.2.2.1,?_⟩,hr.2.2.2⟩
      case refine_2 =>
        rename_i x
        obtain ⟨u,k,s,b,z⟩ := x
        dsimp only at hr ⊢
        intro eq
        subst z
        cases out with
        | none => exact advance (covered rfl) h hr.2.1 hr.2.2.1 hr.2.2.2
        | some res =>
          have step := hr.2.1
          simp [eval.query.world.run_astep_loop.body,core.option.Option.is_none] at step
      have eq := same
      dsimp only at eq
      unfold eval.query.world.run_astep_loop at eq
      rw [loop.eq_1] at eq
      simp only [hr.2.1,bind_ok] at eq
      exact eq
    · refine hr.imp_left fun a => ⟨a.1,?_,a.2.2⟩
      have eq := same
      dsimp only at eq
      unfold eval.query.world.run_astep_loop at eq
      rw [loop.eq_1] at eq
      simp only [a.2.1,bind_ok] at eq
      exact eq.symm
  · exact ⟨start,first,h0,fun _ => initial⟩

/-- **`World::run_astep`**, from sets given of finished places. -/
theorem run_astep_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known) {W0 : eval.query.world.World}
    {rr : eval.query.astep.ReadReps}
    (h0 : Run nodes c w R E id.val π W heap ps known W0 heap rr none) :
    eval.query.world.run_astep Lemma_irEvalQueryWorldRunBuffer W0 heap id pi rr () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t _ => RunOk nodes w π r.2.2.1 t ⦄ := by
  refine spec_mono (run_astep_using hS A hcut (direct_access hS hrep hδ hcut hk)
    (state := ()) trivial h0 trivial (by intros; trivial)) ?_
  exact fun _ h => (h.resolve_right fun ⟨_,_,absurd⟩ => absurd).2.2

theorem with_followed_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) (R : Place → ARec)
    (known : eval.paths.Followed) :
    eval.query.astep.ReadReps.with_followed known ⦃ rr =>
      ReadRepsRep nodes heap rr [] R ∧ rr.followed = known ⦄ := by
  rw [Lemma.Link.QueryTable.reads_new]
  obtain ⟨kt, hkt, hke, hkw⟩ := spec_imp_exists TableSpec.new_spec
  rw [hkt, bind_ok, spec_ok]
  exact ⟨⟨QuerySearch.seenRep_nil hke hkw, .nil⟩, rfl⟩

/-- The sets of the places asked for are given first: each is finished. -/
theorem give_first_spec (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0)
    {v : alloc.vec.Vec eval.outcome.Place} (hv : W.asked.val[id.val]? = some v)
    {places : Slice eval.outcome.Place} (hpl : places.val = v.val)
    {rr : eval.query.astep.ReadReps} (hrr : ReadRepsRep nodes heap rr [] R) :
    eval.query.world.try_give_reps Lemma_irEvalQueryWorldReadBuffer W places rr () ⦃ r => match r.1 with
      | .Ok missing => missing.val = [] ∧
          Run nodes c w R E id.val π W heap ps rr.followed r.2.1 heap r.2.2.1 none
      | .Err (.Need _) => False
      | .Err (.Stop s) => s = .Index ⦄ := by
  have hbig := usize_big
  have hpr := A.known.core.placesRoom
  have hw := A.known.wf
  have hidl : id.val < W.asked.val.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨hvnd, hvf⟩ := A.known.asked v hv
  obtain ⟨gv, hvr, hgood⟩ := exists_reps (A.known.core.asked id.val v hv)
  have hgnd := reps_nodup A.exprs hw hvr hvnd
  have hgl := given_length A A.refl hvr hgnd hvf
  refine spec_mono (give_reps_spec A.known.toOpen id.val (ρs := gv) (gs := []) (by
    rw [hpl]; exact hvr) hrr (by simpa using hgnd) (by
    rw [hpl, hvr.length_eq]; simp; omega)) ?_
  rintro ⟨r, W1, rr1, ⟨⟩⟩ hr
  dsimp only at hr ⊢
  cases r with
  | Err e => cases e <;> exact hr
  | Ok missing =>
  obtain ⟨-, ps1, n, gs1, G, O, hR, hfo, -, -, hgs, hms, hall, hnil, -⟩ := hr
  have hme : missing.val = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    obtain ⟨h1, h2⟩ := hms p hp
    rw [hpl] at h1
    exact h2.not_finished ((hvf p h1).move G.1)
  obtain ⟨hgs1,noGrowth⟩ := hnil hme
  rw [hpl, hvr.length_eq, List.take_length, List.nil_append] at hgs1
  subst hgs1
  have hask1 : W1.asked.val[id.val]? = some v := by
    rw [G.2, List.getElem?_append_left hidl]; exact hv
  refine ⟨hme, ps1, n, _, v, G.1, ⟨O, fun w hw => ?_⟩, noGrowth, hfit, hask1, hvr,
    hR, fun ρ hρ => ⟨?_, (hgood ρ hρ).1⟩, hfo, fun t ht => by cases ht⟩
  · rw [hask1] at hw
    cases hw
    exact ⟨hvnd, fun p hp => (hvf p hp).move G.1⟩
  · rcases hgs ρ hρ with h | ⟨-, h⟩
    · cases h
    · exact h

/-- **`try_astep`**: the rep and the reads of the abstract step (`StepHyp`). -/
theorem world_astep_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) {known : eval.paths.Followed}
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known) :
    Lemma.Link.WorldStorage.runStep W heap id pi known ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t _ =>
        ∃ C sr, RepRep nodes r.2.2 t.rep C ∧
          List.Forall₂ (PlaceRep nodes r.2.2) t.reads.val sr ∧
          StepHyp w π C sr ⦄ := by
  have hidl : id.val < W.asked.val.length := by
    rw [A.known.core.askedLen]; exact (List.getElem?_eq_some_iff.mp A.at_).1
  obtain ⟨v, hv⟩ : ∃ v, W.asked.val[id.val]? = some v := ⟨_, List.getElem?_eq_getElem hidl⟩
  unfold Lemma.Link.WorldStorage.runStep
  simp only [eval.query.world.try_astep, Lemma_irEvalQueryWorldRunBuffer,
    Lemma_irEvalQueryWorldRunBuffer.start_reads, Lemma_irEvalQueryWorldRunBuffer.snapshot,
    eval.query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc, uncurry, bind_ok]
  obtain ⟨rr, hrre, hrr, rfl⟩ := spec_imp_exists (with_followed_spec nodes heap R known)
  obtain ⟨asked, hase, hasv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
    eval.outcome.Place.Insts.CoreCloneClone (alloc.vec.Vec.deref v) (fun x _ => rfl))
  have hasv : (alloc.vec.Vec.deref asked).val = v.val := by
    have := congrArg Slice.val hasv
    have h2 : asked.slice.val = v.val := by simpa [alloc.vec.Vec.deref] using this.symm
    have h3 : (alloc.vec.Vec.deref asked).val = asked.val := by simp [alloc.vec.Vec.deref]
    exact h3.trans h2
  simp only [hrre, vec_index_ok hv, hase, bind_ok]
  refine spec_bind (give_first_spec A hfit hv hasv hrr) ?_
  rintro ⟨r, W1, rr1, ⟨⟩⟩ hr
  dsimp only at hr
  cases r with
  | Err e =>
    cases e with
    | Need q => exact hr.elim
    | Stop s =>
      simp only [bind_ok, from_halt, uncurry, spec_ok]
      exact hr
  | Ok missing =>
  simp only [bind_ok]
  obtain ⟨hme, hr⟩ := hr
  have hemp : alloc.vec.Vec.is_empty missing = ok true := by simp [alloc.vec.Vec.is_empty, hme]
  simp only [hemp, bind_ok, ↓reduceIte]
  refine spec_bind (run_astep_spec hS hrep hδ A hcut hk hr) ?_
  rintro ⟨r,t,hp,⟨⟩⟩ h
  simp only [uncurry, spec_ok]
  exact h.mono fun _ _ ⟨C, sr, h1, h2, _, h4⟩ => ⟨C, sr, h1, h2, h4⟩

end Lemma.Link.WorldEnsure
