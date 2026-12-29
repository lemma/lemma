module
public import Proofs.Query.ClosureProjection
public import Proofs.Query.WalkDirect

public import Proofs.Query.SizeGlobalWalk
public import Proofs.Query.CloseLoop
public import Proofs.Machine.NamedProof
import all Aeneas.Data.List.List

/-! The sizes of `close` (`machine.rs`): every place that it meets is made, it visits a place once, and a
visit adds, besides what `World::ensure` owes already, the key of a `given` and the global reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link.WorldStorage Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b k v g : Nat} {rt : Rate} {nodes : List ir.program.Node}
  {c : Ctx} {gl : Nat} {π : Place} {pi : eval.outcome.Place} {wd wd' wd'' : eval.query.world.World}
  {heap heap' heap'' : eval.heap.Heap} {ps ps' ps'' : List Place} {M : eval.query.machine.Machine}

/-- What each made place that is not finished may add may be taken larger. -/
theorem WideEnv.mono {b' : Nat} (V : WideEnv C ctx nodes c S P rt b) (h : b ≤ b') :
    WideEnv C ctx nodes c S P rt b' :=
  { V with one := V.one.trans h }

/-- A call on the world between two calls, that adds at most `k` to what is owed (`owes`). -/
structure Goes (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (b gl k : Nat) (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (wd' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop where
  rest : Rest C ctx nodes c S wd' heap' ps'
  size : owes c S P rt b gl wd' heap' ps' ≤ owes c S P rt b gl wd heap ps + k
  step : HStep nodes wd heap ps wd' heap' ps'
  keyed : Keyed c wd → Keyed c wd'

/-- A call that records no global reads. -/
theorem GStep.goes (h : GStep nodes wd heap ps wd' heap' ps') (R : Rest C ctx nodes c S wd' heap' ps')
    (hs : owed c S P rt b wd' heap' ps' ≤ owed c S P rt b wd heap ps + k) :
    Goes C ctx nodes c S P rt b gl k wd heap ps wd' heap' ps' :=
  ⟨R, by unfold owes; rw [h.globals]; omega, h.toHStep, fun K => by unfold Keyed; rw [h.globals]; exact K⟩

theorem Goes.refl (R : Rest C ctx nodes c S wd heap ps) : Goes C ctx nodes c S P rt b gl 0 wd heap ps wd heap ps :=
  (GStep.refl R).goes R (Nat.le_refl _)

theorem Goes.trans {k' : Nat} (d : Goes C ctx nodes c S P rt b gl k wd heap ps wd' heap' ps')
    (e : Goes C ctx nodes c S P rt b gl k' wd' heap' ps' wd'' heap'' ps'') :
    Goes C ctx nodes c S P rt b gl (k + k') wd heap ps wd'' heap'' ps'' :=
  ⟨e.rest, by have := d.size; have := e.size; omega, d.step.trans e.step, e.keyed ∘ d.keyed⟩

theorem Goes.mono {k' : Nat} (d : Goes C ctx nodes c S P rt b gl k wd heap ps wd' heap' ps') (h : k ≤ k') :
    Goes C ctx nodes c S P rt b gl k' wd heap ps wd' heap' ps' :=
  ⟨d.rest, by have := d.size; omega, d.step, d.keyed⟩

/-- The ids are those of made places. -/
def IdsMade (c : Ctx) (S : Start) (ps : List Place) (xs : List Nat) : Prop :=
  ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.MadeP (wide c) c.ann S ρ

theorem IdsMade.mono {xs : List Nat} (h : IdsMade c S ps xs) (hp : ps <+: ps') : IdsMade c S ps' xs :=
  fun i hi => (h i hi).imp fun _ h => ⟨QueryWays.pre_get hp h.1, h.2⟩

/-- The ways read made places. -/
def WaysMade (c : Ctx) (S : Start) (ws : eval.query.ways.Ways) (ps : List Place) (xs : List Nat) : Prop :=
  ∀ a ∈ xs, a < ws.ways.val.length ∧ ∀ i, WayReads ws a i → ∃ ρ, ps[i]? = some ρ ∧
    Late.MadeP (wide c) c.ann S ρ

theorem WaysMade.goes {xs : List Nat} (h : WaysMade c S wd.ways ps xs)
    (e : Goes C ctx nodes c S P rt b gl k wd heap ps wd' heap' ps') : WaysMade c S wd'.ways ps' xs := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  refine ⟨h1.trans_le e.step.ways.length_le, fun i hi => ?_⟩
  obtain ⟨ρ, h3, h4⟩ := h2 i (QueryWays.wayReads_old e.rest.rep.ways e.step.ways hi h1)
  exact ⟨ρ, QueryWays.pre_get e.step.places h3, h4⟩

/-- The machine of `close` after `v` visits: the places that it met are made, and each is visited or still
to visit; a visit meets at most one `given`. -/
structure Met (c : Ctx) (S : Start) (ps : List Place) (v : Nat) (M : eval.query.machine.Machine) : Prop where
  places : ∃ xs, IdSetRep M.out.places xs ∧ IdsMade c S ps xs
  work : IdsMade c S ps (M.work.val.map (·.val))
  count : v + M.work.val.length ≤ M.out.places.items.val.length
  givens : M.out.givens.val.length ≤ v

theorem Met.mono (h : Met c S ps v M) (hp : ps <+: ps') : Met c S ps' v M :=
  ⟨h.places.imp fun _ h => ⟨h.1, h.2.mono hp⟩, h.work.mono hp, h.count, h.givens⟩

/-- The visits are at most the made places. -/
theorem Met.visits (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (h : Met c S ps v M) : v + M.work.val.length ≤ P := by
  obtain ⟨xs, hx, hm⟩ := h.places
  have hl : M.out.places.items.val.length = xs.length := by rw [← hx.1, List.length_map]
  refine (h.count.trans hl.le).trans ?_
  have hg : ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ := fun i hi => (hm i hi).imp fun _ h => h.1
  have : (xs.filterMap fun i => ps[i]?).length = xs.length := by
    rw [List.length_filterMap_eq_countP, List.countP_eq_length]
    intro i hi
    obtain ⟨ρ, h⟩ := hg i hi
    simp [h]
  rw [← this]
  refine V.places (List.Nodup.filterMap (fun i j ρ hi hj => ?_) hx.2.1) fun ρ hρ => ?_
  · obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hi
    exact (List.Nodup.getElem?_inj hl R.rep.table.2.1).mp (Eq.trans hi (Eq.symm hj))
  · obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hρ
    obtain ⟨σ, h1, h2⟩ := hm i hi
    cases h.symm.trans h1
    exact h2

/-- **`Machine::follows`** -/
theorem follows_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    {id : Usize} (hi : ps[id.val]? = some π) (hm : Late.MadeP (wide c) c.ann S π) :
    Post (directFollows M wd heap id) fun r => OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.1 r.2.2 ps' := by
  rw [follows_eq]
  cases M.out.closure with
  | Reaches => exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps, .refl R⟩⟩
  | Pending =>
    refine post_bind (post_spec (QueryGraph.place_of_table R.rep.table hi)) fun p hp => ?_
    refine post_mono (changes_owed V R hp hm) ?_
    rintro r ⟨h1, h2⟩
    exact ⟨OnErr.mono h1 fun f => f.mono (Nat.le_add_right _ _), fun u hu =>
      (h2 u hu).imp fun _ h => h.2.2.goes h.1 h.2.1⟩

/-- **`Machine::meet`** -/
theorem meet_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hM : Met c S ps v M) {id : Usize} (hi : ps[id.val]? = some π) (hm : Late.MadeP (wide c) c.ann S π) :
    Post (directMeet M wd heap id) fun r => OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.2.1 r.2.2.2 ps' ∧
        Met c S ps' v r.2.1 := by
  rw [meet_eq]
  refine post_bind (follows_goes (gl := gl) V R hi hm) ?_
  rintro ⟨r, W1, heap1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨h1, fun _ h => by cases h⟩)
  obtain ⟨ps1, g⟩ := h2 f rfl
  have hM1 := hM.mono g.step.places
  have hi1 := QueryWays.pre_get g.step.places hi
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, g, hM1⟩⟩
  | true =>
  simp only [↓reduceIte]
  obtain ⟨xs, hx, hxm⟩ := hM1.places
  have hxl := Lemma.Link.HeapSpec.nodup_length_le_of_lt hx.2.1 fun i hi => by
    obtain ⟨ρ, h, -⟩ := hxm i hi; exact (List.getElem?_eq_some_iff.mp h).1
  have hbig := usize_big
  have hroom := g.rest.rep.placesRoom
  refine post_bind (post_spec (idSet_insert_spec hx id (by omega))) ?_
  rintro ⟨added, is⟩ ⟨hadd, his⟩
  dsimp only at hadd his ⊢
  have hlen : M.out.places.items.val.length = xs.length := by rw [← hx.1, List.length_map]
  have hcount := hM1.count
  by_cases hin : id.val ∈ xs
  · obtain rfl : added = false := by simpa [hin] using hadd
    simp only [hin, ↓reduceIte] at his
    have hl' : is.items.val.length = xs.length := by rw [← his.1, List.length_map]
    exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, g, ⟨xs, his, hxm⟩, hM1.work, by dsimp only; omega, hM1.givens⟩⟩
  · obtain rfl : added = true := by simpa [hin] using hadd
    simp only [hin, ↓reduceIte] at his
    have hl' : is.items.val.length = xs.length + 1 := by
      rw [← List.length_map (f := fun x : Usize => x.val), his.1]; simp
    refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun w hw => ?_
    refine post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, g, ⟨_, his, fun i hi => ?_⟩, fun i hi => ?_, ?_, hM1.givens⟩⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact hxm i hi
      · rw [List.mem_singleton.mp hi]; exact ⟨π, hi1, hm⟩
    · dsimp only at hi
      rw [hw, List.map_append] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hM1.work i hi
      · rw [List.map_singleton, List.mem_singleton] at hi
        rw [hi]; exact ⟨π, hi1, hm⟩
    · dsimp only
      rw [hw, List.length_append, List.length_singleton]
      omega

/-- **`Machine::visit_reads`** -/
theorem visit_reads_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hM : Met c S ps v M) {reads : eval.query.table.IdSet}
    (hr : IdsMade c S ps (reads.items.val.map (·.val))) :
    Post (directVisitReads M wd heap reads) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.2.1 r.2.2.2 ps' ∧
        Met c S ps' v r.2.1 := by
  unfold directVisitReads
  apply drop_post
  unfold eval.query.machine.Machine.try_visit_reads eval.query.machine.Machine.try_visit_reads_loop
  refine post_loop (fun x => ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps x.2.1 x.2.2.1 ps' ∧
    Met c S ps' v x.1) ⟨ps, .refl R, hM⟩ ?_
  rintro ⟨M1, W1, heap1, ⟨⟩, i⟩ ⟨ps1, g, hM1⟩
  dsimp only at g hM1 ⊢
  unfold eval.query.machine.Machine.try_visit_reads_loop.body
  simp only [direct_meet,Std.bind_assoc,uncurry,bind_ok]
  split
  swap
  · exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, g, hM1⟩⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun id hid => ?_
  obtain ⟨ρ, hρ, hm⟩ := hr id.val (List.mem_map_of_mem (List.mem_of_getElem? hid))
  refine post_bind (meet_goes (gl := gl) V g.rest hM1 (QueryWays.pre_get g.step.places hρ) hm) ?_
  rintro ⟨r, M2, W2, heap2⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have := g.size
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨ps2, g2, hM2⟩ := h2 f rfl
    exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨ps2, g.trans g2, hM2⟩
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h1 fun f => f.mono (by omega), fun _ h => by cases h⟩)

/-- **`Machine::push_ways`** puts only ways of the set on the stack. -/
theorem push_ways_goes (ways : eval.query.table.IdSet) (stack : alloc.vec.Vec Usize) :
    Post (eval.query.machine.Machine.try_push_ways Lemma.Link.QueryTable.directIds M ways stack ()) fun r => r.1 = .Ok () ∧ r.2.1.out = M.out ∧
      r.2.1.work = M.work ∧ ∀ a ∈ r.2.2.1.val.map (·.val), a ∈ stack.val.map (·.val) ∨
        a ∈ ways.items.val.map (·.val) := by
  unfold eval.query.machine.Machine.try_push_ways eval.query.machine.Machine.try_push_ways_loop
  refine post_loop (fun x => x.1.out = M.out ∧ x.1.work = M.work ∧
    ∀ a ∈ x.2.1.val.map (·.val), a ∈ stack.val.map (·.val) ∨ a ∈ ways.items.val.map (·.val))
    ⟨rfl, rfl, fun _ h => .inl h⟩ ?_
  rintro ⟨M1, st, ⟨⟩, i⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold eval.query.machine.Machine.try_push_ways_loop.body
  simp only [Lemma_irEvalTableIndexBuffer.remember,
    Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  split
  swap
  · exact post_ok.mpr ⟨rfl,h1, h2, h3⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun id hid => ?_
  refine post_bind (post_true _) ?_
  rintro ⟨added, t⟩ -
  split
  swap
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨h1,h2,h3⟩
  refine post_bind (P := fun w => ∀ a ∈ w.val.map (·.val), a ∈ stack.val.map (·.val) ∨
    a ∈ ways.items.val.map (·.val)) ?_ fun w hw => post_bind (post_true _) fun _ _ => post_ok.mpr ⟨h1, h2, hw⟩
  · refine post_mono (Aeneas_Std_alloc_vec_Vec_push _ _) fun w hw a ha => ?_
    rw [hw, List.map_append] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h3 a ha
    · rw [List.map_singleton, List.mem_singleton] at ha
      rw [ha]
      exact .inr (List.mem_map_of_mem (List.mem_of_getElem? hid))


theorem WaysMade.before {xs : List Nat} (h : WaysMade c S wd.ways ps xs) (R : Rest C ctx nodes c S wd heap ps)
    {a : Nat} (ha : a ∈ xs) {wy : eval.query.ways.Way} (hk : wd.ways.ways.val[a]? = some wy) :
    WaysMade c S wd.ways ps (wy.before.items.val.map (·.val)) := by
  intro x hx
  obtain ⟨h1, h2⟩ := h a ha
  obtain ⟨-, bs, hbs, hlt⟩ := R.rep.ways a wy hk
  exact ⟨(hlt x (by rw [← hbs.1]; exact hx)).trans h1, fun i hi => h2 i (.before hk hx hi)⟩

/-- **`Machine::way_step`** -/
theorem way_step_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hM : Met c S ps v M) {stack : alloc.vec.Vec Usize}
    (hs : WaysMade c S wd.ways ps (stack.val.map (·.val))) :
    Post (eval.query.machine.Machine.way_step Lemma_irEvalQueryWorldRoundBuffer M wd heap stack ()) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.2.1 r.2.2.2.1 ps' ∧
        Met c S ps' v r.2.1 ∧ WaysMade c S r.2.2.1.ways ps' (r.2.2.2.2.1.val.map (·.val)) := by
  unfold eval.query.machine.Machine.way_step
  simp only [try_copy_eq,direct_reads,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (HSub_hSub _ _) fun i hi => ?_
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun a ha => ?_
  refine post_bind (post_spec (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i 0#usize (by rfl)))
    fun st hst => ?_
  have hmem : a.val ∈ stack.val.map (·.val) := List.mem_map_of_mem (List.mem_of_getElem? ha)
  obtain ⟨hal, har⟩ := hs a.val hmem
  have hst' : WaysMade c S wd.ways ps (st.val.map (·.val)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hil : i.val ≤ stack.val.length := by
      have h1 : (1#usize : Usize).val = 1 := by simp
      have h2 : (alloc.vec.Vec.len stack).val = stack.val.length := by simp
      omega
    rw [hst] at hy
    simp only [List.resize, Nat.sub_eq_zero_of_le hil, List.replicate_zero, List.append_nil] at hy
    exact hs y.val (List.mem_map_of_mem (List.mem_of_mem_take hy))
  unfold eval.query.ways.Ways.way
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun wy hwy => ?_
  obtain ⟨⟨os, hos, hosl⟩, -⟩ := R.rep.ways a.val wy hwy
  have hosr := Lemma.Link.HeapSpec.nodup_length_le_of_lt hos.2.1 hosl
  have hbig := usize_big
  have hroom := R.rep.placesRoom
  refine post_bind (post_spec (idSet_copy_spec hos (by omega))) fun own hown => ?_
  refine post_bind (visit_reads_goes (gl := gl) V R hM (reads := own) fun i hi => har i (.own hwy ?_)) ?_
  · rw [hos.1, ← hown.1]; exact hi
  rintro ⟨r, M1, W1, heap1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨h1, fun _ h => by cases h⟩)
  obtain ⟨ps1, g, hM1⟩ := h2 f rfl
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun wy1 hwy1 => ?_
  refine post_bind (push_ways_goes _ _) ?_
  rintro ⟨status, M2, st2, ⟨⟩⟩ ⟨eq,e1, e2, e3⟩
  dsimp only at eq
  subst status
  dsimp only at e1 e2 e3 ⊢
  refine post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, g, ⟨by rw [e1]; exact hM1.places, by rw [e2]; exact hM1.work,
    by rw [e1, e2]; exact hM1.count, by rw [e1]; exact hM1.givens⟩, fun x hx => ?_⟩⟩
  rcases e3 x hx with h | h
  · exact (hst'.goes g) x h
  · exact (hs.goes g).before g.rest hmem hwy1 x h

/-- **`Machine::visit_ways`** -/
theorem visit_ways_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hM : Met c S ps v M) {ways : eval.query.table.IdSet}
    (hw : WaysMade c S wd.ways ps (ways.items.val.map (·.val))) :
    Post (eval.query.machine.Machine.try_visit_ways Lemma_irEvalQueryWorldRoundBuffer M wd heap ways ()) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl wd heap ps)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps r.2.2.1 r.2.2.2.1 ps' ∧
        Met c S ps' v r.2.1 := by
  unfold eval.query.machine.Machine.try_visit_ways
  refine post_bind (push_ways_goes _ _) ?_
  rintro ⟨status, M0, st0, ⟨⟩⟩ ⟨eq,e1, e2, e3⟩
  dsimp only at eq
  subst status
  dsimp only at e1 e2 e3 ⊢
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  unfold eval.query.machine.Machine.try_visit_ways_loop
  refine post_loop (fun x => ∃ ps', Goes C ctx nodes c S P rt b gl 0 wd heap ps x.2.1 x.2.2.1 ps' ∧
    Met c S ps' v x.1 ∧ WaysMade c S x.2.1.ways ps' (x.2.2.2.2.val.map (·.val)))
    ⟨ps, .refl R, ⟨by rw [e1]; exact hM.places, by rw [e2]; exact hM.work, by rw [e1, e2]; exact hM.count, by rw [e1]; exact hM.givens⟩,
      fun x hx => ?_⟩ ?_
  · rcases e3 x hx with h | h
    · simp [alloc.vec.Vec.new] at h
    · exact hw x h
  rintro ⟨M1, W1, heap1, ⟨⟩, st⟩ ⟨ps1, g, hM1, hst⟩
  dsimp only at g hM1 hst ⊢
  unfold eval.query.machine.Machine.try_visit_ways_loop.body
  refine post_bind (post_true _) fun emp _ => ?_
  split
  · exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps1, g, hM1⟩⟩
  refine post_bind (way_step_goes (gl := gl) V g.rest hM1 hst) ?_
  rintro ⟨r, M2, W2, heap2, st2, ⟨⟩⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have := g.size
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨ps2, g2, hM2, hst2⟩ := h2 f rfl
    exact post_ok.mpr ⟨ps2, g.trans g2, hM2, hst2⟩
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h1 fun f => f.mono (by omega), fun _ h => by cases h⟩)

/-- **`Machine::visit_given`** adds the key of the `given` and what `World::supplies` adds. -/
theorem visit_given_goes (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hkind : wd.kind = .Widening) (hM : Met c S ps v M)
    (hv : M.out.givens.val.length + 1 ≤ v) (id : Usize) (hp : PlaceRep nodes heap pi π)
    (hroom : heap.cells.val.length ≤ heapRoom) :
    Post (eval.query.machine.Machine.try_visit_given Lemma_irEvalPathsPathBuffer
      Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanTypingSlot _) M wd heap id pi ()) fun r => r.1 = .Ok () ∧ r.2.1.followed = M.followed ∧
      Goes C ctx nodes c S P rt b gl 2 wd heap ps r.2.2.1 r.2.2.2.1 ps ∧ Met c S ps v r.2.1 := by
  have hbig := usize_big
  have hno : Post (ok ((core.result.Result.Ok () : core.result.Result Unit eval.storage.Stop), M, wd, heap, ())) fun r => r.1 = .Ok () ∧ r.2.1.followed = M.followed ∧
      Goes C ctx nodes c S P rt b gl 2 wd heap ps r.2.2.1 r.2.2.2.1 ps ∧ Met c S ps v r.2.1 :=
    post_ok.mpr ⟨rfl,rfl,(Goes.refl R).mono (by omega), hM⟩
  have hwe : WfExprs nodes := by rw [← R.rep.nodesEq]; exact R.rep.wfCtx.1.1
  unfold eval.query.machine.Machine.try_visit_given
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  cases n with
  | Given l fb =>
    dsimp only
    refine post_bind (post_spec (gv_frame_instance hp.1)) fun inst hinst => ?_
    refine post_bind (post_true _) fun o _ => ?_
    split
    swap
    · exact hno
    refine post_bind (post_spec (gv_instance_path hinst)) fun path hpath => ?_
    have hl : NatRep l l.val := by
      have hg := hn
      rw [R.rep.nodesEq] at hg
      obtain ⟨l', fb', he, hl⟩ := Machine.exprRep_given_node hp.2 hg
      exact ⟨rfl, hl.1 ▸ hl.2⟩
    simp only [Lemma_irEvalStepsApplicationBuffer.extend,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (post_and (post_spec (Apply.path_push_grew (Machine.gvInternAt_of hwe) (s := .Label l)
      (g := .label l.val) R.wf (by omega) hpath hl)) (eval_cells_path_push _ _ _)) ?_
    rintro ⟨key, heap1⟩ ⟨⟨⟨hext, hwf, hlen, hsm⟩, -⟩, hg⟩
    dsimp only at hext hwf hlen hsm hg ⊢
    have R1 := R.longer hext hwf (hsm R.rep.small)
    obtain ⟨⟨opn,W2,heap2⟩,supply,-,hst,p1,rfl⟩ := spec_imp_exists (CloseCalls.supplies_spec V.setup R1.rep hkind hwf
      (heapExtends_frame hext hp.1) hl (by omega))
    have hf := (eval_query_world_World_supplies R1.held _ _).out supply
    simp only [supply_return supply,uncurry,bind_ok]
    dsimp only at hst hf ⊢
    refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
      post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun gs hgs => ?_
    have R2 := R1.longer hst.heap hst.wf hst.rep.small
    refine post_ok.mpr ⟨rfl,rfl,⟨⟨hst.rep, hst.wf, R2.made, R2.elems, hf.caps, R2.outs, R2.table⟩, ?_,
      ⟨heapExtends_trans hext hst.heap, hst.wf, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
        fun _ h => h⟩, fun K => K⟩, hM.places, hM.work, hM.count, by
        dsimp only; rw [hgs, List.length_append, List.length_singleton]; exact hv⟩
    have h1 := hf.size
    have h2 := hg.size
    unfold owes owed wideDue
    change held _ heap2 + weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path wd ps [] +
      (P - wd.finished.val.count true) * b + (c.prog.memberCount - wd.globals.entries.val.length) * gl ≤ _
    unfold held at *
    dsimp only at *
    omega
  | _ => exact hno

/-- **`Machine::visit`** -/
theorem visit_goes {U : Nat} (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt b)
    (R : Rest C ctx nodes c S wd heap ps) (hkind : wd.kind = .Widening) (K : Keyed c wd)
    (hM : Met c S ps v M) (hv : M.out.givens.val.length + 1 ≤ v) {id : Usize} (hi : ps[id.val]? = some π)
    (hm : Late.MadeP (wide c) c.ann S π) :
    Post (eval.query.machine.Machine.visit Lemma_irEvalQueryMachineClosureBuffer M wd heap id ()) fun r =>
      OnErr r.1 (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps + 2)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U) (2) wd heap ps
        r.2.2.1 r.2.2.2.1 ps' ∧ Met c S ps' v r.2.1 := by
  have V' := V.mono (Nat.le_add_right b (walkAdds C U))
  unfold eval.query.machine.Machine.visit
  simp only [uncurry]
  refine post_bind (post_spec (QueryGraph.place_of_table R.rep.table hi)) fun p hp => ?_
  obtain ⟨_,complete,_⟩ := spec_imp_exists (record_wide_spec V.setup V.rep V.step R.rep R.wf hp (Late.goodP_whole.mp hm.1))
  simp only [dependencies_eq complete,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (post_and (post_spec (record_wide_spec V.setup V.rep V.step R.rep R.wf hp
    (Late.goodP_whole.mp hm.1))) (record_owed V' R hp hm)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2 ⊢
  cases r with
  | Err err =>
    simp only [dependencies,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    exact post_residual (post_ok.mpr ⟨OnErr.mono h1 fun f => f.mono
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)), fun _ h => by cases h⟩)
  | Ok rc =>
  simp only [dependencies,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  obtain ⟨ps1, R1, hsz1, hst1⟩ := h2 rc rfl
  obtain ⟨ps1', a, hW1, -, -, hrr, ha, hwl⟩ := h0
  obtain rfl := places_unique R1.rep.table hW1.table
  have g1 : Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U) 0 wd heap ps W1 heap1 ps1' :=
    hst1.goes R1 hsz1
  obtain ⟨-, -, -, ⟨rs, ys, hrs, hys, hrsl, hreads⟩, hglob⟩ := hrr
  have hmade : ∀ ρ', MayRead' (c.widening c.ann) π ρ' → Late.MadeP (wide c) c.ann S ρ' := fun ρ' hr =>
    (Late.kept_of (stage_wide V.setup).fam.ranked V.table).read hm ((Late.mayRead_whole _).mpr hr)
  have s1 := g1.size
  refine post_bind (post_and (post_spec (Machine.room_spec _)) (eval_storage_room _)) ?_
  rintro r1 ⟨hr1, e1⟩
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · refine post_residual (post_ok.mpr ⟨Full.mono e1 ?_, fun _ h => by cases h⟩)
    have := held_le_owes (c := c) (S := S) (P := P) (rt := rt) (b := b + walkAdds C U) (a := readsAdds C U) W1 heap1 ps1'
    unfold held at this
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    omega
  have hcl : heap1.cells.val.length ≤ heapRoom := by simpa using hr1
  have hkind1 := hst1.kind.trans hkind
  refine post_bind (visit_given_goes (gl := readsAdds C U) V' R1 hkind1 (hM.mono hst1.places) hv id (heapExtends_place hst1.heap hp)
    hcl) ?_
  rintro ⟨status, M2, W2, heap2, ⟨⟩⟩ ⟨eq,_,g2, hM2⟩
  dsimp only at eq
  subst status
  simp only [uncurry,bind_ok]
  dsimp only at g2 hM2 ⊢
  have hrm : IdsMade c S ps1' (rc.reads.items.val.map (·.val)) := by
    intro i hi
    rw [hrs.1] at hi
    have hρ := List.getElem?_eq_getElem (hrsl i hi)
    exact ⟨_, hρ, hmade _ ((ha.reads _).mpr (.inl ((hreads _).mpr ⟨i, hρ, .inl hi⟩)))⟩
  simp only [direct_reads,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (visit_reads_goes (gl := readsAdds C U) V' g2.rest hM2 hrm) ?_
  rintro ⟨r3, M3, W3, heap3⟩ ⟨h3, h4⟩
  dsimp only at h3 h4 ⊢
  have s2 := g2.size
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h3 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps3, g3, hM3⟩ := h4 _ rfl
  have s3 := g3.size
  have hwm : WaysMade c S W1.ways ps1' (rc.ways.items.val.map (·.val)) := by
    intro j hj
    refine ⟨hwl j hj, fun i hi => ?_⟩
    have hρ := List.getElem?_eq_getElem (WorldId.wayReads_lt R1.rep.ways hi)
    exact ⟨_, hρ, hmade _ ((ha.reads _).mpr (.inl ((hreads _).mpr ⟨i, hρ, .inr ⟨j, by rw [← hys.1]; exact hj, hi⟩⟩)))⟩
  refine post_bind (visit_ways_goes (gl := readsAdds C U) V' g3.rest hM3 (hwm.goes (g2.trans g3))) ?_
  rintro ⟨r4, M4, W4, heap4, ⟨⟩⟩ ⟨h5, h6⟩
  dsimp only at h5 h6 ⊢
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h5 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps4, g4, hM4⟩ := h6 _ rfl
  have s4 := g4.size
  have g14 := ((g1.trans g2).trans g3).trans g4
  cases hgl : rc.global with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps4, g14.mono (by omega), hM4⟩⟩
  | true =>
  simp only [↓reduceIte]
  obtain ⟨Φ, l, fb, D, m, rfl, hb, hD, hm', hsup⟩ := ha.global.mp (hglob ▸ hgl)
  obtain ⟨u, fb', hnd, hu, -⟩ := CloseLoop.exprRep_given hp.2
  have hnd1 : W1.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u fb') := by
    rw [hst1.ctx, R.rep.nodesEq]; exact hnd
  rw [vec_index_ok hnd1, bind_ok]
  dsimp only
  refine post_bind (post_spec (gv_frame_instance (heapExtends_frame g14.step.heap hp.1))) fun inst hinst => ?_
  refine post_bind (post_spec (gv_instance_definition hinst)) fun d hd => ?_
  obtain rfl : u.val = l := hu.1
  have hog : OpenGiven (c.widening c.ann) ⟨Φ, .given u.val fb⟩ := ⟨Φ, u.val, fb, D, m, rfl, hb, hD, hm', hsup⟩
  simp only [direct_global_reads,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (global_reads_owed hU V g4.rest (g14.step.kind.trans hkind) (g14.keyed K)
    (QueryWays.pre_get g14.step.places hi) hm hd.1.symm ⟨D, m, by rw [hd.1]; exact hD, hm'⟩) ?_
  rintro ⟨r5, W5, heap5⟩ ⟨h7, h8⟩
  dsimp only at h7 h8 ⊢
  refine post_branch (fun gs hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h7 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps5, R5, s5, hst5, K5, xs, hxs, hxl, hgr⟩ := h8 gs rfl
  have hgm : IdsMade c S ps5 (gs.items.val.map (·.val)) := by
    intro i hi
    rw [hxs.1] at hi
    have hρ := List.getElem?_eq_getElem (hxl i hi)
    refine ⟨_, hρ, hmade _ ((ha.reads _).mpr (.inr ⟨hglob ▸ hgl, (CloseCalls.openRead_iff hog _).mpr ?_⟩))⟩
    rw [← hd.1]
    exact (hgr _).mpr ⟨i, hi, hρ⟩
  simp only [direct_reads,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (visit_reads_goes (gl := readsAdds C U) V' R5 (hM4.mono hst5.places) hgm) ?_
  rintro ⟨r6, M6, W6, heap6⟩ ⟨h9, h10⟩
  dsimp only at h9 h10 ⊢
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h9 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps6, g6, hM6⟩ := h10 _ rfl
  have g5 : Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U) 0 W4 heap4 ps4 W5 heap5 ps5 :=
    ⟨R5, s5, hst5, fun _ => K5⟩
  exact post_ok.mpr ⟨trivial, fun _ _ => ⟨ps6, ((g14.trans g5).trans g6).mono (by omega), hM6⟩⟩

/-- **`World::id`** of a made place. -/
theorem id_goes (R : Rest C ctx nodes c S wd heap ps) (hp : PlaceRep nodes heap pi π) :
    Post (eval.query.world.World.id wd pi) fun r => OnErr r.1 (Full (owes c S P rt b gl wd heap ps + 1)) ∧
      ∀ i, r.1 = .Ok i → ∃ ps', Goes C ctx nodes c S P rt b gl 1 wd heap ps r.2 heap ps' ∧ ps'[i.val]? = some π := by
  have hT : TableIn (ElemsOk nodes (c.widening c.ann) c.ann S heap) wd :=
    ⟨by rw [R.rep.table.2.2.1, R.rep.table.1.length_eq], R.elems⟩
  refine post_mono (post_and (post_spec (world_id_rep R.rep R.wf hp))
    (post_and (eval_query_world_World_id R.held pi) (post_and (id_recs elemsOk_empty hT pi)
      (post_and (post_spec (WorldId.world_id_core R.rep.toWorldCore hp)) (id_weighted (K0 := rt.step) (M := rt.path)
        (C := rt.caps) (e := rt.parts) (N := rt.runs) (w₀ := c.widening c.ann) (A := c.ann) (S := S) (P := P) R.rep.toWorldCore hp))))) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, hW1, hst1, hdone, hr⟩, ⟨e1, z1⟩, hT1, ⟨-, added, -, -, -, -, hfi, -⟩, hsp⟩
  dsimp only at hW1 hst1 hdone hr e1 z1 hT1 hfi hsp ⊢
  replace hsp := hsp ps1 hW1.table
  have hle := held_le_owes (c := c) (S := S) (P := P) (rt := rt) (b := b) (a := gl) wd heap ps
  refine ⟨OnErr.mono e1 fun f => f.mono (by omega), fun i hi => ?_⟩
  subst hi
  refine ⟨ps1, GStep.goes ⟨hst1, z1.globals⟩ ⟨hW1, R.wf, fun i ρ hi hf => ?_, hT1.2, z1.caps, R.outs, R.table⟩ ?_, hr⟩
  · have h : Done W1 ps1 ρ := ⟨i, hi, hf⟩
    rw [hdone] at h
    obtain ⟨j, h1, h2⟩ := h
    exact R.made j ρ h1 h2
  · have hcnt : W1.finished.val.count true = wd.finished.val.count true := by rw [hfi]; simp [List.count_replicate]
    have := z1.size
    unfold owed wideDue
    rw [hcnt]
    omega

/-- What `close` adds. -/
def closeAdds (P : Nat) : Nat := 1 + P * 2

/-- Finishing a closure charges only its visits, independently of how the
first work items were selected. -/
theorem finish_goes {U : Nat} (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt b)
    (hkind : wd.kind = .Widening) (K : Keyed c wd)
    (start : Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U) k wd heap ps wd' heap' ps')
    (initial : Met c S ps' 0 M) :
    Post (directFinish M wd' heap') fun r =>
    OnErr r.1 (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps + (k + P * 2))) ∧
    ∀ u, r.1 = .Ok u → r.2.1.out.givens.val.length ≤ P ∧ ∃ ps', Goes C ctx nodes c S P rt
      (b + walkAdds C U) (readsAdds C U) ((k + P * 2)) wd heap ps r.2.2.1 r.2.2.2 ps' := by
  unfold directFinish
  apply drop_post
  unfold eval.query.machine.Machine.finish eval.query.machine.Machine.finish_loop
  refine post_loop (fun x => ∃ ps' v, Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U) (k + v * 2)
    wd heap ps x.2.1 x.2.2.1 ps' ∧ Met c S ps' v x.1) ⟨ps', 0, start.mono (by omega), initial⟩ ?_
  rintro ⟨M3, W3, heap3, ⟨⟩⟩ ⟨ps3, v, g3, hM3⟩
  dsimp only at g3 hM3 ⊢
  have hv := hM3.visits V g3.rest
  unfold eval.query.machine.Machine.finish_loop.body
  by_cases hemp : M3.work.val = []
  · have he : alloc.vec.Vec.is_empty M3.work = ok true := by simp [alloc.vec.Vec.is_empty, hemp]
    rw [he, bind_ok, ite_eq_left rfl]
    refine post_ok.mpr ⟨trivial, fun u hu => ⟨?_, ps3, g3.mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩⟩
    cases hu
    exact hM3.givens.trans (by omega)
  have he : alloc.vec.Vec.is_empty M3.work = ok false := by simp [alloc.vec.Vec.is_empty, hemp]
  rw [he, bind_ok, ite_eq_right (by simp)]
  dsimp only
  refine post_bind (HSub_hSub _ _) fun i hi' => ?_
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun x hx => ?_
  refine post_bind (post_spec (alloc.vec.Vec.resize_spec core.clone.CloneUsize M3.work i 0#usize (by rfl)))
    fun st hst => ?_
  have hil : i.val + 1 = M3.work.val.length := by
    have h1 : (1#usize : Usize).val = 1 := by simp
    have h2 : (alloc.vec.Vec.len M3.work).val = M3.work.val.length := by simp
    omega
  have hst' : st.val = M3.work.val.take i.val := by
    rw [hst]
    simp [List.resize, Nat.sub_eq_zero_of_le (show i.val ≤ M3.work.val.length by omega)]
  have hM3' : Met c S ps3 (v + 1) { M3 with work := st } := by
    refine ⟨hM3.places, fun j hj => hM3.work j ?_, ?_, Nat.le_succ_of_le hM3.givens⟩
    · dsimp only at hj
      rw [hst', List.map_take] at hj
      exact List.mem_of_mem_take hj
    · have := hM3.count
      dsimp only
      rw [hst', List.length_take]
      omega
  obtain ⟨ρ, hρ, hρm⟩ := hM3.work x.val (List.mem_map_of_mem (List.mem_of_getElem? hx))
  refine post_bind (visit_goes hU V g3.rest (g3.step.kind.trans hkind) (g3.keyed K) hM3' (Nat.succ_le_succ hM3.givens) hρ hρm) ?_
  rintro ⟨r, M4, W4, heap4, ⟨⟩⟩ ⟨h5, h6⟩
  dsimp only at h5 h6 ⊢
  have s3 := g3.size
  have hle : v * 2 + 2 ≤ P * 2 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨ps4, g4, hM4⟩ := h6 _ rfl
    exact post_ok.mpr ⟨ps4, v + 1, (g3.trans g4).mono (by rw [Nat.succ_mul]; omega), hM4⟩
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h5 fun f => f.mono (by omega), fun _ h => by cases h⟩)

/-- **`close`** of a made place. -/
theorem close_goes {U : Nat} (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt b)
    (R : Rest C ctx nodes c S wd heap ps) (hkind : wd.kind = .Widening) (K : Keyed c wd)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP (wide c) c.ann S π) (closure : eval.query.machine.Closure) :
    Post (eval.query.machine.close wd heap pi closure) fun r =>
      OnErr r.1 (Full (owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps + closeAdds P)) ∧
      ∀ u, r.1 = .Ok u → u.givens.val.length ≤ P ∧ ∃ ps', Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U)
        (closeAdds P) wd heap ps r.2.1 r.2.2 ps' := by
  have V' := V.mono (Nat.le_add_right b (walkAdds C U))
  apply Lemma.Link.WorldStorage.close_post
  unfold eval.query.machine.try_close closeAdds
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  simp only [eval.query.machine.Machine.try_new,Lemma.Link.QueryTable.direct_new_ids,
    Lemma_irEvalTableIndexBuffer.index,try_id_eq,direct_meet,direct_finish,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_spec idSet_new_spec) fun is his => post_bind (post_true _) fun kt _ => ?_
  refine post_bind (id_goes (gl := readsAdds C U) (c := c) (S := S) (P := P) (rt := rt) (b := b + walkAdds C U) R hp) ?_
  rintro ⟨r, W1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h1 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps1, g1, hi⟩ := h2 id rfl
  have s1 := g1.size
  refine post_bind (meet_goes (v := 0) (gl := readsAdds C U) V' g1.rest ⟨⟨[], his, fun _ h => by cases h⟩,
    fun _ h => by simp [alloc.vec.Vec.new] at h, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩ hi hm) ?_
  rintro ⟨r, M1, W2, heap2⟩ ⟨h3, h4⟩
  dsimp only at h3 h4 ⊢
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨OnErr.mono h3 fun f => f.mono (by omega), fun _ h => by cases h⟩)
  obtain ⟨ps2, g2, hM2⟩ := h4 _ rfl
  refine post_bind (finish_goes hU V hkind K ((g1.trans g2).mono (k' := 1) (by omega)) hM2) ?_
  rintro ⟨r, M2, W3, heap3⟩ ⟨h5, h6⟩
  dsimp only at h5 h6 ⊢
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  · exact post_ok.mpr ⟨trivial, fun _ h => by cases h; exact h6 _ rfl⟩
  · exact post_residual (post_ok.mpr ⟨h5, fun _ h => by cases h⟩)
end Lemma.Size
