module

public import Proofs.Query.SizeRequiredCalls
public import Proofs.Query.RequiredLoop
import all Aeneas.Data.List.List

/-! The sizes of `Requireds::advance` (`machine.rs`): the set of a place is computed from the sets of the
places that it needs, and from the record of an operand, whose size is owed already. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {origin : SolveStart} {collect : Bool} {z : Sizes} {P b : Nat} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
  {ms ms' : eval.query.machine.Requireds} {W W' W'' : eval.query.world.World} {heap heap' heap'' : eval.heap.Heap}
  {ps ps' : List Place} {π : Place} {pi : eval.outcome.Place}

/-- A list of flags that keeps the flags set has at least as many. -/
theorem count_true_le : ∀ {xs ys : List Bool}, (∀ i : Nat, xs[i]? = some true → ys[i]? = some true) →
    xs.count true ≤ ys.count true := by
  intro xs
  induction xs with
  | nil => intro ys _; simp
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hno : ∀ x ∈ a :: xs, x ≠ true := by
        rintro x hx rfl
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
        simpa using h i hi
      rw [List.count_eq_zero.mpr fun h => hno _ h rfl]
      exact Nat.zero_le _
    | cons y ys =>
      have h1 := ih (ys := ys) fun i hi => by simpa using h (i + 1) (by simpa using hi)
      have h0 := h 0
      cases a <;> cases y <;> simp_all; omega

theorem hstep_count (h : HStep nodes W heap ps W' heap' ps') :
    W.finished.val.count true ≤ W'.finished.val.count true := count_true_le h.finished

/-- What the world of `required` holds, and what the made places that are not finished may still add: `b` each. -/
def owedCut (P b : Nat) (wd : eval.query.world.World) (heap : eval.heap.Heap) : Nat :=
  held wd heap + (P - wd.finished.val.count true) * b

theorem held_le_owedCut {P b : Nat} (wd : eval.query.world.World) (heap : eval.heap.Heap) :
    held wd heap ≤ owedCut P b wd heap :=
  Nat.le_add_right _ _

/-- What a call adds to what is held is added to what is owed, when no place is unfinished after it. -/
theorem owedCut_le {k : Nat} (h : held W' heap' ≤ held W heap + k)
    (hc : W.finished.val.count true ≤ W'.finished.val.count true) :
    owedCut P b W' heap' ≤ owedCut P b W heap + k := by
  have : (P - W'.finished.val.count true) * b ≤ (P - W.finished.val.count true) * b :=
    Nat.mul_le_mul_right _ (by omega)
  unfold owedCut
  omega

/-- A call of a rule that adds at most `k` to what is owed, and stops only when that is too much. -/
structure Within (P b k : Nat) (W : eval.query.world.World) (heap : eval.heap.Heap) {T : Type}
    (r : core.result.Result T eval.query.table.Halt) (W' : eval.query.world.World) (heap' : eval.heap.Heap) :
    Prop where
  stop : OnStop r (Full (owedCut P b W heap + k))
  size : (∀ s, r ≠ .Err (.Stop s)) → owedCut P b W' heap' ≤ owedCut P b W heap + k

theorem Within.mono {T : Type} {r : core.result.Result T eval.query.table.Halt} {k k' : Nat}
    (h : Within P b k W heap r W' heap') (hk : k ≤ k') : Within P b k' W heap r W' heap' :=
  ⟨h.stop.mono fun f => f.mono (by omega), fun hs => (h.size hs).trans (by omega)⟩

/-- A call after others, that added at most `j`. -/
theorem Within.after {T : Type} {r : core.result.Result T eval.query.table.Halt} {j k : Nat}
    (h : Within P b k W' heap' r W'' heap'') (hj : owedCut P b W' heap' ≤ owedCut P b W heap + j) :
    Within P b (j + k) W heap r W'' heap'' :=
  ⟨h.stop.mono fun f => f.mono (by omega), fun hs => (h.size hs).trans (by omega)⟩

/-- A call that ends with the same error. -/
theorem Within.error {T T' : Type} {e : eval.query.table.Halt} {k : Nat}
    (h : Within P b k W heap (.Err e : core.result.Result T eval.query.table.Halt) W' heap') :
    Within P b k W heap (.Err e : core.result.Result T' eval.query.table.Halt) W' heap' :=
  ⟨h.stop, fun hs => h.size fun s hs' => hs s (by cases hs'; rfl)⟩

theorem within_of {T : Type} {r : core.result.Result T eval.query.table.Halt} {k : Nat}
    (h : OnStop r (Full (held W heap + k))) (hf : held W' heap' ≤ held W heap + k)
    (hc : (∀ s, r ≠ .Err (.Stop s)) → W.finished.val.count true ≤ W'.finished.val.count true) :
    Within P b k W heap r W' heap' :=
  ⟨h.mono fun f => f.mono (by unfold owedCut; omega), fun hs => owedCut_le hf (hc hs)⟩

/-! ## The record of an operand -/

/-- **`World::ensure`** in a round of `required`: what it adds is owed already. -/
theorem ensure_cut (E : CutEnv nodes c dp z P b) {w : Late.World} (hS : Stage (requestContext c dp) w) (hc : w.cut ↔ dp.isSome = true)
    (hC : Calm (requestContext c dp) (dp.getD 0) w (Done W ps)) (R : Rested z.C z.ctx nodes (requestContext c dp) w z.w₀ z.S W heap ps)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP w c.ann z.S π) :
    Post (eval.query.world.World.ensure W heap pi) fun r => OnErr r.1 (Full (owedCut P b W heap)) ∧
      ∀ id, r.1 = .Ok id → owedCut P b r.2.1 r.2.2 ≤ owedCut P b W heap ∧ Held z.C z.ctx r.2.1 r.2.2 := by
  by_cases h : ∃ i : Nat, ps[i]? = some π ∧ W.finished.val[i]? = some true
  · obtain ⟨i, hi, hf⟩ := h
    refine post_mono (post_and (ensure_finished (S := z.S) (P := P) (rt := ⟨0, 0, z.C, 0, 0⟩) R.rep hp hi hf) (E.ensure hS hc hC R hp hm)) ?_
    rintro ⟨r, W1, heap1⟩ ⟨⟨h1, h2, h3⟩, ⟨-, h5⟩, -⟩
    dsimp only at h1 h2 h3 h5 ⊢
    exact ⟨OnErr.mono h1 fun h => h.mono (held_le_owedCut _ _), fun id hid =>
      ⟨by unfold owedCut; rw [h2, h3.1], h5.caps⟩⟩
  · have h : ∀ i : Nat, ps[i]? = some π → W.finished.val[i]? ≠ some true := fun i h1 h2 => h ⟨i, h1, h2⟩
    have hroom := made_room (X := Late.MadeP w c.ann z.S) (fun h1 h2 => E.places hS hc hC R.table h1 h2)
      R.rep R.made hm h
    have hb : b ≤ (P - W.finished.val.count true) * b := Nat.le_mul_of_pos_left _ (by omega)
    refine post_mono (E.ensure hS hc hC R hp hm) ?_
    rintro ⟨r, W1, heap1⟩ ⟨⟨h1, h2⟩, h4⟩
    dsimp only at h1 h2 h4 ⊢
    refine ⟨OnErr.mono h1 fun h => h.mono (by unfold owedCut; omega), fun id hid => ?_⟩
    obtain ⟨w', ps', -, -, g1, -, g2, g3, g4, -⟩ := h4 id hid
    have hlt : W.finished.val.count true < W1.finished.val.count true := by
      refine Globals.count_true_lt g2.finished g4 fun h5 => ?_
      have hl : id.val < ps.length := by
        rw [← R.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp h5).1
      exact h id.val (QueryWays.pre_get_lt g2.places hl g3) h5
    have hle : (P - W1.finished.val.count true) * b + b ≤ (P - W.finished.val.count true) * b := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have := h2.size
    exact ⟨by unfold owedCut; omega, h2.caps⟩

/-- **`World::record`** in a round of `required`. -/
theorem record_cut (E : CutEnv nodes c dp z P b) {w : Late.World} (hS : Stage (requestContext c dp) w) (hc : w.cut ↔ dp.isSome = true)
    (hC : Calm (requestContext c dp) (dp.getD 0) w (Done W ps)) (R : Rested z.C z.ctx nodes (requestContext c dp) w z.w₀ z.S W heap ps)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP w c.ann z.S π) :
    Post (eval.query.world.World.record W heap pi) fun r => OnErr r.1 (Full (owedCut P b W heap)) ∧
      ∀ q, r.1 = .Ok q → owedCut P b r.2.1 r.2.2 ≤ owedCut P b W heap ∧ Held z.C z.ctx r.2.1 r.2.2 ∧
        RecCap z.C r.2.2.cells.val q := by
  rw [Lemma.Link.WorldEnsure.record_eq]
  refine post_bind (ensure_cut E hS hc hC R hp hm) ?_
  rintro ⟨r, W1, heap1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨g1, g2⟩ := h2 id rfl
    refine post_bind (eval_query_table_PlaceTable_record _ _) fun r1 hr1 => ?_
    refine post_bind (Link_WorldStorage_material g2 r1 (g2.records r1 hr1)) fun full hf => ?_
    refine post_bind (eval_query_table_Record_copy full hf) fun r2 hr2 => ?_
    exact post_ok.mpr ⟨trivial, fun q h => by cases h; exact ⟨g1, g2, hr2⟩⟩
  · exact post_residual (post_ok.mpr ⟨h1, fun _ h => by cases h⟩)

theorem st_held (T : St (some z) nodes c dp S ms W heap ps) : Held z.C z.ctx W heap := by
  obtain ⟨w, -, -, -, -, hz⟩ := T.world.ex
  exact (hz z rfl).1.held

/-! ## The rules -/

/-- **`Requireds::project_set`** -/
theorem project_set_size (E : CutEnv nodes c dp z P b) (T : St (some z) nodes c dp S ms W heap ps)
    (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {frame e l : Usize} {Φ : Frame} {x : Expr} {ln : Nat} {ds : Finset Nat} {ty : Ty}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes e.val x)
    (hg : Gd c dp ⟨Φ, .project x ln ds ty⟩) (hm : z.G ⟨Φ, .project x ln ds ty⟩) (hs : Sorted Φ)
    (hw : ∀ σ, NG c dp ⟨Φ, .project x ln ds ty⟩ σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    Post (eval.query.machine.Requireds.try_project_set Lemma_irEvalQueryMachineRequiredBuffer ms W heap ⟨frame,e⟩ l wanted ()) fun r =>
      Within P b (1 + 3 * z.C.insts) W heap r.1 r.2.2.1 r.2.2.2.1 ∧ r.2.2.2.2.1.val.length ≤ z.C.insts := by
  have hwl : wanted.val.length ≤ z.C.insts := by rw [hwanted]; exact Nat.zero_le _
  have hop : NG c dp ⟨Φ, .project x ln ds ty⟩ ⟨Φ, x⟩ :=
    ng_of T.world hg hs .operand fun _ _ _ _ _ h => by cases h; rfl
  have hq : PlaceRep nodes heap { frame, expr := e } ⟨Φ, x⟩ := ⟨hΦ, hx⟩
  unfold eval.query.machine.Requireds.try_project_set
  refine post_bind (post_and (post_spec (get_got T hroom hq (hw _ hop)))
    (direct_get_read ms W _)) ?_
  rintro ⟨r,ms1,⟨⟩⟩ ⟨hg1,g1⟩
  have w1 : Within P b 1 W heap r W heap :=
    within_of (g1.mono False.elim) (Fit.refl (st_held T) 1).size (fun _ => Nat.le_refl _)
  refine post_branch (fun k1 hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨w1.error.mono (by omega), hwl⟩)
  have s1 := w1.size fun s h => by cases h
  obtain ⟨ps1, T1, hs1, -, -⟩ := hg1
  obtain ⟨w, hSt, hc, hW, hC, hsz⟩ := T1.world.ex
  obtain ⟨R, hG⟩ := hsz z rfl
  have hmo : Late.MadeP w c.ann z.S ⟨Φ, x⟩ :=
    needs_made (c := c) hSt.fam R.table (by rw [hSt.ctx]) (hG _ hm) .operand
  erw [WorldStorage.direct_record]
  simp only [Std.bind_assoc]
  refine post_bind (record_cut E hSt hc hC R hq hmo) ?_
  rintro ⟨r, W2, heap2⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [uncurry,bind_ok]
  cases r with
  | Err s =>
    refine post_ok.mpr ⟨⟨stopOf_stop.mpr (Full.mono h1 (by omega)), fun h => absurd rfl (h s)⟩, hwl⟩
  | Ok rc =>
  obtain ⟨s2, g4, g5⟩ := h2 rc rfl
  have s2 := s2.trans s1
  dsimp only
  refine post_bind (eval_query_world_try_insts_of heap2 rc.rep g5.rep) ?_
  rintro ⟨status,⟨⟩⟩ ⟨js,eq,hjs⟩
  dsimp only at eq
  subst status
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
  refine post_branch (fun _ eq => ?_) (fun _ eq => ?_)
  swap
  · cases eq
  cases eq
  refine post_bind (eval_query_machine_member_places _ heap2 _ _) ?_
  rintro ⟨r, heap3, ⟨⟩⟩ ⟨h3, h4, h5⟩
  have hjl : (alloc.vec.Vec.deref js).val.length ≤ z.C.insts := by rwa [Lemma.Proofs.deref_val]
  dsimp only at h3 h4 h5 ⊢
  have hch : heap2.cells.val.length ≤ owedCut P b W2 heap2 := by unfold owedCut held; omega
  have s3 : owedCut P b W2 heap3 ≤ owedCut P b W heap + (1 + z.C.insts) := by
    have : owedCut P b W2 heap3 ≤ owedCut P b W2 heap2 + z.C.insts :=
      owedCut_le (by have := h5.size; unfold held; omega) (Nat.le_refl _)
    omega
  have g6 : Held z.C z.ctx W2 heap3 := g4.mono h5.cells
  refine post_branch (fun qs hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨⟨h3.mono fun f => f.mono (by omega), fun _ => s3.trans (by omega)⟩, hwl⟩)
  have hql : (alloc.vec.Vec.deref qs).val.length ≤ z.C.insts := by rw [Lemma.Proofs.deref_val]; exact h4.trans hjl
  refine post_bind (eval_query_table_room _) fun r0 h0 => ?_
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · refine post_residual (post_ok.mpr ⟨⟨h0.mono fun f => f.mono ?_, fun _ => s3.trans (by omega)⟩, hwl⟩)
    have : heap3.cells.val.length ≤ owedCut P b W2 heap3 := by unfold owedCut held; omega
    rw [show (alloc.vec.Vec.len heap3.cells).val = heap3.cells.val.length by simp]
    omega
  refine post_bind (post_and (eval_query_machine_Requireds_lacking g6 ms1 _) (lacking_count W2 ms1 _)) ?_
  rintro ⟨r, ms4, W4, ⟨⟩⟩ ⟨⟨h6, h7, h8⟩, h9⟩
  dsimp only at h6 h7 h8 h9 ⊢
  have w4 := ((within_of h6 h8.size fun _ => h9.ge).mono hql).after s3
  refine post_branch (fun out hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨w4.error.mono (by omega), hwl⟩)
  have s4 := w4.size fun s h => by cases h
  refine post_bind (post_true _) fun bb _ => ?_
  split
  · refine post_bind (post_and (eval_query_machine_Requireds_inter_of h8.caps ms4 _) (inter_of_count W4 ms4 _)) ?_
    rintro ⟨r, ms5, W5, ⟨⟩⟩ ⟨⟨h10, h11⟩, h12⟩
    dsimp only at h10 h11 h12 ⊢
    have w5 := ((within_of h10 h11.size fun _ => h12.ge).mono hql).after s4
    refine post_branch (fun k2 hr => ?_) (fun e hr => ?_) <;> subst hr
    · refine written (direct_key_union_writes _ _) fun k3 => ?_
      simp only [uncurry,bind_ok]
      refine post_ok.mpr ⟨⟨trivial, fun _ => ?_⟩, hwl⟩
      exact (w5.size fun s h => by cases h).trans (by omega)
    · exact post_residual (post_ok.mpr ⟨w5.error.mono (by omega), hwl⟩)
  · refine post_bind (post_true _) fun q _ => post_ok.mpr ⟨⟨stopOf_need.mpr trivial, fun _ => s4.trans (by omega)⟩, ?_⟩
    exact le_trans h7 hql

/-- The sets that the rule of an expression reads, the instances of an operand left out. -/
def needLen (n : ir.program.Node) : Nat := formLen n + (QueryRequired.strictIds n).length

/-- **`Requireds::form_set`** -/
theorem form_set_within (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (T : St (some z) nodes c dp S ms W heap ps)
    (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {n : ir.program.Node}
    (hn : nodes[p.expr.val]? = some n) :
    Post (eval.query.machine.Requireds.try_form_set Lemma_irEvalQueryMachineRequiredBuffer ms W heap p wanted ()) fun r =>
      Within P b (formLen n + 3 * z.C.insts) W heap r.1 r.2.2.1 r.2.2.2.1 ∧
        r.2.2.2.2.1.val.length ≤ z.C.insts := by
  have hbig := usize_big
  have hn' : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := by rw [T.world.nodesEq]; exact hn
  by_cases h : ∃ e l ds ty, n = .Project e l ds ty
  · obtain ⟨e, l, ds, ty, rfl⟩ := h
    obtain ⟨Φ, x⟩ := π
    obtain ⟨hΦ, hx⟩ := hp
    dsimp only at hΦ hx hs
    unfold eval.query.machine.Requireds.try_form_set
    refine post_bind (post_true _) fun inst _ => ?_
    rw [vec_index_ok hn', bind_ok]
    cases hx with
    | project h he hl hds hty =>
      cases hn.symm.trans h
      refine post_mono (project_set_size E T (by omega) hΦ he hg hm hs hw hwanted) ?_
      exact fun r hr => ⟨hr.1.mono (by simp only [formLen]; omega), hr.2⟩
    | _ => simp_all
  · have h : ∀ e l ds ty, n ≠ .Project e l ds ty := fun e l ds ty he => h ⟨e, l, ds, ty, he⟩
    refine post_mono (post_and (post_spec (form_set_spec hrep hδ (fun _ h => by cases h; exact ⟨P, b, E⟩) T hroom
      hp hg (fun _ h => by cases h; exact hm) hs hw hwanted)) (form_set_size (st_held T) ms p wanted hn' h)) ?_
    rintro ⟨r, ms1, W1, heap1, wanted1, ⟨⟩⟩ ⟨hr, h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    subst h3
    refine ⟨(within_of h1 h2.size fun hst => ?_).mono (by omega), by rw [hwanted]; exact Nat.zero_le _⟩
    cases r with
    | Ok ks => obtain ⟨ps', -, h, -⟩ := hr; exact hstep_count h.world
    | Err e =>
      cases e with
      | Stop s => exact absurd rfl (hst s)
      | Need q => obtain ⟨ps', -, h, -⟩ := hr; exact hstep_count h.world

/-- **`Requireds::compute`** -/
theorem required_compute_size (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (T : St (some z) nodes c dp S ms W heap ps)
    (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {e : Nat}
    (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.Requireds.try_compute Lemma_irEvalQueryMachineRequiredBuffer ms W heap p wanted ()) fun r =>
      Within P b (e + 3 * z.C.insts) W heap r.1 r.2.2.1 r.2.2.2.1 ∧ r.2.2.2.2.1.val.length ≤ z.C.insts := by
  have hbig := usize_big
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    obtain ⟨Φ, x⟩ := π
    obtain ⟨-, hx⟩ := hp
    dsimp only at hx
    cases hx <;> exact ⟨_, by assumption⟩
  have progEq : (base c dp).ctx.prog = c.prog := by cases dp <;> rfl
  have hne := he _ n _ hn hp.2 (by rw [← progEq]; exact Works.good_hasExpr (w := base c dp) hg.1)
  unfold needLen at hne
  unfold eval.query.machine.Requireds.try_compute
  refine post_bind (post_and (post_spec (form_set_spec hrep hδ hZ T hroom hp hg (fun _ h => by cases h; exact hm)
    hs hw hwanted)) (form_set_within E hrep hδ T hroom hp hg hm hs hw hwanted hn)) ?_
  rintro ⟨r, ms1, W1, heap1, wanted1, ⟨⟩⟩ ⟨hr, h1, h2⟩
  dsimp only at h1 h2
  refine post_branch (fun k1 hr' => ?_) (fun e hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨h1.error.mono (by omega), h2⟩)
  obtain ⟨ps1, T1, hs1, -, -, hroom1, -⟩ := hr
  dsimp only at T1 hs1 hroom1
  have s1 := h1.size fun s h => by cases h
  dsimp only
  rw [vec_index_ok (by rw [T.world.nodesEq]; exact hn), bind_ok]
  have hp1 := heapExtends_place hs1.world.heap hp
  refine post_bind (post_spec (QueryRequired.try_strict_parts_spec n (by
    rw [(QueryRequired.strictIds_rep hp1.2 hn).length_eq]
    have h1 := QueryTop.strictParts_le_parts π.expr
    have h2 : π.expr.parts.length ≤ partRoom := QueryTop.goodParts (w := base c dp) (π := π) (by cases dp <;> exact hrep.1) hg
    have := partRoom_eq
    omega))) ?_
  rintro ⟨status,⟨⟩⟩ ⟨parts,eq,hparts⟩
  dsimp only at eq
  subst status
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,Lemma_irPlanPremisesTableBuffer.fresh,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (eval_reads_places_of _ _) fun qs hqs => ?_
  have hql : (alloc.vec.Vec.deref qs).val.length ≤ (QueryRequired.strictIds n).length := by
    rw [Lemma.Proofs.deref_val]
    rw [Lemma.Proofs.deref_val] at hqs
    have := congrArg List.length hparts
    simp only [List.length_map] at this
    omega
  refine post_bind (post_and (eval_query_machine_Requireds_union_of (st_held T1) ms1 _) (union_of_count W1 ms1 _)) ?_
  rintro ⟨r, ms2, W2, ⟨⟩⟩ ⟨⟨g1, g2⟩, g3⟩
  dsimp only at g1 g2 g3
  have w2 := ((within_of g1 g2.size fun _ => g3.ge).mono hql).after s1
  refine post_branch (fun k2 hr => ?_) (fun e hr => ?_) <;> subst hr
  · refine written (direct_key_union_writes _ _) fun k3 => ?_
    simp only [uncurry,bind_ok]
    refine post_ok.mpr ⟨⟨trivial, fun _ => ?_⟩, h2⟩
    exact (w2.size fun s h => by cases h).trans (by omega)
  · exact post_residual (post_ok.mpr ⟨w2.error.mono (by omega), h2⟩)

theorem possible_writes (possible : Bool) (rules : eval.query.machine.KeySet) :
    Post (eval.query.machine.try_possible directIds possible rules ()) Writes := by
  unfold eval.query.machine.try_possible
  split
  · refine post_bind (post_true _) fun _ _ => ?_
    split
    · exact post_ok.mpr ⟨_,rfl⟩
    · exact direct_none_writes
  · exact post_ok.mpr ⟨_,rfl⟩

/-- **`Requireds::advance`** -/
theorem required_advance_size (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) {S0 : Place → Set Key} (I : Rnd origin collect (some z) nodes c dp S0 S ms W heap ps)
    (hroom : heap.cells.val.length ≤ heapRoom)
    {id : Usize} {π : Place} (hi : ps[id.val]? = some π) (hg : Gd c dp π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ ∨ σ = π → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {e : Nat}
    (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.Requireds.try_advance Lemma_irEvalQueryMachineRequiredBuffer ms W heap id wanted ()) fun r =>
      Within P b (e + 3 * z.C.insts) W heap r.1 r.2.2.1 r.2.2.2.1 ∧ r.2.2.2.2.1.val.length ≤ z.C.insts := by
  have hidl := (List.getElem?_eq_some_iff.mp hi).1
  unfold eval.query.machine.Requireds.try_advance
  refine post_bind (post_spec (placeTable_place_spec I.st.world.table hi)) ?_
  rintro p ⟨hp, -⟩
  refine post_bind (post_spec (gv_frame_instance hp.1)) fun i hinst => ?_
  refine post_bind (post_spec (gv_instance_path hinst)) fun path hpath => ?_
  obtain ⟨⟨pf,W1⟩,read,hpf,hW1,hst1⟩ := spec_imp_exists (facts_spec I.st.world path hpath)
  have h0 := (eval_query_world_World_facts (st_held I.st) path).out read
  obtain ⟨paths,call,rfl⟩ := read_path_direct read
  let W1 := { W with paths := paths }
  erw [call,bind_ok]
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  dsimp only at hpf hW1 hst1 h0
  have s0 : owedCut P b W1 heap ≤ owedCut P b W heap + 0 := owedCut_le h0.size (hstep_count hst1)
  refine post_bind (post_spec (try_hold_spec I.st.requireds I.st.world.room id hidl)) ?_
  rintro ⟨status,ms1,⟨⟩⟩ ⟨eq,M1,hpad,hlt⟩
  dsimp only at eq M1 hpad hlt
  subst status
  simp only [uncurry,bind_ok]
  have hs1 : Stp nodes ms W heap ps ms1 W1 heap ps := ⟨hst1, hpad⟩
  have I1 : Rnd origin collect (some z) nodes c dp S0 S ms1 W1 heap ps := I.step ⟨hW1, M1⟩ hs1
  have hlw : id.val < ms1.waiting.val.length := by rw [M1.waitingLen]; exact hlt
  have hlp : id.val < ms1.possible.val.length := by rw [M1.possibleLen]; exact hlt
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlw), bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hlp), bind_ok]
  simp only [uncurry]
  have I2 := I1.mark hi hlt (b := pf.possible) hpf.possible.mpr
  refine post_bind (required_compute_size E hrep hδ I2.st hroom hp hg hm hs (fun σ h1 h2 =>
    hw σ h1 (((flag_set hi hlw σ).trans (or_congr_left (hs1.wait I.st σ))).mp h2)) hwanted he) ?_
  rintro ⟨r, ms3, W3, heap3, wanted3, ⟨⟩⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have h1 := h1.after s0
  refine post_branch (fun ks hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨h1.error.mono (by omega), h2⟩)
  have s3 := h1.size fun s h => by cases h
  refine written (possible_writes _ _) fun set => ?_
  simp only [uncurry,bind_ok]
  refine post_bind (post_true _) fun _ _ => ?_
  refine post_bind (P := fun q => q.2.1 = W3 ∧ q.2.2.1 = heap3 ∧ q.2.2.2.1 = wanted3) ?_ ?_
  · split
    · refine post_bind (post_true _) fun _ _ => ?_
      split
      · exact post_ok.mpr ⟨rfl,rfl,rfl⟩
      · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
          post_bind (post_true _) fun _ _ => post_ok.mpr ⟨rfl,rfl,rfl⟩
    · exact post_ok.mpr ⟨rfl,rfl,rfl⟩
  rintro ⟨changed, W4, heap4, wanted4, ⟨⟩⟩ ⟨rfl, rfl, rfl⟩
  simp only [uncurry,Lemma_irPlanTypingSlot.store,Std.bind_assoc,bind_ok]
  refine post_bind (post_true _) fun x1 _ => ?_
  refine post_bind (post_true _) fun x2 _ => ?_
  refine post_bind (post_true _) fun x3 _ => ?_
  refine post_bind (post_true _) fun _ _ => ?_
  exact post_ok.mpr ⟨⟨trivial, fun _ => s3.trans (by omega)⟩, h2⟩

/-! ## A step -/

/-- The places under way that the rule of the place on top reads are those of a row. -/
theorem required_rows {Z : Option Sizes} {S0 : Place → Set Key} {π₀ : Place} {stack : alloc.vec.Vec Usize}
    {st act : List Place} (I : RInv origin collect Z nodes c dp π₀ S0 S ms W heap ps stack (π :: st) act) {σ : Place}
    (hσ : NG c dp π σ) (hw : Wait ms ps σ ∨ σ = π) : AtRow σ := by
  obtain ⟨act1, hact1, hlay1, hhead⟩ : ∃ act1, (∀ σ, σ ∈ act ∨ σ = π ↔ σ = π ∨ σ ∈ act1) ∧
      Lay (μ (base c dp) c.ann) st act1 ∧ (∀ σ ∈ act1.head?, Under (μ (base c dp) c.ann) σ π) := by
    by_cases h : π ∈ act
    · obtain ⟨act1, rfl, h1, h2, -⟩ := I.lay.top h
      exact ⟨act1, fun σ => by simp; tauto, h1, h2⟩
    · obtain ⟨h1, h2⟩ := I.lay.fresh h
      exact ⟨act, fun σ => or_comm, h1, h2⟩
  rw [I.wait σ, hact1 σ] at hw
  rcases hw with rfl | hm
  · exact hσ.under.1.resolve_right (lt_irrefl _)
  · have h1 := hlay1.under hhead σ hm
    rcases hσ.under.1 with h | h
    · exact h
    · exact hσ.under.2 (h1.1.resolve_right fun h' => lt_asymm h h')

/-- What a step of a round adds at most. -/
def requiredStepAdds (e insts : Nat) : Nat := e + 4 * insts + 1

/-- **`required_step`** adds at most `requiredStepAdds` to what is owed, and at most `insts + 1` ids to the stack. -/
theorem required_step_size (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) {S0 : Place → Set Key} {π₀ : Place} {stack : alloc.vec.Vec Usize}
    {st act : List Place} (I : RInv origin collect (some z) nodes c dp π₀ S0 S ms W heap ps stack st act) (hne : st ≠ [])
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_required_step Lemma_irEvalQueryMachineRequiredBuffer ms W heap stack ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + stack.val.length + requiredStepAdds e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → owedCut P b r.2.2.1 r.2.2.2.1 ≤ owedCut P b W heap + requiredStepAdds e z.C.insts ∧
        r.2.2.2.2.1.val.length ≤ stack.val.length + (z.C.insts + 1) := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  obtain ⟨π, st, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hsl : stack.val.length = st.length + 1 := by simpa using I.ids.length_eq
  have hheld : held W heap ≤ owedCut P b W heap := held_le_owedCut _ _
  have hcells : heap.cells.val.length ≤ held W heap := by unfold held; omega
  unfold requiredStepAdds
  unfold eval.query.machine.try_required_step
  dsimp only
  refine post_bind (post_and (post_spec (Machine.room_spec _)) (eval_storage_room _)) ?_
  rintro r ⟨hr, h1⟩
  rw [show (alloc.vec.Vec.len heap.cells).val = heap.cells.val.length by simp] at h1
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h1 (by omega), fun _ h => by cases h⟩)
  have hroom : heap.cells.val.length ≤ heapRoom := by simpa using hr
  refine post_bind (eval_query_table_PlaceTable_len _) fun n hn => ?_
  refine post_bind (eval_storage_room _) fun r h2 => ?_
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h2 (by unfold held at hheld; omega), fun _ h => by cases h⟩)
  refine post_bind (eval_storage_room _) fun r h3 => ?_
  rw [show (alloc.vec.Vec.len stack).val = stack.val.length by simp] at h3
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h3 (by omega), fun _ h => by cases h⟩)
  refine post_bind (post_spec (Usize.sub_spec (by scalar_tac))) fun i3 hi3 => ?_
  have hi3' : i3.val = st.length := by
    have := hi3.1
    simp at this
    omega
  obtain ⟨top, htop, htopπ⟩ : ∃ top, stack.val[i3.val]? = some top ∧ ps[top.val]? = some π := by
    have h := I.ids
    unfold Ids at h
    cases hl : stack.val.reverse with
    | nil => rw [hl] at h; cases h
    | cons a l =>
      rw [hl] at h
      cases h with
      | cons h1 h2 =>
        refine ⟨a, ?_, h1⟩
        have h3 : stack.val = l.reverse ++ [a] := by
          rw [← List.reverse_reverse stack.val, hl, List.reverse_cons]
        rw [h3, hi3', ← h2.length_eq]
        simp
  rw [vec_index_ok htop, bind_ok]
  refine post_bind (post_spec (try_hold_spec I.rnd.st.requireds I.rnd.st.world.room top
    (List.getElem?_eq_some_iff.mp htopπ).1)) ?_
  rintro ⟨status,ms1,⟨⟩⟩ ⟨eq,M1,hpad,hlt⟩
  dsimp only at eq M1 hpad hlt
  subst status
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hs1 : Stp nodes ms W heap ps ms1 W heap ps := ⟨hstep_refl I.rnd.st.world.wf, hpad⟩
  have I1 : Rnd origin collect (some z) nodes c dp S0 S ms1 W heap ps := I.rnd.step ⟨I.rnd.st.world, M1⟩ hs1
  obtain ⟨fb, hb⟩ : ∃ fb, ms1.finished.val[top.val]? = some fb :=
    ⟨_, List.getElem?_eq_getElem (by rw [M1.finishedLen]; exact hlt)⟩
  rw [vec_index_ok hb, bind_ok]
  have pop : Post (alloc.vec.Vec.resize core.clone.CloneUsize stack i3 0#usize) fun v =>
      v.val.length ≤ stack.val.length := by
    refine post_mono (post_spec (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i3 0#usize (by rfl))) ?_
    intro v hv
    rw [hv]
    simp [List.resize]
    omega
  split
  · exact post_bind pop fun v hv => post_ok.mpr ⟨trivial, fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  have hnf1 : ¬ Fin ms1 ps π := fun h => by
    rw [(flag_at I1.nodup htopπ).mp h] at hb
    cases hb
    simp_all
  obtain ⟨hgd, hsrt, hmd⟩ := I.good π (by simp)
  have hmd := hmd z rfl
  have hrows : ∀ σ, NG c dp π σ → Wait ms1 ps σ ∨ σ = π → AtRow σ := fun σ h h' =>
    required_rows I h (h'.imp_left (hs1.wait I.rnd.st σ).mp)
  have hnew : (alloc.vec.Vec.new eval.outcome.Place).val = [] := by simp
  refine post_bind (post_and (post_spec (advance_spec hrep hδ hZ I1 hroom htopπ hgd
    (fun _ h => by cases h; exact hmd) hsrt hnf1 hrows hnew))
    (required_advance_size E hrep hδ I1 hroom htopπ hgd hmd hsrt hrows hnew he)) ?_
  rintro ⟨r, ms2, W2, heap2, more, ⟨⟩⟩ ⟨hr, g1, g2⟩
  dsimp only at g1 g2 ⊢
  cases r with
  | Ok u3 =>
    have := g1.size fun s h => by cases h
    exact post_bind pop fun v hv => post_ok.mpr ⟨trivial, fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  | Err h =>
  cases h with
  | Stop s => exact post_ok.mpr ⟨Full.mono (stopOf_stop.mp (onStop_err.mp g1.stop)) (by omega), fun _ h => by cases h⟩
  | Need q =>
  have s2 := g1.size fun s h => by cases h
  obtain ⟨ps2, I2, -⟩ := hr
  dsimp only at I2 ⊢
  refine post_bind (eval_storage_room _) fun r h4 => ?_
  rw [show (alloc.vec.Vec.len more).val = more.val.length by simp] at h4
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h4 (by omega), fun _ h => by cases h⟩)
  refine post_bind (post_and (eval_query_machine_push_needs (st_held I2.st) q _ stack)
    (push_needs_count W2 q _ stack)) ?_
  rintro ⟨r, W3, st3, ⟨⟩⟩ ⟨⟨g3, g4, g5⟩, g6⟩
  rw [Lemma.Proofs.deref_val] at g3 g4 g5
  dsimp only at g3 g4 g5 g6
  have s3 : owedCut P b W3 heap2 ≤ _ := owedCut_le g4.size g6.ge
  have hh2 : held W2 heap2 ≤ owedCut P b W2 heap2 := held_le_owedCut _ _
  refine post_branch (fun _ hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  · exact post_ok.mpr ⟨trivial, fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  · exact post_residual (post_ok.mpr ⟨Full.mono g3 (by omega), fun _ h => by cases h⟩)

end Lemma.Size
