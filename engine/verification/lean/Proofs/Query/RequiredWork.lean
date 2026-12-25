module

public import Proofs.Bounds.Round
public import Proofs.Query.WorkStart
public import Proofs.Query.SizeRequired
public import Proofs.Query.RequiredParts

/-! **The work of `required`** (`requiredCost`, `requiredWork_holds`): a formula in the counts of the places, the
instances and the runs of the world of the requests that a plan may accept, and in the sizes of the program.
`required` does not stop when the machine has the indices that the heap it starts in and this work ask. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QueryContract Lemma.Link.RequiredLoop Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Link.QueryTop

/-- What a call of `World::ensure` adds at most in the world of the requests that a plan may accept. No
request gives a value there, so no value has a cost. -/
noncomputable def requiredEnsureCost (c : Ctx) (S : Start) : Nat :=
  let w := c.possible c.ann
  let C := capsOf (bare c) w S
  min (weightedEnsureLen w c.ann S C c.prog.mostParts (bare c).requestPaths 0
      (w.places c.ann S) (w.runs c.ann S) (w.width c.ann S) (w.cost c.ann S))
    (ensureLen C c.prog.mostParts (bare c).requestPaths 0 (w.places c.ann S) (w.runs c.ann S)
      (w.width c.ann S) (w.cost c.ann S) (w.asks c.ann S))

/-- The uniform ceiling keeps the comparison valid for arbitrary contexts.
Every counted accepting world uses exactly its local retry costs. -/
theorem requiredEnsureCost_countable {c : Ctx} {S : Start}
    (counted : Countable (c.possible c.ann) c.ann S) :
    let w := c.possible c.ann
    requiredEnsureCost c S = weightedEnsureLen w c.ann S (capsOf (bare c) w S) c.prog.mostParts
      (bare c).requestPaths 0 (w.places c.ann S) (w.runs c.ann S) (w.width c.ann S) (w.cost c.ann S) :=
  min_eq_left (weightedEnsure_le (bounds counted) (capsOf_caps (c := bare c)))

/-- What `required` adds to the heap and its tables, at the place `π`: the first way, a call of `World::ensure` for
each place, and the sets of keys of the rounds. -/
noncomputable def requiredCost (c : Ctx) (π : Place) : Nat :=
  let w := c.possible c.ann
  let S := π.frame.start
  let P := w.places c.ann S
  1 + P * requiredEnsureCost c S + requiredAdds P (2 + 2 * c.prog.mostParts) (w.forms c.ann S)

theorem needs_within (nodes : List ir.program.Node) (P : Program) :
    NodesWithin nodes P needLen (2 + 2 * P.mostParts) := by
  intro i n x hn hx hp
  have h := Program.parts_le hp
  have hst : (QueryRequired.strictIds n).length ≤ x.parts.length :=
    ((QueryRequired.strictIds_rep hx hn).length_eq).le.trans (QueryTop.strictParts_le_parts x)
  have hids : ∀ {v : alloc.vec.Vec Usize} {es : List Expr}, List.Forall₂ (ExprRep nodes) (ids v) es →
      v.val.length = es.length := fun he => by rw [← he.length_eq]; simp [ids]
  have h2 : formLen n ≤ 2 + x.parts.length := by
    cases n with
    | And v =>
      cases hx <;> rename_i hnode <;> rw [hn] at hnode <;> cases hnode
      rename_i he
      exact (hids he).le.trans (Nat.le_add_left _ _)
    | Or v =>
      cases hx <;> rename_i hnode <;> rw [hn] at hnode <;> cases hnode
      rename_i he
      exact (hids he).le.trans (Nat.le_add_left _ _)
    | Choose d bs t =>
      cases hx <;> rename_i hnode <;> rw [hn] at hnode <;> cases hnode
      rename_i hb _
      have := Lemma.Link.s1_branches_length hb
      simp only [formLen, Expr.parts, List.length_cons, List.length_flatMap, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul]
      omega
    | _ => exact Nat.le_add_right _ _
  unfold needLen
  omega

theorem valueCost_bare (c : Ctx) : (bare c).valueCost = 0 := by
  simp [Ctx.valueCost, Ctx.mostOfValues]

variable {c : Ctx} {π : Place}

/-- What bounds the sizes of `required` of the place of an entry. -/
theorem cutEnv {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    (G : Place → Prop) :
    CutEnv nodes c (some c.rowDepth) ⟨capsOf (bare c) (c.possible c.ann) e.place.frame.start, ctx, e.place.frame.start,
      c.possible c.ann, G⟩ ((c.possible c.ann).places c.ann e.place.frame.start)
      (requiredEnsureCost c e.place.frame.start) := by
  have hS' : Setup (bare c) (bare c).ann := QueryDepthW.TS.setup_none hS
  have counted := countable_possible hS (Works.entries_hold hS hT e he)
  have B : Bounds (c.possible c.ann) (bare c).ann e.place.frame.start _ _ _ _ _ _ :=
    bounds counted
  have hseen : ∀ {w : Late.World} {D : Place → Prop}, w.cut → Calm (bare c) c.rowDepth w D →
      Late.MadeTable w (bare c).ann e.place.frame.start →
      Seen w (c.possible c.ann) (bare c).ann e.place.frame.start := by
    intro w D hc hC hM
    obtain ⟨O, E, rfl, T⟩ := hC hc
    exact seen_round hS' T hM
  rw [requiredEnsureCost_countable counted]
  refine ⟨fun _ hc hC hM _ hn h => made_length (c := bare c) (hseen (hc.mpr rfl) hC hM) B hn h, ?_, ?_⟩
  · unfold weightedEnsureLen RetryMode.ensure
    exact Nat.le_add_right _ _
  · intro w wd heap ps pi π hSt hc hC R hp hm
    refine post_mono (ensure_weighted (c := bare c) (t := 0) hSt (RequiredLoop.representable_none hrep) hδ B capsOf_caps
      (junctions_within _ _) (fun _ _ h => by cases h) (fun w' D _ hN hC' hM' => hseen (hN.2.1 (hc.mpr rfl)) hC' hM')
      R hC hp hm) ?_
    rintro r ⟨h1, -, h2⟩
    refine ⟨h1, fun id hid => ?_⟩
    obtain ⟨w', ps', g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := h2 id hid
    exact ⟨w', ps', g1, g2, g3, g4, g5, g6, g7, g8⟩

/-- The initial accepting world pays for the same rounds in both modes.
The heap may already contain the widening world's records. -/
theorem accepting_start_exact {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {es : List Entry}
    {e : Entry} (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es)
    (hrep : c.Fits) (hδ : c.δ = δRust) (hc : CtxRep ctx heap1 c) (hwf : WfCtx ctx heap1)
    {W : eval.query.world.World} (hWc : W.ctx = requiredCtx ctx) (hWk : W.kind = .Accepting)
    (hW : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W heap1 [])
    (hways : W.ways.ways.val.length = 1) (hglob : W.global_sets.val = []) (hprev : W.prev.val = []) :
    let start := e.place.frame.start
    let world := c.possible c.ann
    let z : Sizes := ⟨capsOf (bare c) world start, requiredCtx ctx, start, world, fun σ => σ = e.place⟩
    let P := world.places c.ann start
    let b := requiredEnsureCost c start
    CutEnv ctx.program.exprs.nodes.val c (some c.rowDepth) z P b ∧
    WState (some z) ctx.program.exprs.nodes.val c (some c.rowDepth) W heap1 [] ∧ z.G e.place ∧
    owedCut P b W heap1 + requiredAdds P (2 + 2 * c.prog.mostParts) z.C.insts ≤
      heap1.cells.val.length + requiredCost c e.place := by
  have hS' : Setup (bare c) (bare c).ann := QueryDepthW.TS.setup_none hS
  have hctx : CtxRep (requiredCtx ctx) heap1 (bare c) := ⟨hc.1, hc.2.1, emptyRequest_rep heap1, hc.2.2.2⟩
  have hwfm : WfCtx (requiredCtx ctx) heap1 := ⟨hwf.1, hwf.2.1, hwf.2.2.1, emptyRequest_wf heap1, hwf.2.2.2.2⟩
  have hentry := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  set S := e.place.frame.start with hSd
  set w₀ := c.possible c.ann with hw₀
  set z : Sizes := ⟨capsOf (bare c) w₀ S, requiredCtx ctx, S, w₀, fun σ => σ = e.place⟩ with hz
  have E : CutEnv ctx.program.exprs.nodes.val c (some c.rowDepth) z (w₀.places c.ann S) (requiredEnsureCost c S) :=
    cutEnv hS hT he hrep hδ _
  have hT0 : Late.MadeTable (worldOf c .Accepting) c.ann S := ⟨fun h => h.elim, fun h => h.elim⟩
  have hW' : WorldRep ctx.program.exprs.nodes.val (bare c) (worldOf c .Accepting) W heap1 [] :=
    { hW with named := fun h => by rw [hWk] at h; cases h }
  have hd : Done W [] = fun _ => False := by
    funext ρ
    simp [WorldEnsure.Done]
  have hR : Rested (capsOf (bare c) w₀ S) (requiredCtx ctx) ctx.program.exprs.nodes.val (bare c)
      (worldOf c .Accepting) w₀ S W heap1 [] :=
    rested_new hctx hwfm (Set.finite_empty.subset fun k h => h rfl) (by rw [valueCost_bare]; unfold Full; omega)
      hW' hWc hprev (fun _ _ _ h => h) hT0
  have hWS : WState (some z) ctx.program.exprs.nodes.val c (some c.rowDepth) W heap1 [] := by
    refine ⟨⟨worldOf c .Accepting, stage_round hS' rfl (Late.table_empty (bare c) c.rowDepth), ⟨fun _ => rfl, fun _ => trivial⟩, hW',
      fun _ => ⟨_, _, rfl, ?_⟩, fun z' hz' => ?_⟩, hwf.2.2.1⟩
    · rw [hd]
      exact Late.Settled.start (bare c) c.rowDepth
    · cases hz'
      refine ⟨hR, fun σ hσ => ?_⟩
      cases hσ
      exact ⟨hentry.1, Works.hold_start (fun i h => .start h) fun Φ op t j h => .start h⟩
  have hstart : owedCut (w₀.places c.ann S) (requiredEnsureCost c S) W heap1 ≤
      heap1.cells.val.length + 1 + w₀.places c.ann S * requiredEnsureCost c S := by
    have h1 : W.table.places.val.length = 0 := by rw [hW.table.1.length_eq]; rfl
    have h2 := Nat.mul_le_mul_right (requiredEnsureCost c S)
      (Nat.sub_le (w₀.places c.ann S) (W.finished.val.count true))
    unfold owedCut held
    rw [h1, hways, hglob, List.length_nil]
    omega
  refine ⟨E, hWS, rfl, ?_⟩
  have eq : requiredCost c e.place = 1 + w₀.places c.ann S * requiredEnsureCost c S +
      requiredAdds (w₀.places c.ann S) (2 + 2 * c.prog.mostParts) (w₀.forms c.ann S) := rfl
  rw [eq, show z.C.insts = w₀.forms c.ann S from rfl]
  omega

theorem accepting_start_at {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {es : List Entry}
    {e : Entry} (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es)
    (hrep : c.Fits) (hδ : c.δ = δRust) (hc : CtxRep ctx heap1 c) (hwf : WfCtx ctx heap1)
    {W : eval.query.world.World} (hWc : W.ctx = requiredCtx ctx) (hWk : W.kind = .Accepting)
    (hW : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W heap1 [])
    (hways : W.ways.ways.val.length = 1) (hglob : W.global_sets.val = []) (hprev : W.prev.val = []) :
    ∃ (z : Sizes) (P b : Nat), P = (c.possible c.ann).places c.ann e.place.frame.start ∧
      CutEnv ctx.program.exprs.nodes.val c (some c.rowDepth) z P b ∧
      WState (some z) ctx.program.exprs.nodes.val c (some c.rowDepth) W heap1 [] ∧ z.G e.place ∧
      owedCut P b W heap1 + requiredAdds P (2 + 2 * c.prog.mostParts) z.C.insts ≤
        heap1.cells.val.length + requiredCost c e.place := by
  exact ⟨⟨capsOf (bare c) (c.possible c.ann) e.place.frame.start, requiredCtx ctx, e.place.frame.start,
    c.possible c.ann, fun σ => σ = e.place⟩, _, requiredEnsureCost c e.place.frame.start, rfl, accepting_start_exact hS hT he hrep hδ hc hwf hWc hWk hW hways hglob hprev⟩

theorem accepting_start {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {es : List Entry}
    {e : Entry} (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es)
    (hrep : c.Fits) (hδ : c.δ = δRust) (hc : CtxRep ctx heap1 c) (hwf : WfCtx ctx heap1)
    {W : eval.query.world.World} (hWc : W.ctx = requiredCtx ctx) (hWk : W.kind = .Accepting)
    (hW : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W heap1 [])
    (hways : W.ways.ways.val.length = 1) (hglob : W.global_sets.val = []) (hprev : W.prev.val = []) :
    ∃ (z : Sizes) (P b : Nat), CutEnv ctx.program.exprs.nodes.val c (some c.rowDepth) z P b ∧
      WState (some z) ctx.program.exprs.nodes.val c (some c.rowDepth) W heap1 [] ∧ z.G e.place ∧
      owedCut P b W heap1 + requiredAdds P (2 + 2 * c.prog.mostParts) z.C.insts ≤
        heap1.cells.val.length + requiredCost c e.place := by
  obtain ⟨z,P,b,_,h⟩ := accepting_start_at hS hT he hrep hδ hc hwf hWc hWk hW hways hglob hprev
  exact ⟨z,P,b,h⟩

/-- All inspected frames were already included in the accepting world.
The cost of one round covers the entire marked prefix, including the
extra cell that the heap room check needs. -/
theorem inspection_budget (c : Ctx) (π : Place) :
    (c.possible c.ann).places c.ann π.frame.start + 1 + c.prog.mostParts ≤ requiredCost c π := by
  let P := (c.possible c.ann).places c.ann π.frame.start
  let i := (c.possible c.ann).forms c.ann π.frame.start
  let e := 2 + 2 * c.prog.mostParts
  have work : e ≤ requiredRoundAdds P e i := by
    have steps : 1 ≤ roundSteps P i := by unfold roundSteps; omega
    have := Nat.mul_le_mul_right (requiredStepAdds e i) steps
    unfold requiredRoundAdds
    simp only [one_mul] at this
    unfold requiredStepAdds at *
    omega
  have paid : P + 1 + e ≤ requiredAdds P e i := by
    have enough : 1 ≤ requiredRoundAdds P e i := by unfold requiredRoundAdds; omega
    have := Nat.mul_le_mul_left P enough
    unfold requiredAdds
    rw [Nat.add_mul,one_mul]
    omega
  change P + 1 + c.prog.mostParts ≤ 1 + P * requiredEnsureCost c π.frame.start + requiredAdds P e i
  unfold e at *
  omega

end Lemma.Size
