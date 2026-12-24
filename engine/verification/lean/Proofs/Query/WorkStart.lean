module

public import Proofs.Query.SizeClose
public import Proofs.Query.WorkCaps
public import Proofs.Query.ContractsBase
public import Proofs.WorksRuns

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QueryContract Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

/-- The caps of what a query in the world `w` reads and records, when it starts with `S`. -/
noncomputable def capsOf (c : Ctx) (w : World) (S : Start) : Caps where
  places := w.places c.ann S
  walk := w.instances c.ann S
  insts := w.forms c.ann S
  lists := 1
  len := w.listLen c.ann S
  elems := w.elems c.ann S
  members := c.prog.mostMembers
  keys := c.prog.mostKeys
  apps := c.prog.applicationCount c.ann
  tree := c.valueCost
  units := c.valueUnits
  path := c.valuePath

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {w₀ : World} {S : Start}

theorem usize_max_lt {n : Nat} (h : 64 * n < 2 ^ Usize.numBits) : ¬ Full n := by
  have e : Usize.max = 2 ^ Usize.numBits - 1 := by simp [Usize.max]
  unfold Full
  omega

theorem capsOf_caps : CapsOf (capsOf c w₀ S) (w₀.places c.ann S) (w₀.instances c.ann S) (w₀.forms c.ann S) (w₀.listLen c.ann S)
    (w₀.elems c.ann S) :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, Nat.le_refl _⟩

/-- A new world holds one way. -/
theorem world_new_held (kind : eval.query.world.Kind) :
    Post (eval.query.world.World.new ctx kind) fun W => W.ways.ways.val.length = 1 ∧ W.global_sets.val = [] ∧
      W.prev.val = [] ∧ W.globals.entries.val = [] := by
  unfold eval.query.world.World.new eval.query.world.World.try_new
  simp only [try_places_new_direct,direct_new_ids,QueryWays.try_new_direct,
    plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer.begin_memo,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_spec (QueryWays.ways_new_spec 0)) fun ws hws => ?_
  refine post_bind (post_spec TableSpec.new_spec) fun kt hkt => ?_
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  exact post_ok.mpr ⟨hws.1, rfl, rfl, hkt.1⟩

/-- A new world holds no place: it is at rest. -/
theorem rested_new {w : Late.World} {W : eval.query.world.World} (hctx : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hfin : {k | c.req k ≠ none}.Finite) (hroom : ¬ Full c.valueCost)
    (hW : WorldRep ctx.program.exprs.nodes.val c w W heap []) (hWc : W.ctx = ctx) (hprev : W.prev.val = [])
    (hout : w.cut → ∀ π o, ¬ w.out π o) (hT : Late.MadeTable w c.ann S) :
    Rested (capsOf c w₀ S) ctx ctx.program.exprs.nodes.val c w w₀ S W heap [] := by
  have hrec : W.table.records.val = [] := List.length_eq_zero_iff.mp (by rw [hW.table.2.2.1]; rfl)
  have hf : W.finished.val = [] := List.length_eq_zero_iff.mp (by rw [hW.finishedLen]; rfl)
  refine ⟨hW, hwf.2.2.1, fun i ρ h => by simp at h, ?_, ⟨hWc, progCap_of hctx hwf hfin rfl rfl rfl rfl, ?_, ?_, ?_,
    fun v hv => named_within hctx hwf.2.2.1 hfin hroom hv⟩, fun hc π o h => absurd h (hout hc π o), hT⟩
  · exact ⟨by simp [hf], fun i r h => by simp [hf] at h, fun r h => by simp [hprev] at h⟩
  · intro r h; simp [hrec] at h
  · intro r h; simp [hprev] at h
  · simp [hf]

end Lemma.Size
