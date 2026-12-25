module
public import Proofs.Query.WorldRep
public import Proofs.Query.RustWays
public import Proofs.Query.RustPlaceTable
public import Proofs.QueryCutWorld

/-! `World::new` (`engine/src/core/eval/query/world.rs`): the world of a context with no place, no
walk and no global read stands for the Lean world of its kind (`WorldRep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The world of a round of `kind` before any round found something: that of the requests that widen
the request (`query`), or that of the first round of `required` (`Late.round`), at paths of as many rows
as the request makes, whose late reads give nothing. -/
noncomputable def worldOf (c : Ctx) : eval.query.world.Kind → Late.World
  | .Widening => wide c
  | .Accepting => Late.round c c.rowDepth (fun _ _ => False) (fun _ _ => False)

end Lemma.Link

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWays
  Lemma.Link.PathsSpec Lemma.Ir

open plan.occurrences.Direct.Insts

theorem try_places_new_direct :
    eval.query.table.PlaceTable.try_new directIds () = (do
      let t ← eval.query.table.PlaceTable.new
      ok (.Ok t,())) := by
  rw [places_new]
  unfold eval.query.table.PlaceTable.try_new QueryTable.directIds
  simp only [Lemma_irEvalTableIndexBuffer.index,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- **`World::new`**: the world of a context, of no place, and for the accepting world a context
whose request supplies nothing. -/
theorem world_new_proof {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (kind : eval.query.world.Kind) (hc : CtxRep ctx heap (worldOf c kind).ctx)
    (hw : WfCtx ctx heap) (hsm : CellsSmall heap) (hk : kind = .Accepting → ctx.request.entries.val = []) :
    eval.query.world.World.new ctx kind ⦃ W => W.ctx = ctx ∧ W.kind = kind ∧
      WorldRep ctx.program.exprs.nodes.val c (worldOf c kind) W heap [] ⦄ := by
  unfold eval.query.world.World.new eval.query.world.World.try_new
  simp only [try_places_new_direct,direct_new_ids,QueryWays.try_new_direct,
    plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer.begin_memo,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  cases kind <;> simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq,
    eval.query.world.Kind.read_discriminant, alloc.vec.Vec.is_empty, massert, hk]
  all_goals
    obtain ⟨pt, hpt, hptr⟩ := spec_imp_exists (placeTable_new_spec ctx.program.exprs.nodes.val heap)
    rw [hpt, bind_ok]
    simp only [eval.query.ways.NeedStack.new, bind_ok, eval.paths.Paths.new, eval.paths.PathIndex.new]
    obtain ⟨ws, hws, hwsl, hwsw, hwsr⟩ := spec_imp_exists (ways_new_spec 0)
    obtain ⟨is, his, hisr⟩ := spec_imp_exists idSet_new_spec
    simp only [his, bind_ok]
    obtain ⟨np, hnp, hnpi, -⟩ := Machine.named_new ctx c heap (Memo.ofEntries [])
    obtain ⟨mm, hmm, hme, hmx⟩ := spec_imp_exists MemoSpec.new_spec
    unfold eval.outcome.Memo.new at hmm
    rw [hmm, bind_ok, hws, bind_ok]
    obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
    rw [hkt, bind_ok, hnp, bind_ok, spec_ok]
    refine ⟨rfl, rfl, ?_⟩
    refine
      { ctx := hc
        wfCtx := hw
        small := hsm
        nodesEq := rfl
        table := hptr
        finishedLen := rfl
        waitingLen := rfl
        prevLen := rfl
        kind := by simp [worldOf, wide, Ir.World.whole, Late.round, Ir.Ctx.acceptingCh]
        askedLen := rfl
        idle := ⟨by simp [alloc.vec.Vec.new], ⟨List.nodup_nil, rfl, rfl, fun k i h => by simp at h,
          fun i lk h => by simp [alloc.vec.Vec.new] at h⟩, rfl,
          by simp [alloc.vec.Vec.new]⟩
        ways := hwsw
        placesRoom := by simp
        waysRoom := by rw [hwsl]; scalar_tac
        wayZero := ⟨by rw [hwsl]; exact Nat.one_pos, fun ρ => by simp⟩
        records := fun i π r h => by simp at h
        prev := fun i π r h => by simp at h
        prevNone := fun hc π _ o h => by simp [worldOf, wide, Ir.World.whole, Late.round, Ir.Ctx.acceptingCh] at hc h
        lateElem := fun hc π t h => by simp [worldOf, wide, Ir.World.whole, Late.round, Ir.Ctx.acceptingCh] at hc h
        later := ⟨[], hisr, by simp⟩
        asked := fun i v h => by simp [alloc.vec.Vec.new] at h
        paths := ⟨[], ⟨rfl, by simp [IxRep], rfl, fun h => absurd rfl h, fun i p f h => by simp at h,
          fun p hp => by simp at hp, fun p hp => by simp at hp⟩⟩
        named := fun _ => ⟨[], ⟨⟨by rw [hme]; exact .nil, hmx⟩, by simp, by simp, by simp⟩, hnpi⟩
        walks := fun _ => ⟨[], by simp [IxRep], rfl, fun k p wk h => by simp at h, by simp⟩
        globals := fun _ => ⟨⟨hktw, by simp [hkte]⟩, fun d l k h => by simp [keyGet, hkte] at h⟩ }

end Lemma.Link.QueryContract
