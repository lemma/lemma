module
public import Proofs.Query.SizeRequiredPath
public import Proofs.Query.RequiredProject

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size

open Lemma.Link.RequiredLoop Lemma.Link.QueryTable plan.occurrences.Direct.Insts eval.query.machine

def FormRead (k : Nat) (ms : Requireds) (w : eval.query.world.World) (h : eval.heap.Heap)
    (wanted : alloc.vec.Vec eval.outcome.Place) (r : RawRule Unit) : Prop :=
  OnStop r.1 False ∧ (∃ paths, r.2.2.1 = {w with paths := paths}) ∧
  (ms.collect_keys = false → r.2.2.1 = w) ∧ Grew h k r.2.2.2.1 ∧ r.2.2.2.2.1 = wanted

theorem direct_positions_write (h : eval.heap.Heap) (frame : Usize) :
    Post (eval.cells.try_positions (Lemma_irPlanTypingSlot _) h frame ()) Writes := by
  unfold eval.cells.try_positions eval.cells.try_positions_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨f,⟨⟩,v⟩ _
  unfold eval.cells.try_positions_loop.body
  refine post_bind (post_true _) fun o _ => ?_
  cases o with
  | none => exact post_ok.mpr ⟨_,rfl⟩
  | some p =>
    obtain ⟨row,parent⟩ := p
    simp only [Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial

theorem form_read_direct (w : eval.query.world.World) (h : eval.heap.Heap)
    (ms : eval.query.machine.Requireds) (p : eval.outcome.Place)
    (wanted : alloc.vec.Vec eval.outcome.Place) {n : ir.program.Node}
    (hn : w.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hp : ∀ e l ds ty, n ≠ .Project e l ds ty)
    (k : Nat) (cell : match n with | .Name _ | .Given _ _ => 1 ≤ k | _ => True) :
    Post (ms.try_form_set Lemma_irEvalQueryMachineRequiredBuffer w h p wanted ()) (FormRead k ms w h wanted) := by
  have empty : Post (emptyRule directIds ms w h wanted ()) (FormRead k ms w h wanted) := by
    refine post_mono (post_spec (empty_rule_spec _ _ _ _)) ?_
    rintro r ⟨_,rfl,-⟩
    exact ⟨trivial,⟨_,rfl⟩,fun _ => rfl,(Grew.refl h).mono (Nat.zero_le _),rfl⟩
  unfold Requireds.try_form_set
  refine post_bind (post_true _) fun inst _ => ?_
  rw [Lemma.Link.HeapSpec.vec_index_ok hn, bind_ok]
  cases n with
  | Project e l ds ty => exact absurd rfl (hp e l ds ty)
  | Violate => exact post_ok.mpr ⟨trivial,⟨_,rfl⟩,fun _ => rfl,(Grew.refl h).mono (Nat.zero_le _),rfl⟩
  | Choose =>
    refine post_bind (direct_choose_read _ _ _ _ _) ?_
    rintro ⟨r,ms1,w1,⟨⟩⟩ ⟨stop,eq⟩
    exact post_ok.mpr ⟨stop,⟨w.paths,eq⟩,fun _ => eq,(Grew.refl h).mono (Nat.zero_le _),rfl⟩
  | And | Or =>
    refine post_bind (post_true _) fun _ _ => ?_
    split
    · exact empty
    simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
      eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (post_true _) fun _ _ => post_bind (direct_inter_read _ _ _) ?_
    rintro ⟨r,ms1,w1,⟨⟩⟩ ⟨stop,eq⟩
    exact post_ok.mpr ⟨stop,⟨w.paths,eq⟩,fun _ => eq,(Grew.refl h).mono (Nat.zero_le _),rfl⟩
  | Name =>
    refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun o _ => ?_
    cases o with
    | none => exact empty
    | some m =>
      simp only [Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc,uncurry,bind_ok,
        eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
      refine post_bind (eval_cells_make_frame _ _ _) ?_
      rintro ⟨q,h1⟩ grew
      refine post_bind (direct_get_read _ _ _) ?_
      rintro ⟨r,ms1,⟨⟩⟩ stop
      exact post_ok.mpr ⟨stop,⟨_,rfl⟩,fun _ => rfl,grew.mono cell,rfl⟩
  | Given =>
    refine post_bind (post_true _) fun o _ => ?_
    cases o with
    | none =>
      refine post_bind (post_true _) fun _ _ => ?_
      split
      swap
      · exact empty
      rename_i mode
      dsimp only
      split
      swap
      · exact empty
      refine post_bind (direct_path_writes _ _ _ _) ?_
      rintro ⟨r,paths,⟨⟩⟩ ⟨pf,eq⟩
      dsimp only at eq
      subst r
      simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      split
      · refine written direct_none_writes fun ks => ?_
        simp only [uncurry,bind_ok]
        exact post_ok.mpr ⟨trivial,⟨_,rfl⟩,by simp [mode],(Grew.refl h).mono (Nat.zero_le _),rfl⟩
      simp only [direct_new_ids,Lemma_irEvalStepsApplicationBuffer.extend,direct_insert_id,
        Std.bind_assoc,uncurry,bind_ok]
      refine post_bind (post_true _) fun _ _ => post_bind (eval_cells_path_push _ _ _) ?_
      rintro ⟨i,h1⟩ grew
      exact post_bind (post_true _) fun ⟨_,_⟩ _ =>
        post_ok.mpr ⟨trivial,⟨_,rfl⟩,by simp [mode],grew.mono cell,rfl⟩
    | some t =>
      refine post_bind (post_true _) fun o _ => ?_
      cases o with
      | none => exact empty
      | some q =>
        refine post_bind (direct_get_read _ _ _) ?_
        rintro ⟨r,ms1,⟨⟩⟩ stop
        exact post_ok.mpr ⟨stop,⟨_,rfl⟩,fun _ => rfl,(Grew.refl h).mono (Nat.zero_le _),rfl⟩
  | Binder =>
    refine written (direct_positions_write _ _) fun positions => ?_
    simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (post_true _) fun o _ => ?_
    cases o with
    | none => exact empty
    | some t =>
      dsimp only
      split
      swap
      · exact empty
      refine post_bind (post_true _) fun _ _ => ?_
      split
      swap
      · exact empty
      refine post_bind (post_true _) fun o _ => ?_
      cases o with
      | none => exact empty
      | some q =>
        refine post_bind (direct_get_read _ _ _) ?_
        rintro ⟨r,ms1,⟨⟩⟩ stop
        exact post_ok.mpr ⟨stop,⟨_,rfl⟩,fun _ => rfl,(Grew.refl h).mono (Nat.zero_le _),rfl⟩
  | _ => exact empty

end Lemma.Size
