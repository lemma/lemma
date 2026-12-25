module
public import Proofs.Query.StableWideRound
public import Proofs.Query.StableWideFormRead
public import Proofs.Query.StableAcceptance

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open plan.occurrences.Direct.Insts
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure
open Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family

variable {z : Sizes} {P b gl : Nat} {rt : Rate}
  {nodes : List ir.program.Node} {c : Ctx} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

theorem wide_project (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (world : z.w₀ = c.widening c.ann)
    (T : St (some z) nodes c none S ms W heap ps)
    {frame e l : Usize} {Φ : Frame} {x : Expr} {ln : Nat} {ds : Finset Nat} {ty : Ty}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes e.val x) (hl : NatRep l ln)
    (hm : z.G ⟨Φ, .project x ln ds ty⟩)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    Post (eval.query.machine.Requireds.try_project_set Lemma_irEvalQueryMachineRequiredBuffer ms W heap ⟨frame,e⟩ l wanted ()) fun r =>
      Visit z.C z.ctx nodes c z.S P rt b gl W heap ps r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 := by
  have hwl : wanted.val.length ≤ z.C.insts := by rw [hwanted]; exact Nat.zero_le _
  have hq : PlaceRep nodes heap { frame, expr := e } ⟨Φ, x⟩ := ⟨hΦ, hx⟩
  obtain ⟨R,made⟩ := widening_state T.world
  rw [world] at R
  have hmo : Late.MadeP (wide c) c.ann z.S ⟨Φ, x⟩ :=
    needs_made (c := c) (stage_wide V.setup).fam R.table rfl (made _ hm) .operand
  unfold eval.query.machine.Requireds.try_project_set
  refine post_bind (direct_get_read _ _ _) ?_
  rintro ⟨r,ms1,⟨⟩⟩ stop
  dsimp only at stop
  refine post_branch (fun k1 hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨stop.mono False.elim,fun _ => ⟨⟨ps,(Goes.refl R).mono (Nat.zero_le _)⟩,hwl⟩⟩)
  erw [WorldStorage.direct_record]
  simp only [Std.bind_assoc]
  refine post_bind (post_and (post_spec (record_wide_spec V.setup V.rep V.step R.rep R.wf hq
      (Late.goodP_whole.mp hmo.1)))
    (viability_record (gl := gl) V R hq hmo)) ?_
  rintro ⟨r, W2, heap2⟩ ⟨hr,h1,h2⟩
  dsimp only at hr h1 h2
  simp only [uncurry,bind_ok]
  cases r with
  | Err s =>
    exact post_ok.mpr ⟨stopOf_stop.mpr (Full.mono h1 (by omega)), fun h => absurd rfl (h s)⟩
  | Ok rc =>
  obtain ⟨ps2,g,cap⟩ := h2 rc rfl
  obtain ⟨_,_,_,_,_,rep,_⟩ := hr
  have hW2 : WState none nodes c none W2 heap2 ps2 :=
    ⟨⟨wide c,stage_wide V.setup,⟨fun h => h.elim,fun h => by cases h⟩,
      g.rest.rep,wide_calm,fun _ h => by cases h⟩,g.rest.wf⟩
  dsimp only
  obtain ⟨js,run,repjs⟩ := spec_imp_exists (RequiredLoop.insts_of_spec rep.1)
  have hjs := (Link_WorldStorage_directInsts heap2 rc.rep cap.rep).out run
  have read := QueryTable.direct_copy_result (call := eval.query.world.try_insts_of
    (Lemma_irPlanTypingSlot _) heap2 rc.rep ()) run
  erw [read,bind_ok]
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
  refine post_branch (fun _ eq => ?_) (fun _ eq => ?_)
  swap
  · cases eq
  cases eq
  refine post_bind (post_and (post_spec (member_places_spec hW2 (js := alloc.vec.Vec.deref js)
    (by simpa [alloc.vec.Vec.deref] using repjs) hl)) (eval_query_machine_member_places _ heap2 _ _)) ?_
  rintro ⟨r,heap3,⟨⟩⟩ ⟨result,h3,h4,h5⟩
  have hjl : (alloc.vec.Vec.deref js).val.length ≤ z.C.insts := by rwa [Lemma.Proofs.deref_val]
  dsimp only at result h3 h4 h5 ⊢
  have size := g.size
  have hch : heap2.cells.val.length ≤ owes c z.S P rt b gl W2 heap2 ps2 := by
    refine le_trans ?_ (held_le_owes _ _ _)
    unfold held
    omega
  refine post_branch (fun qs hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · dsimp only at result
    subst result
    exact post_residual (post_ok.mpr ⟨h3.mono fun f => f.mono (by omega),fun h => absurd rfl (h _)⟩)
  obtain ⟨ext,wf,small,_⟩ := result
  have growth := h5.size
  have g3 : Goes z.C z.ctx nodes c z.S P rt b gl (z.C.insts + 1) W heap ps W2 heap3 ps2 :=
    (g.trans (accepting_goes (k := z.C.insts) g.rest ext wf small (by omega))).mono (by omega)
  have hql : (alloc.vec.Vec.deref qs).val.length ≤ z.C.insts := by rw [Lemma.Proofs.deref_val]; exact h4.trans hjl
  refine post_bind (post_and (post_spec (table_room_spec _)) (eval_query_table_room _)) ?_
  rintro r0 ⟨he,h0⟩
  refine post_branch (fun _ hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · dsimp only at he
    subst he
    rw [show (alloc.vec.Vec.len heap3.cells).val = heap3.cells.val.length by simp] at h0
    exact post_residual (post_ok.mpr ⟨h0.mono fun f => f.mono (by omega),fun h => absurd rfl (h _)⟩)
  refine post_bind (post_and (eval_query_machine_Requireds_lacking g3.rest.held ms1 _) (lacking_read W2 ms1 _)) ?_
  rintro ⟨r,ms4,W4,⟨⟩⟩ ⟨⟨_,length,_⟩,stop4,eq4⟩
  dsimp only at length stop4 eq4 ⊢
  subst W4
  refine post_branch (fun out hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨stop4.mono False.elim,fun _ => ⟨⟨ps2,g3⟩,hwl⟩⟩)
  refine post_bind (post_true _) fun bb _ => ?_
  split
  · refine post_bind (inter_of_read _ _ _) ?_
    rintro ⟨r,ms5,W5,⟨⟩⟩ ⟨stop5,eq5⟩
    dsimp only at stop5 eq5 ⊢
    subst W5
    refine post_branch (fun k2 hr => ?_) (fun e hr => ?_) <;> subst hr
    · refine written (direct_key_union_writes _ _) fun k3 => ?_
      simp only [uncurry,bind_ok]
      exact post_ok.mpr ⟨trivial,fun _ => ⟨⟨ps2,g3⟩,hwl⟩⟩
    · exact post_residual (post_ok.mpr ⟨stop5.mono False.elim,fun _ => ⟨⟨ps2,g3⟩,hwl⟩⟩)
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr
      ⟨stopOf_need.mpr trivial,fun _ => ⟨⟨ps2,g3⟩,le_trans length hql⟩⟩

end Lemma.Size
