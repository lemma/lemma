module
public import Proofs.Plan.RoomSpots
public import Proofs.Plan.RoomItems

/-! A successful room check supplies the index bounds of the planner. For
the encoding of a program and its evidence, every rejection exceeds the
declared work available on the target. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open PlanRoom TableSpec

theorem measured_room {rp ra P A} (h : ProgramRep rp P) (wf : WfProgram rp)
    (ann : AnnRep ra P A) (wa : WfAnnotations ra) (hp : P.Representable) :
    ∃ r, plan.room.room rp ra = .ok r ∧
      match r with
      | .Ok () => P.Fits ∧ 64 * Annotations.spotNodes P A ≤ Usize.max ∧ DataRoom rp ra
      | .Err s => RoomStop rp ra P A s := by
  obtain ⟨k, largest, spec⟩ := items_spec h ra
  have stop : stepRoom < items rp ra k + Annotations.spotNodes P A →
      RoomStop rp ra P A .Index := by
    intro over
    refine ⟨rfl, ?_⟩
    intro sized fits
    rw [← wordLimit_bits, wordLimit_usize] at fits
    have room : planWork P A ≤ stepRoom := by omega
    exact (not_le_of_gt over) ((items_work h wf hp sized largest room).trans room)
  obtain ⟨r, hr, count⟩ := spec_imp_exists spec
  unfold plan.room.room
  rw [hr, bind_ok]
  cases r with
  | Err s =>
    obtain ⟨rfl, over⟩ := count
    refine ⟨.Err .Index, ?_, stop (by omega)⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok n =>
    obtain ⟨eq, room⟩ := count
    obtain ⟨fits, data⟩ := items_fit h wf hp largest (eq ▸ room)
    obtain ⟨sizes, hs, len, trees⟩ := spec_imp_exists
      (tree_sizes_spec (alloc.vec.Vec.deref ra.nodes) (by rw [deref_val]; exact wa.1))
    rw [deref_val] at len trees
    have ev : Evidence ra P A (alloc.vec.Vec.deref sizes) :=
      ⟨ann, by rw [deref_val, len], by rw [deref_val]; exact trees⟩
    have members : ra.members.val.length + 1 ≤ Usize.max := by
      unfold DataRoom at data
      have := nodeLimit_room.1
      have := nodeLimit_large
      omega
    obtain ⟨index, hi, idx⟩ := spec_imp_exists (member_ann_table_spec ra members)
    obtain ⟨r, ht, total⟩ := spec_imp_exists (count_trees_spec ev idx h n room)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hs, hi, ht]
    cases r with
    | Err s =>
      obtain ⟨rfl, over⟩ := total
      refine ⟨.Err .Index, ?_, stop (by omega)⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok paid =>
      obtain ⟨sum, space⟩ := total
      refine ⟨.Ok (), by simp only [bind_ok], fits A (by omega), ?_, data⟩
      omega

theorem roomRefines : RoomRefines := by
  intro rp ra P A h wf ann wa hp ha
  obtain ⟨r,call,post⟩ := measured_room h wf ann wa hp
  refine ⟨r,call,?_⟩
  cases r with
  | Err => exact post
  | Ok => exact ⟨post.1,⟨ha.1,lt_nodeLimit ha.2.1 post.2.1,ha.2.2⟩,post.2.2⟩

end Lemma.Link
