module
public import Proofs.Room.Q48Facts

/-! `plan::room::query_room`, the last part (`qrD`, the code of the Rust from `size_reads` on): the 43
vectors of `Program.queryRoom` and their greatest. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The code of `query_room` from `size_reads` on. -/
def qrD (program : ir.program.Program) (kk keys rho_max v dc pid meets edges rr_static mg ins1 gst1 i4 : U128)
    (folds2 : plan.room.Folds) (reg : plan.room.Regions) : Result U128 := do
  let size_reads ← plan.room.min 1#u128 i4
  let rdm ← plan.room.max folds2.rdmax size_reads
  let rrm ← plan.room.max folds2.rrmax size_reads
  let i26 ← plan.bound.sat_mul 2#u128 dc
  let nodes ← plan.bound.sat_add 1#u128 i26
  let i27 ← plan.room.max rrm folds2.elmax
  let i28 ← plan.room.max folds2.famax folds2.vmax
  let rec_set ← plan.room.max i27 i28
  let i29 ← plan.bound.sat_mul v plan.room.B_CELL
  let i30 ← plan.room.table_bytes v
  let i31 ← plan.bound.sat_mul v plan.room.B_OPT_USIZE
  let i32 ← plan.bound.sat_mul rdm plan.room.B_PLACE
  let i33 ← plan.bound.sat_add 3#u128 folds2.vmax
  let i34 ← plan.bound.sat_mul rdm i33
  let i35 ← plan.bound.sat_mul i34 plan.room.B_OUTCOME
  let i36 ← plan.bound.sat_add rdm 1#u128
  let i37 ← plan.bound.sat_mul i36 plan.room.B_ENTRY
  let i38 ← plan.room.table_bytes i36
  let i39 ← plan.bound.sat_mul i33 plan.room.B_OUTCOME
  let i40 ← plan.bound.sat_mul folds2.partsmax plan.room.B_PLACE
  let i41 ← plan.bound.sat_add 1#u128 keys
  let i42 ← plan.bound.sat_mul folds2.lmax i41
  let i43 ← plan.bound.sat_mul i42 plan.room.B_OUTCOME
  let i44 ← plan.bound.sat_mul reg.hren plan.room.B_KEY_ENTRY
  let i45 ← plan.room.table_bytes reg.hren
  let i46 ← plan.bound.sat_mul pid plan.room.B_RECORD
  let i47 ← plan.bound.sat_mul pid plan.room.B_PLACE
  let i48 ← plan.bound.sat_mul pid plan.room.B_VEC
  let i49 ← plan.room.table_bytes pid
  let i50 ← plan.bound.sat_mul rho_max plan.room.B_SWAP
  let i51 ← plan.bound.sat_add rho_max 1#u128
  let i52 ← plan.bound.sat_mul i51 plan.room.B_REACHED
  let i53 ← plan.bound.sat_mul 2#u128 kk
  let i54 ← plan.bound.sat_add i53 2#u128
  let i55 ← plan.room.table_bytes i54
  let i56 ← plan.bound.sat_add i53 2#u128
  let i57 ← plan.bound.sat_mul i51 i56
  let i58 ← plan.room.table_bytes i57
  let i59 ← plan.room.table_bytes rec_set
  let i60 ← plan.bound.sat_mul nodes plan.room.B_CONTEXT
  let i61 ← plan.bound.sat_mul nodes plan.room.B_ID_SET
  let i62 ← plan.bound.sat_mul dc plan.room.B_KEY_ENTRY
  let i63 ← plan.room.table_bytes dc
  let i64 ← plan.bound.sat_mul meets plan.room.B_GIVEN_AT
  let i65 ← plan.bound.sat_mul meets plan.room.B_PLACE
  let i66 ← plan.bound.sat_mul edges plan.room.B_EDGE
  let i67 ← plan.bound.sat_mul edges plan.room.B_KEY_ENTRY
  let i68 ← plan.room.table_bytes edges
  let i69 ← plan.bound.sat_mul dc plan.room.B_KEY_SET
  let i70 ← plan.bound.sat_add dc rr_static
  let i71 ← plan.bound.sat_mul i70 plan.room.B_PLACE
  let i72 ← plan.bound.sat_mul mg plan.room.B_ID_SET
  let i73 ← plan.bound.sat_mul reg.sw plan.room.B_CLASS_EDGE
  let i74 ← plan.bound.sat_mul ins1 plan.room.B_USIZE
  let i75 ← plan.bound.sat_mul ins1 plan.room.B_ID_SET
  let i76 ← plan.bound.sat_mul gst1 plan.room.B_GLOBAL_STEP
  let i77 ← plan.bound.sat_mul ins1 plan.room.B_KEY_ENTRY
  let i78 ← plan.room.table_bytes ins1
  let i79 ← plan.bound.sat_mul dc plan.room.B_PLACE
  let i80 ← plan.bound.sat_mul i4 plan.room.B_VEC
  let i81 := alloc.vec.Vec.len program.measures
  let i82 ← lift (UScalar.cast .U128 i81)
  let i83 ← plan.bound.sat_mul i82 plan.room.B_INTEGER
  let i84 ← eval.query.hnf.ROOM_LIMBS
  let i85 ← lift (UScalar.cast .U128 i84)
  let i86 ← plan.bound.sat_mul i85 plan.room.B_LIMB
  let s12 ←
    lift (Array.to_slice
      (Array.make 43#usize [
        i29, i30, i31, i32, i35, i37, i38, i39, i40, i43, i44, i45, i46, i47,
        i48, i49, i50, i52, i55, i58, i59, i60, i61, i62, i63, i64, i65, i66,
        i67, i68, i69, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i83,
        i86
        ]))
  plan.room.greatest s12

theorem qrD_spec (rp : ir.program.Program) (P : Program) (A : Annotations) (N cells heap : Nat)
    (hms : rp.measures.val.length = P.measures.length)
    (kk keys rho_max v dc pid meets edges rr_static mg ins1 gst1 i4 : U128)
    (folds2 : plan.room.Folds) (reg : plan.room.Regions)
    (hkk' : kk.val = cl (Kd P (rhoMax P A N))) (hkeys : keys.val = cl (κ P))
    (hrm : rho_max.val = cl (rhoMax P A N)) (hv : v.val = cl (heap + Hq P A N cells))
    (hdc : dc.val = cl (Dc P A N)) (hpid : pid.val = cl (Pid P A N cells))
    (hmeets : meets.val = cl (Room.meets P A N)) (hedges : edges.val = cl (edgesC P A N cells))
    (hrr : rr_static.val = cl (Cm * rrSum P A N)) (hmg : mg.val = cl (Mg P))
    (hins : ins1.val = cl (Ins P A N)) (hgst : gst1.val = cl (Gst P A N)) (hi4 : i4.val = cl (U P)) (hW : Walk2 P A N folds2)
    (hren : reg.hren.val = cl (Hren P A N)) (hsw : reg.sw.val = cl (Sw P A N)) :
    qrD rp kk keys rho_max v dc pid meets edges rr_static mg ins1 gst1 i4 folds2 reg ⦃ r =>
      r.val = cl (P.queryRoom A N cells heap) ⦄ := by
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have h2 : (2#u128 : U128).val = cl 2 := lit_cl 2 _ rfl (by unfold planCap; omega)
  have h3 : (3#u128 : U128).val = cl 3 := lit_cl 3 _ rfl (by unfold planCap; omega)
  unfold qrD
  step with min_cl _ _ _ _ h1 hi4 as ⟨size_reads, hsize⟩
  step with max_cl _ _ _ _ hW.rdmax hsize as ⟨rdm, hrd⟩
  step with max_cl _ _ _ _ hW.rrmax hsize as ⟨rrm, hrrm⟩
  have hrdm : rdm.val = cl (rdmax P A N) := hrd
  have hrrmax : rrm.val = cl (rrmax P A N) := hrrm
  step with sat_mul_cl 2#u128 dc _ _ h2 hdc as ⟨i26, hi26⟩
  step with sat_add_cl 1#u128 i26 _ _ h1 hi26 as ⟨nodes, hnodes⟩
  step with max_cl _ _ _ _ hrrmax hW.elmax as ⟨i27, hi27⟩
  step with max_cl _ _ _ _ hW.famax hW.vmax as ⟨i28, hi28⟩
  step with max_cl _ _ _ _ hi27 hi28 as ⟨rec_set, hrec⟩
  step with sat_mul_cl _ _ _ _ hv bCell_val as ⟨i29, hi29⟩
  step with table_bytes_spec v _ hv as ⟨i30, hi30⟩
  step with sat_mul_cl _ _ _ _ hv bOptUsize_val as ⟨i31, hi31⟩
  step with sat_mul_cl _ _ _ _ hrdm bPlace_val as ⟨i32, hi32⟩
  step with sat_add_cl _ _ _ _ h3 hW.vmax as ⟨i33, hi33⟩
  step with sat_mul_cl _ _ _ _ hrdm hi33 as ⟨i34, hi34⟩
  step with sat_mul_cl _ _ _ _ hi34 bOutcome_val as ⟨i35, hi35⟩
  step with sat_add_cl _ _ _ _ hrdm h1 as ⟨i36, hi36⟩
  step with sat_mul_cl _ _ _ _ hi36 bEntry_val as ⟨i37, hi37⟩
  step with table_bytes_spec i36 _ hi36 as ⟨i38, hi38⟩
  step with sat_mul_cl _ _ _ _ hi33 bOutcome_val as ⟨i39, hi39⟩
  step with sat_mul_cl _ _ _ _ hW.partsmax bPlace_val as ⟨i40, hi40⟩
  step with sat_add_cl _ _ _ _ h1 hkeys as ⟨i41, hi41⟩
  step with sat_mul_cl _ _ _ _ hW.lmax hi41 as ⟨i42, hi42⟩
  step with sat_mul_cl _ _ _ _ hi42 bOutcome_val as ⟨i43, hi43⟩
  step with sat_mul_cl _ _ _ _ hren bKeyEntry_val as ⟨i44, hi44⟩
  step with table_bytes_spec _ _ hren as ⟨i45, hi45⟩
  step with sat_mul_cl _ _ _ _ hpid bRecord_val as ⟨i46, hi46⟩
  step with sat_mul_cl _ _ _ _ hpid bPlace_val as ⟨i47, hi47⟩
  step with sat_mul_cl _ _ _ _ hpid bVec_val as ⟨i48, hi48⟩
  step with table_bytes_spec _ _ hpid as ⟨i49, hi49⟩
  step with sat_mul_cl _ _ _ _ hrm bSwap_val as ⟨i50, hi50⟩
  step with sat_add_cl _ _ _ _ hrm h1 as ⟨i51, hi51⟩
  step with sat_mul_cl _ _ _ _ hi51 bReached_val as ⟨i52, hi52⟩
  step with sat_mul_cl _ _ _ _ h2 hkk' as ⟨i53, hi53⟩
  step with sat_add_cl _ _ _ _ hi53 h2 as ⟨i54, hi54⟩
  step with table_bytes_spec _ _ hi54 as ⟨i55, hi55⟩
  step with sat_add_cl _ _ _ _ hi53 h2 as ⟨i56, hi56⟩
  step with sat_mul_cl _ _ _ _ hi51 hi56 as ⟨i57, hi57⟩
  step with table_bytes_spec _ _ hi57 as ⟨i58, hi58⟩
  step with table_bytes_spec _ _ hrec as ⟨i59, hi59⟩
  step with sat_mul_cl _ _ _ _ hnodes bContext_val as ⟨i60, hi60⟩
  step with sat_mul_cl _ _ _ _ hnodes bIdSet_val as ⟨i61, hi61⟩
  step with sat_mul_cl _ _ _ _ hdc bKeyEntry_val as ⟨i62, hi62⟩
  step with table_bytes_spec _ _ hdc as ⟨i63, hi63⟩
  step with sat_mul_cl _ _ _ _ hmeets bGivenAt_val as ⟨i64, hi64⟩
  step with sat_mul_cl _ _ _ _ hmeets bPlace_val as ⟨i65, hi65⟩
  step with sat_mul_cl _ _ _ _ hedges bEdge_val as ⟨i66, hi66⟩
  step with sat_mul_cl _ _ _ _ hedges bKeyEntry_val as ⟨i67, hi67⟩
  step with table_bytes_spec _ _ hedges as ⟨i68, hi68⟩
  step with sat_mul_cl _ _ _ _ hdc bKeySet_val as ⟨i69, hi69⟩
  step with sat_add_cl _ _ _ _ hdc hrr as ⟨i70, hi70⟩
  step with sat_mul_cl _ _ _ _ hi70 bPlace_val as ⟨i71, hi71⟩
  step with sat_mul_cl _ _ _ _ hmg bIdSet_val as ⟨i72, hi72⟩
  step with sat_mul_cl _ _ _ _ hsw bClassEdge_val as ⟨i73, hi73⟩
  step with sat_mul_cl _ _ _ _ hins bUsize_val as ⟨i74, hi74⟩
  step with sat_mul_cl _ _ _ _ hins bIdSet_val as ⟨i75, hi75⟩
  step with sat_mul_cl _ _ _ _ hgst bGlobalStep_val as ⟨i76, hi76⟩
  step with sat_mul_cl _ _ _ _ hins bKeyEntry_val as ⟨i77, hi77⟩
  step with table_bytes_spec _ _ hins as ⟨i78, hi78⟩
  step with sat_mul_cl _ _ _ _ hdc bPlace_val as ⟨i79, hi79⟩
  step with sat_mul_cl _ _ _ _ hi4 bVec_val as ⟨i80, hi80⟩
  step as ⟨i82, hi82⟩
  have hi82' : i82.val = cl P.measures.length := by
    have hl : (alloc.vec.Vec.len rp.measures).val = P.measures.length := by simp [hms]
    have hc := usize_le_cap (alloc.vec.Vec.len rp.measures)
    rw [hl] at hc
    rw [hi82, cast_usize_u128, hl, cl_of_le hc]
  step with sat_mul_cl _ _ _ _ hi82' bInteger_val as ⟨i83, hi83⟩
  step with RoomUnit.ROOM_LIMBS_spec as ⟨i84, hi84⟩
  step as ⟨i85, hi85⟩
  have hi85' : i85.val = cl Hnf.roomLimbs := by
    rw [hi85, cast_usize_u128, hi84, cl_of_le (by have := Hnf.roomLimbs_le; unfold planCap; omega)]
  step with sat_mul_cl _ _ _ _ hi85' bLimb_val as ⟨i86, hi86⟩
  simp only [lift, bind_ok]
  apply spec_mono (greatest_spec _)
  intro r hr
  rw [hr]
  simp only [Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil]
  rw [hi29, hi30, hi31, hi32, hi35, hi37, hi38, hi39, hi40, hi43, hi44, hi45, hi46, hi47, hi48, hi49, hi50, hi52, hi55, hi58, hi59, hi60, hi61, hi62, hi63, hi64, hi65, hi66, hi67, hi68, hi69, hi71, hi72, hi73, hi74, hi75, hi76, hi77, hi78, hi79, hi80, hi83, hi86]
  simp only [Program.queryRoom, cl_foldr_max, List.map_cons, List.map_nil]

end Lemma.Link.RoomQ
