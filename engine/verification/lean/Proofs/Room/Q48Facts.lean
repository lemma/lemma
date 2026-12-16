module
public import Proofs.Room.Q47Regions

/-! `plan::room` (`query_room`), the pieces of the tail: the frames as a vector, the constants
(`REQ_CAP`, `FACTORS`, `K_HEAP`, the shifts of `H0`), the request (`Room.AmountGiven`, `Room.Hsup`,
`Room.Hureq`, `Room.Rreq`) and the fields of the second walk (`Room.occs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- The frames of `Decide.queryRoom` as a vector. -/
theorem frames_vrep (frames : Slice U128) (n : Nat) (Fr : Nat → Nat)
    (h : List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (Fr d) planCap)
      frames.val (List.range n)) : VRep frames.val n Fr := by
  refine ⟨by simpa using h.length_eq, fun i hi => ?_⟩
  have hl : i < (List.range n).length := by rw [← h.length_eq]; exact hi
  have := List.forall₂_iff_get.mp h |>.2 i hi hl
  simp only [List.get_eq_getElem, List.getElem_range] at this
  exact this

/-- `1 <<< k` for `k < 128`. -/
theorem shl1_spec (y : I32) (k : Nat) (hk : IScalar.toNat y = k) (hk' : k < 128) (h0 : 0 ≤ y.val)
    (h1 : y.val < 128) :
    (1#u128 <<< y) ⦃ z => z.val = 2 ^ k ⦄ := by
  have h := UScalar.ShiftLeft_IScalar_spec (1#u128) y (UScalar.size .U128) h0
    (by simpa [UScalarTy.numBits] using h1) rfl
  refine spec_mono h ?_
  intro z hz
  rw [hz.1, hk]
  have hs : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  rw [hs, Nat.shiftLeft_eq, show ((1#u128 : U128).val) = 1 from rfl, one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk')

theorem req_cap_spec : plan.room.REQ_CAP ⦃ r => r.val = cl reqCap ⦄ := by
  unfold plan.room.REQ_CAP
  refine spec_mono (shl1_spec 40#i32 40 (by decide) (by omega) (by decide) (by decide)) ?_
  intro z hz
  rw [hz, cl_of_le (by unfold reqCap planCap; omega)]
  rfl

theorem factors_spec : plan.room.FACTORS ⦃ r => r.val = cl factors ⦄ := by
  unfold plan.room.FACTORS
  step with req_cap_spec as ⟨i, hi⟩
  have hi' : i.val = 2 ^ 40 := by rw [hi, cl_of_le (by unfold reqCap planCap; omega)]; rfl
  step as ⟨r, hr⟩
  rw [hr, hi', cl_of_le (by unfold factors reqCap planCap; omega)]
  rfl

theorem k_heap_spec : plan.room.K_HEAP ⦃ r => r.val = cl kHeap ⦄ := by
  unfold plan.room.K_HEAP
  step with shl1_spec 30#i32 30 (by decide) (by omega) (by decide) (by decide) as ⟨i, hi⟩
  step with shl1_spec 26#i32 26 (by decide) (by omega) (by decide) (by decide) as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [hi4, hi3, hi2, hi, hi1, cl_of_le (by unfold kHeap planCap; omega)]
  rfl

/-! ## The bytes of an element -/

theorem bCell_val : plan.room.B_CELL.val = cl bCell :=
  lit_cl _ _ (by simp [plan.room.B_CELL, bCell]) (by unfold bCell planCap; omega)
theorem bOptUsize_val : plan.room.B_OPT_USIZE.val = cl bOptUsize :=
  lit_cl _ _ (by simp [plan.room.B_OPT_USIZE, bOptUsize]) (by unfold bOptUsize planCap; omega)
theorem bPlace_val : plan.room.B_PLACE.val = cl bPlace :=
  lit_cl _ _ (by simp [plan.room.B_PLACE, bPlace]) (by unfold bPlace planCap; omega)
theorem bOutcome_val : plan.room.B_OUTCOME.val = cl bOutcome :=
  lit_cl _ _ (by simp [plan.room.B_OUTCOME, bOutcome]) (by unfold bOutcome planCap; omega)
theorem bEntry_val : plan.room.B_ENTRY.val = cl bEntry :=
  lit_cl _ _ (by simp [plan.room.B_ENTRY, bEntry]) (by unfold bEntry planCap; omega)
theorem bKeyEntry_val : plan.room.B_KEY_ENTRY.val = cl bKeyEntry :=
  lit_cl _ _ (by simp [plan.room.B_KEY_ENTRY, bKeyEntry]) (by unfold bKeyEntry planCap; omega)
theorem bRecord_val : plan.room.B_RECORD.val = cl bRecord :=
  lit_cl _ _ (by simp [plan.room.B_RECORD, bRecord]) (by unfold bRecord planCap; omega)
theorem bVec_val : plan.room.B_VEC.val = cl bVec :=
  lit_cl _ _ (by simp [plan.room.B_VEC, bVec]) (by unfold bVec planCap; omega)
theorem bSwap_val : plan.room.B_SWAP.val = cl bSwap :=
  lit_cl _ _ (by simp [plan.room.B_SWAP, bSwap]) (by unfold bSwap planCap; omega)
theorem bReached_val : plan.room.B_REACHED.val = cl bReached :=
  lit_cl _ _ (by simp [plan.room.B_REACHED, bReached]) (by unfold bReached planCap; omega)
theorem bContext_val : plan.room.B_CONTEXT.val = cl bContext :=
  lit_cl _ _ (by simp [plan.room.B_CONTEXT, bContext]) (by unfold bContext planCap; omega)
theorem bIdSet_val : plan.room.B_ID_SET.val = cl bIdSet :=
  lit_cl _ _ (by simp [plan.room.B_ID_SET, bIdSet]) (by unfold bIdSet planCap; omega)
theorem bGivenAt_val : plan.room.B_GIVEN_AT.val = cl bGivenAt :=
  lit_cl _ _ (by simp [plan.room.B_GIVEN_AT, bGivenAt]) (by unfold bGivenAt planCap; omega)
theorem bEdge_val : plan.room.B_EDGE.val = cl bEdge :=
  lit_cl _ _ (by simp [plan.room.B_EDGE, bEdge]) (by unfold bEdge planCap; omega)
theorem bKeySet_val : plan.room.B_KEY_SET.val = cl bKeySet :=
  lit_cl _ _ (by simp [plan.room.B_KEY_SET, bKeySet]) (by unfold bKeySet planCap; omega)
theorem bClassEdge_val : plan.room.B_CLASS_EDGE.val = cl bClassEdge :=
  lit_cl _ _ (by simp [plan.room.B_CLASS_EDGE, bClassEdge]) (by unfold bClassEdge planCap; omega)
theorem bUsize_val : plan.room.B_USIZE.val = cl bUsize :=
  lit_cl _ _ (by simp [plan.room.B_USIZE, bUsize]) (by unfold bUsize planCap; omega)
theorem bGlobalStep_val : plan.room.B_GLOBAL_STEP.val = cl bGlobalStep :=
  lit_cl _ _ (by simp [plan.room.B_GLOBAL_STEP, bGlobalStep]) (by unfold bGlobalStep planCap; omega)
theorem bInteger_val : plan.room.B_INTEGER.val = cl bInteger :=
  lit_cl _ _ (by simp [plan.room.B_INTEGER, bInteger]) (by unfold bInteger planCap; omega)
theorem bLimb_val : plan.room.B_LIMB.val = cl bLimb :=
  lit_cl _ _ (by simp [plan.room.B_LIMB, bLimb]) (by unfold bLimb planCap; omega)

open Classical in
/-- Whether a member with a `given` holds amounts of a program with units. -/
theorem amount_given_spec (i4 : U128) (hi4 : i4.val = cl (U P)) (am : Bool)
    (ham : am = true ↔ ∃ D ∈ P.definitions, ∃ m ∈ D.members, AmQ m) :
    (if i4 > 0#u128 then ok am else ok false) ⦃ b => (b = true ↔ AmountGiven P) ⦄ := by
  unfold AmountGiven
  by_cases h : i4 > 0#u128
  · simp only [h, ↓reduceIte, spec_ok]
    have hu : 0 < U P := by
      have : 0 < i4.val := by scalar_tac
      rw [hi4] at this
      exact cl_pos.mp this
    rw [ham]
    unfold AmQ
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · simp only [h, ↓reduceIte, spec_ok]
    have hu : ¬ 0 < U P := by
      intro hu
      have : 0 < i4.val := by rw [hi4]; exact cl_pos.mpr hu
      exact h (by scalar_tac)
    simp [hu]

/-- `Room.Hsup`. -/
theorem hsup_spec (request : U128) (cells : Nat) (hc : request.val = cl cells) (mg : U128) (hmg : mg.val = cl (Mg P)) :
    (if mg > 0#u128 then ok request else ok 0#u128) ⦃ r => r.val = cl (Hsup P cells) ⦄ := by
  unfold Hsup
  by_cases h : mg > 0#u128
  · simp only [h, ↓reduceIte]
    have hu : 0 < Mg P := by
      have : 0 < mg.val := by scalar_tac
      rw [hmg] at this
      exact cl_pos.mp this
    simp only [hu, ↓reduceIte]
    simpa only [spec_ok] using hc
  · simp only [h, ↓reduceIte, spec_ok]
    have hu : ¬ 0 < Mg P := by
      intro hu
      have : 0 < mg.val := by rw [hmg]; exact cl_pos.mpr hu
      exact h (by scalar_tac)
    simp [hu, cl_zero]

/-- `Room.Hureq`. -/
theorem hureq_spec (fs : U128) (count : Nat) (hf : fs.val = cl count)
    (ag : Bool) (hag : ag = true ↔ AmountGiven P) (rho_u ku : U128)
    (hru : rho_u.val = cl (rhoU P A N)) (hku : ku.val = cl (Kd P (rhoU P A N))) :
    (if ag then do
      let i5 ← plan.bound.sat_add rho_u 1#u128
      let i6 ← plan.bound.sat_add ku 4#u128
      let i7 ← plan.bound.sat_mul i5 i6
      let i8 ← plan.bound.sat_add ku 1#u128
      let i9 ← plan.bound.sat_mul 4#u128 i8
      let i10 ← plan.bound.sat_add i7 i9
      plan.bound.sat_mul fs i10
    else ok 0#u128) ⦃ r => r.val = cl (Hureq P A N count) ⦄ := by
  unfold Hureq
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have h4 : (4#u128 : U128).val = cl 4 := lit_cl 4 _ rfl (by unfold planCap; omega)
  cases ag
  · have hn : ¬ AmountGiven P := fun h => by simpa using hag.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte, hn, spec_ok]
    simp [cl_zero]
  · have hy : AmountGiven P := hag.mp rfl
    simp only [↓reduceIte, hy]
    step with sat_add_cl rho_u 1#u128 _ _ hru h1 as ⟨i5, hi5⟩
    step with sat_add_cl ku 4#u128 _ _ hku h4 as ⟨i6, hi6⟩
    step with sat_mul_cl i5 i6 _ _ hi5 hi6 as ⟨i7, hi7⟩
    step with sat_add_cl ku 1#u128 _ _ hku h1 as ⟨i8, hi8⟩
    step with sat_mul_cl 4#u128 i8 _ _ h4 hi8 as ⟨i9, hi9⟩
    step with sat_add_cl i7 i9 _ _ hi7 hi9 as ⟨i10, hi10⟩
    step with sat_mul_cl fs i10 _ _ hf hi10 as ⟨r, hr⟩
    exact hr

/-- `Room.Rreq`. -/
theorem rreq_spec (fs : U128) (count : Nat) (hf : fs.val = cl count)
    (ag : Bool) (hag : ag = true ↔ AmountGiven P) (rho_u ku : U128)
    (hru : rho_u.val = cl (rhoU P A N)) (hku : ku.val = cl (Kd P (rhoU P A N))) :
    (if ag then do
      let i5 ← plan.bound.sat_add rho_u 2#u128
      let i6 ← plan.bound.sat_add ku 1#u128
      let i7 ← plan.bound.sat_mul i5 i6
      plan.bound.sat_mul fs i7
    else ok 0#u128) ⦃ r => r.val = cl (Rreq P A N count) ⦄ := by
  unfold Rreq
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have h2 : (2#u128 : U128).val = cl 2 := lit_cl 2 _ rfl (by unfold planCap; omega)
  cases ag
  · have hn : ¬ AmountGiven P := fun h => by simpa using hag.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte, hn, spec_ok]
    simp [cl_zero]
  · have hy : AmountGiven P := hag.mp rfl
    simp only [↓reduceIte, hy]
    step with sat_add_cl rho_u 2#u128 _ _ hru h2 as ⟨i5, hi5⟩
    step with sat_add_cl ku 1#u128 _ _ hku h1 as ⟨i6, hi6⟩
    step with sat_mul_cl i5 i6 _ _ hi5 hi6 as ⟨i7, hi7⟩
    step with sat_mul_cl fs i7 _ _ hf hi7 as ⟨r, hr⟩
    exact hr

/-! ## The walks of `query_room` -/

theorem occWG_root :
    occWG P A N false (envG (member P A N) (member P A N) (argCnt P A N (member P A N))) false
      (P.framesOf A N) = Room.occs P A N := by
  rw [envG_root, ← occW_eq]
  rfl

variable [policy : ReadPolicy P]

/-- The first walk: the most reads and families of the record of an element (`Room.rrfaE`). -/
theorem walk1_rrfa (n : Nat) (f : plan.room.Folds)
    (h : FoldsRep P f n (stepL P A N false n (fun _ _ => 0) 0 0 FoldsN.zero
      (occWG P A N false (envG (member P A N) (member P A N) (argCnt P A N (member P A N))) false
        (P.framesOf A N)))) :
    f.rrfa.val = cl (rrfaE P A N) := by
  rw [h.rrfa, occWG_root P A N, (walkFields_of P A N n _ 0 0 _).rrfa]
  rfl

/-- The fields of the second walk over `Room.occs`. -/
structure Walk2 (f : plan.room.Folds) : Prop where
  vmax : f.vmax.val = cl (vmax P A N)
  elmax : f.elmax.val = cl (elmax P A N)
  famax : f.famax.val = cl (famax P A N)
  lmax : f.lmax.val = cl (Lmax P A N)
  partsmax : f.partsmax.val = cl (partsmax P A N)
  binmax : f.binmax.val = cl (bmax P A N)
  rdmax : f.rdmax.val = cl (((occs P A N).map (Occ.rdW P A N)).foldr max 0)
  rrmax : f.rrmax.val = cl (((occs P A N).map (Occ.rrOne P A N)).foldr max 0)
  cells : f.cells.val = cl (((Room.occs P A N).map (Occ.cells P A N false)).sum)
  rr : f.rr.val = cl (rrSum P A N)
  mat : f.mat.val = cl (matSum P A N)
  cellsRuns : f.cells_runs.val =
    cl (((Room.occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum)

theorem walk2_of (n : Nat) (f : plan.room.Folds)
    (h : FoldsRep P f n (stepL P A N false n (memRF P A N) (1 + rrfaE P A N) (memMax P A N)
      FoldsN.zero (occWG P A N false (envG (member P A N) (member P A N)
        (argCnt P A N (member P A N))) false (P.framesOf A N)))) :
    Walk2 P A N f := by
  rw [occWG_root P A N] at h
  have hW := walkFields_of P A N n (memRF P A N) (1 + rrfaE P A N) (memMax P A N) (Room.occs P A N)
  have hm : ∀ q : Env → Expr → Ann → Nat,
      maxOcc P A N q = ((Room.occs P A N).map fun o => q o.W o.e o.a).foldr max 0 :=
    fun q => maxOcc_eq P A N false (P.framesOf A N) q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.vmax, hW.vmax, vmax, hm]
  · rw [h.elmax, hW.elmax, elmax, hm]
  · rw [h.famax, hW.famax, famax, hm]
  · rw [h.lmax, hW.lmax, Lmax, hm]
  · rw [h.partsmax, hW.partsmax, partsmax, hm]
  · rw [h.binmax, hW.binmax, bmax, hm]
    rfl
  · rw [h.rdmax, hW.rdmax]
  · rw [h.rrmax, hW.rrmax]
  · rw [h.cells, hW.cells]
  · rw [h.rr, hW.rr]; rfl
  · rw [h.mat, hW.mat]
    unfold matSum
    congr 2
  · rw [h.cellsRuns, hW.cellsRuns]

end Lemma.Link.RoomQ
