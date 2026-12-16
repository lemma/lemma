module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q50Mid

/-! `plan::room::query_room`, the first parts: the counts of the members and of the arguments, the
walk that gives the records of the members (`Room.memRF`, `Room.memMax`, `Room.rrfaE`) and the walk
over `Room.occs` (`qrA`), then the bound, the lists, the rows on a key, the regions and the global
walks (`qrB`); `Decide.queryRoom`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The code of `query_room` from `bound` to the global walks. -/
def qrB (program : ir.program.Program) (annotations : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (frames : Slice U128)
    (dn big_n keys i mem_max : U128) (members args : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (mem sup : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))) (folds2 : plan.room.Folds)
    (applies rows_of : alloc.vec.Vec (alloc.vec.Vec Usize)) (input : RoomInput) :
    Result U128 := do
  let bound ← plan.bound.program_bound program occs frames
  let dc ← plan.bound.sat_mul plan.room.CM bound
  let i1 ← plan.room.sized program frames
  let i2 ← plan.bound.sat_mul plan.room.RUNS_SIZE plan.room.CELLS_SIZE
  let i3 ← plan.bound.sat_mul i1 i2
  let i4 ← plan.bound.sat_add folds2.cells_runs i3
  let hq0 ← plan.bound.sat_mul plan.room.CM i4
  let s9 := alloc.vec.Vec.deref applies
  let s10 := alloc.vec.Vec.deref rows_of
  let rho ← plan.room.row_depths s9 s10 big_n
  let (rho_max, rho_u) ←
    plan.room.query_room_with_loop1 program.exprs program.definitions
      program.measures program.root (alloc.vec.Vec.len program.definitions) rho 0#u128 0#u128 0#usize
  let s11 := alloc.vec.Vec.deref rho
  let reg ←
    plan.room.regions
      {
        program,
        annotations,
        rows := big_n,
        low := alloc.vec.Vec.deref members,
        row := alloc.vec.Vec.deref members,
        arg := alloc.vec.Vec.deref args,
        reg := false,
        keys,
        e1 := i,
        mem := alloc.vec.Vec.deref mem,
        mem_max,
        sup := alloc.vec.Vec.deref sup
      } frames occs s11
  let (ins, gst, hglob) ←
    plan.room.query_room_with_loop2 program.definitions frames (alloc.vec.Vec.len program.definitions) big_n
      applies rows_of 0#u128 0#u128 0#u128 0#usize
  qrC program annotations occs input dn keys rho_max rho_u bound dc hq0 ins gst hglob folds2 reg

/-- The code of `query_room` up to the walk over `Room.occs`. -/
def qrA (program : ir.program.Program) (annotations : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (frames : Slice U128) (rows : Usize) (input : RoomInput) :
    Result U128 := do
  let n := alloc.vec.Vec.len program.definitions
  let dn ← lift (UScalar.cast .U128 n)
  let big_n ← lift (UScalar.cast .U128 rows)
  let keys ← plan.room.most_keys program
  let (applies, rows_of) ← plan.room.definition_edges program occs
  let sites ← plan.room.site_frames (alloc.vec.Vec.deref applies) (alloc.vec.Vec.deref rows_of) frames big_n
  let sup ← plan.room.supplied_reads program annotations occs (alloc.vec.Vec.deref sites)
  let s := alloc.vec.Vec.deref sup
  let members ← plan.room.member_counts program annotations big_n s
  let s1 := alloc.vec.Vec.deref members
  let s2 := alloc.vec.Vec.deref sup
  let args ← plan.room.argument_counts program annotations big_n s1 s2
  let s3 := alloc.vec.Vec.deref members
  let s4 := alloc.vec.Vec.deref members
  let s5 := alloc.vec.Vec.deref args
  let s6 :=
    alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec (Usize ×
      U128)))
  let s7 := alloc.vec.Vec.deref sup
  let folds1 ← plan.room.new_folds n
  let (mem, folds11) ←
    plan.room.walk_all
      {
        program,
        annotations,
        rows := big_n,
        low := s3,
        row := s4,
        arg := s5,
        reg := false,
        keys,
        e1 := 0#u128,
        mem := s6,
        mem_max := 0#u128,
        sup := s7
      } frames false (alloc.vec.Vec.new (alloc.vec.Vec (Usize ×
      U128))) folds1
  let mem_max ← plan.room.query_room_with_loop0 n mem 0#u128 0#usize
  let s8 := alloc.vec.Vec.deref members
  let s9 := alloc.vec.Vec.deref members
  let s10 := alloc.vec.Vec.deref args
  let i ← plan.bound.sat_add 1#u128 folds11.rrfa
  let s11 := alloc.vec.Vec.deref mem
  let s12 := alloc.vec.Vec.deref sup
  let folds ← plan.room.new_folds n
  let (_, folds2) ←
    plan.room.walk_all
      {
        program,
        annotations,
        rows := big_n,
        low := s8,
        row := s9,
        arg := s10,
        reg := false,
        keys,
        e1 := i,
        mem := s11,
        mem_max,
        sup := s12
      } frames false (alloc.vec.Vec.new (alloc.vec.Vec (Usize ×
      U128))) folds
  qrB program annotations occs frames dn big_n keys i mem_max members args mem sup folds2 applies rows_of input

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem qrA_eq (program : ir.program.Program) (annotations : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (frames : Slice U128) (rows : Usize) (input : RoomInput) :
    plan.room.query_room_with program annotations occs frames rows input false =
      qrA program annotations occs frames rows input := by
  unfold plan.room.query_room_with qrA qrB qrC requestParams queryBase qrD
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rfl

/-- The walk of `query_room` after `mem_max`. -/
abbrev walkOf (program : ir.program.Program) (annotations : ir.annotations.Annotations)
    (big_n keys i mem_max : U128) (members args : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (mem sup : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))) : plan.room.Walk :=
  ⟨program, annotations, big_n, alloc.vec.Vec.deref members, alloc.vec.Vec.deref members,
    alloc.vec.Vec.deref args, false, keys, i, alloc.vec.Vec.deref mem, mem_max,
    alloc.vec.Vec.deref sup⟩

theorem qrB_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (frames : Slice U128) (N : Nat) (hN : N < 2 ^ 64) (hin : BudgetInputs rp ra P A)
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx)
    (hfr0 : List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A N d) planCap)
      frames.val (List.range P.definitions.length))
    (dn big_n keys i mem_max : U128) (members args : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (mem sup : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))) (folds2 : plan.room.Folds)
    (applies rows_of : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hL : ListsRep P A P.definitions.length applies.val rows_of.val)
    (hdn : dn.val = cl P.definitions.length) (hbig : big_n.val = N) (hkeys : keys.val = cl (κ P))
    (h2 : W2 P A N ra (memRF P A N) (1 + rrfaE P A N) (memMax P A N)
      (walkOf rp ra big_n keys i mem_max members args mem sup))
    (hW : Walk2 P A N folds2) (input : RoomInput) (base : Nat)
    (hbase : BaseCharge rp ra occs input P A N base) :
    qrB rp ra occs frames dn big_n keys i mem_max members args mem sup folds2 applies rows_of input ⦃ r =>
      r.val = cl (P.queryRoom A N (requestCells input) (base + 2 * (P.bound A N * P.bound A N))) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hnd := hrep.2.2.1.1
  unfold nameLimit at hnd
  have hfr : VRep frames.val P.definitions.length (P.framesOf A N) := frames_vrep frames _ _ hfr0
  obtain ⟨b, hb, hbv⟩ :=
    Decide.programBound_of_encodable rp ra P A occs frames N hin.1 hrep.2 hoccs hfr0
  rw [nat_min_cl] at hbv
  unfold qrB
  rw [hb]
  simp only [bind_ok]
  step with sat_mul_cl plan.room.CM b _ _ cm_val hbv as ⟨dc, hdc⟩
  have hdc' : dc.val = cl (Dc P A N) := hdc
  step with sized_spec rp ra P A hin frames _ hfr as ⟨i1, hi1⟩
  step with sat_mul_cl plan.room.RUNS_SIZE plan.room.CELLS_SIZE _ _ runs_size_val cells_size_val
    as ⟨i2, hi2⟩
  step with sat_mul_cl i1 i2 _ _ hi1 hi2 as ⟨i3, hi3⟩
  step with sat_add_cl folds2.cells_runs i3 _ _ hW.cellsRuns hi3 as ⟨i4, hi4⟩
  step with sat_mul_cl plan.room.CM i4 _ _ cm_val hi4 as ⟨hq0, hhq0⟩
  have hhq0' : hq0.val = cl (Hq0 P A N) := by
    rw [hhq0]; unfold Hq0; rw [runsSize_eq, cellsSize_eq]
  have hal : (alloc.vec.Vec.deref applies).val.length = P.definitions.length := by
    simpa using hL.1
  have hfuel : (N + 1) * ((alloc.vec.Vec.deref applies).val.length + 1) ≤ planCap := by
    rw [hal]
    have : (N + 1) * (P.definitions.length + 1) ≤ 2 ^ 64 * 2 ^ 32 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold planCap; omega
  step with row_depths_spec (alloc.vec.Vec.deref applies) (alloc.vec.Vec.deref rows_of)
    big_n N hbig (by unfold planCap; omega) (by simpa [hL.2.1] using hL.1.symm) hfuel as
    ⟨rho, hrho⟩
  have hrho' : VRep rho.val P.definitions.length (Room.rho P A N) := by
    rw [hal] at hrho
    refine VRep_congr hrho fun d _ => ?_
    rw [deref_val, deref_val, rhoIt_eq P A _ _ _ (rhoLists_of P A _ _ hL)]
    rfl
  step with rho_max_spec rp ra P A N hin rho hrho' as ⟨rho_max, rho_u, hrm, hru⟩
  step with regions_spec P A N ra (memRF P A N) (1 + rrfaE P A N) (memMax P A N)
    (walkOf rp ra big_n keys i mem_max members args mem sup) h2 hN frames hfr occs hoccs
    (alloc.vec.Vec.deref rho) (by rw [deref_val]; exact hrho') as ⟨reg, hreg⟩
  step with global_sizes_spec rp ra P A N hin frames hfr big_n
    (by rw [hbig, cl_of_le (by unfold planCap; omega)]) applies.val rows_of.val hL
    applies rows_of rfl rfl as ⟨ins, gst, hglob, hins, hgst, hhg⟩
  exact qrC_spec rp ra P A N hin occs input base hbase dn keys rho_max rho_u b dc hq0 ins gst hglob folds2 reg hdn hkeys
    hrm hru hbv hdc' hhq0' hins hgst hhg hW hreg

end Lemma.Link.RoomQ
