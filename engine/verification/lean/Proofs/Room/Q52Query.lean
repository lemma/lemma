module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q51Room
public import Proofs.Room.Q51Sup
public import Proofs.Room.SiteFrames

/-! `plan::room::query_room` is `Program.queryRoom` saturated at `planCap` (`Decide.queryRoom`):
the counts of the members (`Room.member`) and of the arguments (`Room.argCnt`), the walk that gives
the records of the members (`Room.memRF`, `Room.memMax`) and of the elements (`Room.rrfaE`), the
walk over `Room.occs`, and the rest (`qrB`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem query_room_with_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (frames : Slice U128) (rows : Usize) (hin : BudgetInputs rp ra P A)
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx)
    (hfr0 : List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A rows.val d) planCap)
      frames.val (List.range P.definitions.length))
    (input : RoomInput) (base : Nat)
    (hbase : BaseCharge rp ra occs input P A rows.val base) :
    plan.room.query_room_with rp ra occs frames rows input false ⦃ r => r.val = cl (P.queryRoom A rows.val (requestCells input)
      (base + 2 * (P.bound A rows.val * P.bound A rows.val))) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hprog : ProgramRep rp P := hin.1
  have hdl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hnd := hrep.2.2.1.1
  unfold nameLimit at hnd
  have hN : rows.val < 2 ^ 64 := by
    have := rows.hmax
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] at this <;> omega
  have hfr : VRep frames.val P.definitions.length (P.framesOf A rows.val) :=
    frames_vrep frames _ _ hfr0
  have hfr' : ∀ p < P.definitions.length, ∃ f, frames.val[p]? = some f ∧
      f.val = cl (P.framesOf A rows.val p) := fun p hp =>
    ⟨frames.val[p]'(by rw [hfr.1]; exact hp), List.getElem?_eq_getElem _, hfr.2 p _⟩
  have hnv : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by simp [hdl]
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have hproj : ∀ d dd l, ProjOk P (envG (member P A rows.val) (member P A rows.val)
      (argCnt P A rows.val (member P A rows.val)) d) dd l := fun d dd l =>
    (mc_proj P A rows.val (rows.val + 1) dd l).imp_right fun h => ⟨h, h⟩
  rw [qrA_eq]
  unfold qrA
  step as ⟨dn, hdn⟩
  have hdn' : dn.val = cl P.definitions.length := by
    rw [hdn, cast_usize_u128, hnv, cl_of_le (by unfold planCap; omega)]
  step as ⟨big_n, hbig⟩
  have hbig' : big_n.val = rows.val := by rw [hbig, cast_usize_u128]
  have hbigc : big_n.val = cl rows.val := by rw [hbig', cl_of_le (by unfold planCap; omega)]
  step with most_keys_spec P rp hprog as ⟨keys, hkeys⟩
  step with definition_edges_spec rp ra P A hin occs hoccs as ⟨applies, rows_of, hL⟩
  obtain ⟨ha, hr⟩ := siteEdges_of_lists hL
  step with site_frames_spec (alloc.vec.Vec.deref applies) (alloc.vec.Vec.deref rows_of)
    frames big_n hbig' ha hr hfr as ⟨sites, hsites⟩
  step with supplied_reads_spec rp ra P A rows.val hin occs hoccs (alloc.vec.Vec.deref sites)
    (by simpa only [deref_val] using hsites) as ⟨sup, hsup0⟩
  have hsup : ∀ dd l, (mgetU (alloc.vec.Vec.deref sup).val dd l).val =
      cl (readSupply P A rows.val dd l) := by
    rw [deref_val]; exact hsup0
  step with member_counts_spec P A rows.val rp ra hin big_n hbig' hN
    (alloc.vec.Vec.deref sup) hsup as
    ⟨members, hmem0, hml⟩
  have hmem : TabRep (alloc.vec.Vec.deref members).val (member P A rows.val) := by
    rw [deref_val]; exact hmem0
  step with argument_counts_spec P A rows.val rp ra hin big_n hbigc (alloc.vec.Vec.deref members)
    (member P A rows.val) hmem (fun dd l => mc_proj P A rows.val _ dd l) (alloc.vec.Vec.deref sup) hsup as ⟨args, hargs0, hal, hok⟩
  have hargs : ∀ d < P.definitions.length, ∀ l, CntRep (tget (alloc.vec.Vec.deref args).val d l)
      (argCnt P A rows.val (member P A rows.val) d l) := by
    rw [deref_val]; exact hargs0
  step with new_folds_spec P (alloc.vec.Vec.len rp.definitions) as ⟨folds1, hf1⟩
  rw [hnv] at hf1
  have hw1 : WalkRep ra P A rows.val false (fun _ _ => 0) 0 0
      (walkOf rp ra big_n keys 0#u128 0#u128 members args
        (alloc.vec.Vec.new (alloc.vec.Vec (Usize × U128))) sup) :=
    ⟨rfl, rfl, hkeys, by simp [cl_zero], by simp [cl_zero],
      fun dd l => by simp [mgetU, trow, rfind, alloc.vec.Vec.new, cl_zero], hsup⟩
  step with walk_all_spec P A rows.val P.definitions.length (fun _ _ => 0) 0 0 _ hin hw1
    (member P A rows.val) (member P A rows.val) (argCnt P A rows.val (member P A rows.val))
    hmem hmem hargs hbigc hproj frames (P.framesOf A rows.val) hfr' false folds1 FoldsN.zero hf1 as
    ⟨mem, folds11, hF1, hlen1, hmem1, hrin1⟩
  have hval : ∀ dd l, (mgetU mem.val dd l).val = cl (memRF P A rows.val dd l) := by
    intro dd l
    rw [hmem1 dd l (Or.inl trivial), envG_root, memRF_eq]
  step with mem_max_spec P mem (alloc.vec.Vec.len rp.definitions) hnv hlen1 (memRF P A rows.val)
    hval hrin1 as ⟨mm, hmm⟩
  have hmm' : mm.val = cl (memMax P A rows.val) := hmm
  step with sat_add_cl 1#u128 folds11.rrfa 1 (rrfaE P A rows.val) h1
    (walk1_rrfa P A rows.val _ folds11 hF1) as ⟨i, hi⟩
  step with new_folds_spec P (alloc.vec.Vec.len rp.definitions) as ⟨folds0, hf0⟩
  rw [hnv] at hf0
  have hvalD : ∀ dd l, (mgetU (alloc.vec.Vec.deref mem).val dd l).val =
      cl (memRF P A rows.val dd l) := by
    rw [deref_val]; exact hval
  have hw2 : WalkRep ra P A rows.val false (memRF P A rows.val) (1 + rrfaE P A rows.val)
      (memMax P A rows.val) (walkOf rp ra big_n keys i mm members args mem sup) :=
    ⟨rfl, rfl, hkeys, hi, hmm', hvalD, hsup⟩
  step with walk_all_spec P A rows.val P.definitions.length (memRF P A rows.val)
    (1 + rrfaE P A rows.val) (memMax P A rows.val) _ hin hw2
    (member P A rows.val) (member P A rows.val) (argCnt P A rows.val (member P A rows.val))
    hmem hmem hargs hbigc hproj frames (P.framesOf A rows.val) hfr' false folds0 FoldsN.zero hf0 as
    ⟨mem2, folds2, hF2, hl2, hm2, hr2⟩
  exact qrB_spec rp ra P A occs frames rows.val hN hin hoccs hfr0 dn big_n keys i mm members args
    mem sup folds2 applies rows_of hL hdn' hbig' hkeys ⟨hin, hw2, hmem, hmem, hargs, hbigc, hproj⟩
    (walk2_of P A rows.val _ folds2 hF2) input base hbase

theorem query_room_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (frames : Slice U128) (rows : Usize) (hin : PlanInputs rp ra P A)
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx)
    (hfr0 : List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A rows.val d) planCap)
      frames.val (List.range P.definitions.length)) :
    plan.room.query_room rp ra occs frames rows ⦃ r => r.val = cl (P.queryRoom A rows.val) ⦄ := by
  unfold plan.room.query_room
  exact query_room_with_spec rp ra P A occs frames rows hin.budget hoccs hfr0 none _
    (staticBase rp ra occs P A rows.val)

/-- `query_room` is the room of the query saturated at `planCap` (`query_room_spec` holds for any
evidence: the ranking premise of `Decide.queryRoom` is not read). -/
theorem queryRoom_proof : Decide.queryRoom := by
  rintro rp ra P A occs frames rows hin - hoccs hfr0
  obtain ⟨r, hr, hv⟩ := Lemma.Proofs.spec_imp_exists
    (query_room_spec rp ra P A occs frames rows hin hoccs hfr0)
  exact ⟨r, hr, by rw [hv, nat_min_cl]⟩

end Lemma.Link.RoomQ
