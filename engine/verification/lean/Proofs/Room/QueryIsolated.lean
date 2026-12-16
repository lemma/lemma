module
public import Proofs.Room.QueryRequest
public import Proofs.Room.RequestReadTable
import Proofs.Heap.Same

/-! Request-local walks and heap retention in the isolated admission check. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Machine Lemma.Proofs

namespace Lemma.Link.RoomQ

open Room

theorem resultOf {α : Type} {x : Result α} {P : α → Prop} {r : α}
    (h : x ⦃ y => P y ⦄) (eq : x = ok r) : P r := by
  rw [eq] at h
  simpa only [spec_ok] using h

private theorem addValue {x y r : U128} (eq : plan.bound.sat_add x y = ok r) :
    r.val = cl (x.val + y.val) := by
  have cap : y.val ≤ planCap := by
    unfold plan.bound.sat_add at eq
    obtain ⟨c, hc, eq⟩ := (HeapSpec.bind_eq_ok ..).mp eq
    obtain ⟨d, hd, -⟩ := (HeapSpec.bind_eq_ok ..).mp eq
    have h := UScalar.sub_equiv c y
    rw [hd] at h
    simp at h
    rw [← resultOf CAP_spec hc]
    exact h.1
  have h := resultOf (sat_add_spec x y cap) eq
  exact h

private theorem mulValue {x y r : U128} (eq : plan.bound.sat_mul x y = ok r) :
    r.val = cl (x.val * y.val) := by
  have h := resultOf (sat_mul_spec x y) eq
  exact h

/-- The world and direct search buffers occur in the maximum over all 43 vectors. -/
theorem qrD_heap {rp : ir.program.Program}
    {kk keys rho v dc pid meets edges rr mg ins gst units room : U128}
    {folds : plan.room.Folds} {reg : plan.room.Regions}
    (call : qrD rp kk keys rho v dc pid meets edges rr mg ins gst units folds reg = ok room) :
    cl (v.val * bCell) ≤ room.val ∧ cl (pid.val * bRecord) ≤ room.val ∧
      cl (reg.hren.val * bKeyEntry) ≤ room.val ∧ cl (reg.sw.val * bClassEdge) ≤ room.val ∧
      cl (folds.partsmax.val * bPlace) ≤ room.val ∧
      cl (folds.lmax.val * (1 + keys.val) * bOutcome) ≤ room.val ∧
      cl (rp.measures.val.length * bInteger) ≤ room.val := by
  unfold qrD at call
  iterate 8 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨bytes, mult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  iterate 10 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨parts, partMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨width, widthAdd, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨items, itemMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨outcomes, outMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨memo, memoMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨records, recMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  iterate 26 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨classes, classMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  iterate 7 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  simp only [lift,bind_ok] at call
  obtain ⟨ints, intMult, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  iterate 2 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  have greatest := resultOf (greatest_spec _) call
  rw [greatest]
  simp only [Array.val_to_slice, Array.make_val, List.map_cons, List.foldr_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [mulValue mult, bCell_val, cl_mul_cl]
  · iterate 12 apply le_max_of_le_right
    refine le_trans ?_ (le_max_left _ _)
    rw [mulValue recMult,bRecord_val,cl_mul_cl]
  · iterate 10 apply le_max_of_le_right
    refine le_trans ?_ (le_max_left _ _)
    rw [mulValue memoMult,bKeyEntry_val,cl_mul_cl]
  · iterate 33 apply le_max_of_le_right
    refine le_trans ?_ (le_max_left _ _)
    rw [mulValue classMult,bClassEdge_val,cl_mul_cl]

  · iterate 8 apply le_max_of_le_right
    refine le_trans ?_ (le_max_left _ _)
    rw [mulValue partMult,bPlace_val,cl_mul_cl]
  · iterate 9 apply le_max_of_le_right
    refine le_trans ?_ (le_max_left _ _)
    rw [mulValue outMult,bOutcome_val,cl_mul_cl,mulValue itemMult,
      Nat.mul_comm (cl _),cl_mul_cl,Nat.mul_comm bOutcome,addValue widthAdd]
    rw [← Nat.mul_comm bOutcome,← Nat.mul_comm bOutcome,
      ← cl_mul_cl bOutcome (folds.lmax.val * cl _),cl_mul_cl folds.lmax.val,cl_mul_cl bOutcome]
    rfl
  · iterate 41 apply le_max_of_le_right
    refine le_trans ?_ (le_max_left _ _)
    rw [mulValue intMult, bInteger_val, cl_mul_cl, cast_usize_u128]
    simp

private theorem addLeft (x y : Nat) : cl (cl x + y) = cl (x + y) := by
  rw [Nat.add_comm, cl_add_cl, Nat.add_comm]

private theorem mulLeft (x y : Nat) : cl (cl x * y) = cl (x * y) := by
  rw [Nat.mul_comm, cl_mul_cl, Nat.mul_comm]

/-- The same supplied-read table is passed to the counts, both walks and the regions. -/
def RequestWalk (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sh : plan.Shared) (rows : Usize) (sup : alloc.vec.Vec (alloc.vec.Vec (Usize × U128)))
    (folds : plan.room.Folds) (reg : plan.room.Regions) (rho : alloc.vec.Vec U128) : Prop :=
  let n := alloc.vec.Vec.len rp.definitions
  let big := UScalar.cast .U128 rows
  let frames := alloc.vec.Vec.deref sh.frames
  let empty := alloc.vec.Vec.new (alloc.vec.Vec (Usize × U128))
  ∃ keys members args first mem records mm i second unused,
    plan.room.most_keys rp = ok keys ∧
    plan.room.member_counts rp ra big (alloc.vec.Vec.deref sup) = ok members ∧
    plan.room.argument_counts rp ra big (alloc.vec.Vec.deref members) (alloc.vec.Vec.deref sup) = ok args ∧
    plan.room.new_folds n = ok first ∧
    plan.room.walk_all (walkOf rp ra big keys 0#u128 0#u128 members args empty sup)
      frames false empty first = ok (mem,records) ∧
    plan.room.query_room_with_loop0 n mem 0#u128 0#usize = ok mm ∧
    plan.bound.sat_add 1#u128 records.rrfa = ok i ∧
    plan.room.new_folds n = ok second ∧
    plan.room.walk_all (walkOf rp ra big keys i mm members args mem sup)
      frames false empty second = ok (unused,folds) ∧
    plan.room.regions (walkOf rp ra big keys i mm members args mem sup)
      frames (alloc.vec.Vec.deref sh.occs) (alloc.vec.Vec.deref rho) = ok reg

/-- Heap use of the request walk before adding the request's own supplied cells and unit paths. -/
noncomputable def walkHeap (P : Program) (A : Annotations) (N : Nat)
    (folds : plan.room.Folds) (reg : plan.room.Regions) : Nat :=
  let kk := Kb P folds.binmax.val (rhoMax P A N)
  let core := Cm * (folds.cells_runs.val + sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N))
  let global := ((List.range P.definitions.length).map fun d => hglobAt P A N d).sum +
    reg.rel.val + (1 + folds.binmax.val) * reg.given.val
  core + reg.hpath.val + reg.hren.val * (1 + 3 * kk) + global

/-- Ordinary reads and materializations are measured by the request walk. -/
noncomputable def isolatedPid (P : Program) (A : Annotations) (N cells : Nat)
    (folds : plan.room.Folds) : Nat :=
  Dc P A N + Cm * (folds.rr.val + folds.mat.val) + 3 * Rreq P A N (cells / 24)

theorem isolatedShared {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : BudgetInputs rp ra P A)
    (rows : Usize) (hrows : rows.val < nameLimit) :
    ∃ sh, plan.Shared.new rp ra { steps := 0#usize, rows } = ok sh ∧
      OccsRep rp ra P A sh.occs.val P.definitions.length ∧
      List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A rows.val d) planCap)
        sh.frames.val (List.range P.definitions.length) := by
  have hL : LimitsRep { steps := 0#usize, rows } ⟨0, rows.val⟩ :=
    ⟨⟨rfl, by unfold nameLimit; norm_num⟩, ⟨rfl, hrows⟩⟩
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ :=
    PremFacts_from_apps Produce.applications_budget hin hin.1
  have facts : PremFactsOk rp ra P A F := ⟨hF1, hF2, hF3, hF4, hF5⟩
  have req : ∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
      Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl) := by
    intro d dl hd hdl
    refine PremDecides_of_spec (spec_mono (PremRequestRows_spec rp F hF4 d) ?_)
    intro b hb
    rw [hb, hd.1, PremRequestRows_lean hin.1 facts dl]
  obtain ⟨sh, hsh, -, hocc, hfr⟩ := shared_counts rp ra P A ⟨0, rows.val⟩ _ hin hin hL
    Produce.definitionOccurrences_budget Decide.framesOfAll_budget F hF req
  exact ⟨sh, hsh, hocc, hfr⟩

set_option maxHeartbeats 600000 in
/-- A completed isolated admission pays for the smaller of one accepting heap and
the copied paths. The returned vector charge includes the measured replay base. -/
theorem query_room_for_isolated {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (hin : BudgetInputs rp ra c.prog A)
    (rows : Usize) (hr : rows.val = L.rows) (hrows : rows.val < nameLimit)
    (initial cost : U64) {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room) :
    ∃ sh sup rho folds reg bound retained base,
      plan.Shared.new rp ra { steps := 0#usize, rows } = ok sh ∧
      List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val c.prog.definitions.zipIdx ∧
      (∀ d l, (mgetU sup.val d l).val = cl (min (supRd c.prog A L.rows d l) (cost.val / 8))) ∧
      RequestWalk rp ra sh rows sup folds reg rho ∧
      VRep rho.val c.prog.definitions.length (Room.rho c.prog A L.rows) ∧
      bound.val = cl (c.prog.bound A L.rows) ∧
      retained.val = cl (min (walkHeap c.prog A L.rows folds reg)
        (Dc c.prog A L.rows * (Kb c.prog folds.binmax.val (rhoMax c.prog A L.rows) + 1))) ∧
      plan.room.total_and_explanation rp ra (alloc.vec.Vec.deref sh.occs) bound initial cost retained = ok base ∧
      cl (reg.hren.val * bKeyEntry) ≤ room.val ∧ cl (reg.sw.val * bClassEdge) ≤ room.val ∧
      cl (folds.partsmax.val * bPlace) ≤ room.val ∧
      cl (folds.lmax.val * (1 + κ c.prog) * bOutcome) ≤ room.val ∧
      cl (c.prog.measures.length * bInteger) ≤ room.val ∧
      cl (isolatedPid c.prog A L.rows cost.val folds * bRecord) ≤ room.val ∧
      cl ((base.val + 2 * (c.prog.bound A L.rows * c.prog.bound A L.rows) +
        (walkHeap c.prog A L.rows folds reg + Hsup c.prog cost.val +
          Hureq c.prog A L.rows (cost.val / 24))) * bCell) ≤ room.val := by
  rw [← hr]
  obtain ⟨sh,hsh,hocc,hfr⟩ := isolatedShared hin rows hrows
  have hoccs := occsRep_zipIdx hocc
  let frames := alloc.vec.Vec.deref sh.frames
  let occs := alloc.vec.Vec.deref sh.occs
  have hfr0 : List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (c.prog.framesOf A rows.val d) planCap)
      frames.val (List.range c.prog.definitions.length) := by simpa [frames] using hfr
  have vfr := frames_vrep frames _ _ hfr0
  have oh : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val c.prog.definitions.zipIdx := by
    simpa [occs] using hoccs
  unfold plan.query_room_for at call
  rw [hsh,bind_ok] at call
  unfold plan.room.query_room_with at call
  obtain ⟨dn, rfl', call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨big, bigeq, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨keys, hkeys, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨apps,rs⟩, edges, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨sites, found, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨raw, reads, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨sup, readCap, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  have hL := resultOf (definition_edges_spec rp ra c.prog A hin occs oh) edges
  obtain ⟨ha, hb⟩ := siteEdges_of_lists hL
  have bigEq : big = UScalar.cast .U128 rows := (Result.ok_injective bigeq).symm
  have hbig : big.val = rows.val := by rw [bigEq,cast_usize_u128]
  have hsites := resultOf (site_frames_spec (alloc.vec.Vec.deref apps) (alloc.vec.Vec.deref rs)
    frames big hbig ha hb vfr) found
  have rawRep := resultOf (supplied_reads_spec rp ra c.prog A rows.val hin occs oh
    (alloc.vec.Vec.deref sites) (by simpa only [deref_val] using hsites)) reads
  have supRep := resultOf (request_reads_spec raw (some (initial,cost)) c.prog A rows.val rawRep) readCap
  obtain ⟨members, hm, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨args, ha', call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨first, hf, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨mem, records⟩, hw, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨mm, hm', call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨i, hi, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨second, hf', call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨unused,folds⟩, hw', call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨bound, hbnd, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨dc, hdc, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨sizes, hsizes, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨sc, hsc, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨sz, hsz, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨runs, hruns, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hq0, hhq0, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨rho, depths, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨rm,ru⟩, depthMax, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨reg, hreg, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨ins,gst,hg⟩, glob, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  have walks : RequestWalk rp ra sh rows sup folds reg rho := by
    rw [bigEq] at hm ha' hw hw' hreg
    exact ⟨keys,members,args,first,mem,records,mm,i,second,unused,hkeys,hm,ha',hf,hw,hm',hi,hf',hw',hreg⟩
  have hrep : Walkable c.prog := hin.2.2.2.2.1
  obtain ⟨b, bEq, bv⟩ :=
    Decide.programBound_of_encodable rp ra c.prog A occs frames rows.val hin.1 hrep.2 oh hfr0
  rw [hbnd] at bEq
  obtain rfl := Result.ok_injective bEq
  rw [nat_min_cl] at bv
  have dcv : dc.val = cl (Dc c.prog A rows.val) := by
    rw [mulValue hdc,cm_val,bv,cl_mul_cl,mulLeft]; rfl
  have size := resultOf (sized_spec rp ra c.prog A hin frames _ vfr) hsizes
  have hnd := hrep.2.2.1.1
  unfold nameLimit at hnd hrows
  have hdn : dn.val = cl c.prog.definitions.length := by
    have dnEq : dn = UScalar.cast .U128 (alloc.vec.Vec.len rp.definitions) :=
      (Result.ok_injective rfl').symm
    rw [dnEq,cast_usize_u128,cl_of_le (by unfold planCap; omega)]
    simpa using hin.1.1.length_eq
  have hal : (alloc.vec.Vec.deref apps).val.length = c.prog.definitions.length := by
    simpa using hL.1
  have fuel : (rows.val + 1) * ((alloc.vec.Vec.deref apps).val.length + 1) ≤ planCap := by
    rw [hal]
    have : (rows.val + 1) * (c.prog.definitions.length + 1) ≤ 2 ^ 64 * 2 ^ 32 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold planCap; omega
  have dr := resultOf (row_depths_spec (alloc.vec.Vec.deref apps) (alloc.vec.Vec.deref rs) big
    rows.val hbig (by unfold planCap; omega) (by simpa [hL.2.1] using hL.1.symm) fuel) depths
  have rhoRep : VRep rho.val c.prog.definitions.length (Room.rho c.prog A rows.val) := by
    rw [hal] at dr
    refine VRep_congr dr fun d _ => ?_
    rw [deref_val, deref_val, rhoIt_eq c.prog A _ _ _ (rhoLists_of c.prog A _ _ hL)]
    rfl
  obtain ⟨hrm,hru⟩ := resultOf (rho_max_spec rp ra c.prog A rows.val hin rho rhoRep) depthMax
  obtain ⟨-,-,hg0⟩ := resultOf (global_sizes_spec rp ra c.prog A rows.val hin frames vfr big
    (by rw [hbig,cl_of_le (by unfold planCap; omega)]) apps.val rs.val hL apps rs rfl rfl) glob
  obtain ⟨ins1,-,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨gst1,-,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hg1,hg1',call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨factor,hfactor,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨given,hgiven,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hg2,hg2',call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨mg,am⟩,hgms,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨units,hu,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨ag,hag,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨⟨input,request,fs⟩,hp,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hsup,hh,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨ku,hku,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hureq,hq',call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hmg,ham⟩ := resultOf (given_members_spec rp c.prog hin.1) hgms
  have unitsRep := resultOf (units_spec rp ra c.prog A hin) hu
  have amount := resultOf (amount_given_spec c.prog units unitsRep am ham) hag
  obtain ⟨inputEq,hrequest,hfs⟩ := resultOf (requestParams_spec (some (initial,cost))) hp
  change input = some (initial,cost) at inputEq
  rw [inputEq] at call
  have hsupVal := resultOf (hsup_spec c.prog request cost.val hrequest mg hmg) hh
  have kuVal := resultOf (key_parts_spec ru _ hru dn _ hdn) hku
  have hureqVal := resultOf (hureq_spec c.prog A rows.val fs (cost.val / 24) hfs ag amount ru ku hru kuVal) hq'
  obtain ⟨rreq,rreqEq,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨rr,-,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j6,h6,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j7,h7,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j8,h8,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j9,h9,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨pid,pidEq,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  iterate 2 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨meets,-,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  iterate 3 obtain ⟨_, -, call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨edgesCount,-,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨ks,-,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨kk,hkk,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j14,h14,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j15,h15,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hren,hrenEq,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j16,h16,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j17,h17,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j18,h18,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨j19,h19,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨hq,hqEq,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨base,baseEq,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨u,hu',baseEq⟩ := (HeapSpec.bind_eq_ok ..).mp baseEq
  obtain ⟨w,hwc,baseEq⟩ := (HeapSpec.bind_eq_ok ..).mp baseEq
  obtain ⟨must,hmust,baseEq⟩ := (HeapSpec.bind_eq_ok ..).mp baseEq
  obtain ⟨retained,retEq,baseEq⟩ := (HeapSpec.bind_eq_ok ..).mp baseEq
  obtain ⟨perPath,hper,retEq⟩ := (HeapSpec.bind_eq_ok ..).mp retEq
  obtain ⟨paths,hpaths,retEq⟩ := (HeapSpec.bind_eq_ok ..).mp retEq
  obtain ⟨square,hsq,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨twice,htw,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨h0,hh0,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨v,hv,call⟩ := (HeapSpec.bind_eq_ok ..).mp call
  obtain ⟨heap,placeTable,memoTable,classTable,parts,items,ints⟩ := qrD_heap (rp := rp) (kk := ks) (keys := keys) (rho := rm) (v := v) (dc := dc)
    (pid := pid) (meets := meets) (edges := edgesCount) (rr := rr) (mg := mg) (ins := ins1)
    (gst := gst1) (units := units) (folds := folds) (reg := reg) call
  have one : (1#u128 : U128).val = 1 := rfl
  have two : (2#u128 : U128).val = 2 := rfl
  have three : (3#u128 : U128).val = 3 := rfl
  have keyVal : kk.val = cl (Kb c.prog folds.binmax.val (rhoMax c.prog A rows.val)) := by
    unfold plan.room.key_parts_below at hkk
    obtain ⟨k,kEq,hkk⟩ := (HeapSpec.bind_eq_ok ..).mp hkk
    obtain ⟨j1,hj1,hkk⟩ := (HeapSpec.bind_eq_ok ..).mp hkk
    obtain ⟨j2,hj2,hkk⟩ := (HeapSpec.bind_eq_ok ..).mp hkk
    obtain ⟨j3,hj3,hkk⟩ := (HeapSpec.bind_eq_ok ..).mp hkk
    have kval := resultOf (key_parts_spec rm _ hrm dn _ hdn) kEq
    change rm.val = cl (rhoMax c.prog A rows.val) at hrm
    rw [addValue hkk,kval,mulValue hj3,mulValue hj2,addValue hj1,hrm,hdn,one]
    simp only [addLeft,mulLeft,cl_add_cl,cl_mul_cl,Kb,Kd]
  have mustVal : must.val = cl (walkHeap c.prog A rows.val folds reg) := by
    change hg.val = cl ((List.range c.prog.definitions.length).map fun d => hglobAt c.prog A rows.val d).sum at hg0
    rw [addValue hmust,addValue hwc,addValue hu',mulValue hhq0,cm_val,addValue hruns,mulValue hsz,
      size,mulValue hsc,runs_size_val,cells_size_val,mulValue hrenEq,addValue h15,mulValue h14,
      keyVal,addValue hg2',addValue hg1',hg0,mulValue hgiven,addValue hfactor,one,three]
    simp only [addLeft,mulLeft,cl_add_cl,cl_mul_cl,walkHeap,runsSize_eq,cellsSize_eq]
  have full : hq.val = cl (walkHeap c.prog A rows.val folds reg + Hsup c.prog cost.val +
      Hureq c.prog A rows.val (cost.val / 24)) := by
    rw [addValue hmust,addValue hwc,addValue hu'] at mustVal
    simp only [addLeft] at mustVal
    rw [addValue hqEq,addValue h19,addValue h18,addValue h17,addValue h16,hsupVal,hureqVal]
    simp only [addLeft,cl_add_cl]
    rw [Nat.add_assoc (walkHeap ..), ← addLeft (walkHeap ..), ← mustVal]
    simp only [addLeft]
    congr 1
    ac_rfl
  have keyCount := resultOf (most_keys_spec c.prog rp hin.1) hkeys
  have keyed : cl (folds.lmax.val * (1 + κ c.prog) * bOutcome) ≤ room.val := by
    rw [keyCount,← mulLeft,← cl_mul_cl folds.lmax.val,cl_add_cl,cl_mul_cl,mulLeft] at items
    exact items
  refine ⟨sh,sup,rho,folds,reg,bound,retained,base,hsh,hoccs,supRep,walks,rhoRep,bv,?_,baseEq,memoTable,classTable,parts,keyed,hin.1.2.1.length_eq ▸ ints,?_,?_⟩
  · have retainedVal := resultOf (min_spec must paths) retEq
    rw [retainedVal,mustVal,mulValue hpaths,dcv,addValue hper,keyVal,one]
    simp only [addLeft,mulLeft,cl_mul_cl,cl_min]
  · have supply := resultOf (rreq_spec c.prog A rows.val fs (cost.val / 24) hfs ag amount ru ku hru kuVal) rreqEq
    rw [addValue pidEq,addValue h8,mulValue h9,mulValue h7,addValue h6,cm_val,dcv,supply,three] at placeTable
    simpa only [addLeft,mulLeft,cl_add_cl,cl_mul_cl,isolatedPid] using placeTable
  · rw [addValue hv,addValue hh0,mulValue htw,mulValue hsq,bv,full,two] at heap
    simpa only [addLeft,mulLeft,cl_mul_cl,cl_add_cl] using heap

end Lemma.Link.RoomQ
