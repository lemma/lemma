module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q46RegC

/-! `plan::room::regions`, the loop over the definitions whose roots the query may meet
(`regions_loop2_spec`) and `regions` (`regions_spec`): `Room.Hpath`, `Room.Hren`, `Room.Sw`,
`Room.entMax`, the parts of the paths of the global walks (the second sum of `Room.Hglob`) and the
instances of the own regions of the roots met (the third sum of `Room.Hglob`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- The parts of a key of `x`. -/
noncomputable def KDx (x : Nat) : Nat := Kd P (rho P A N x)

/-- What `regions` sums and maximizes over the definitions `< k`. -/
structure RegAcc [ReadPolicy P] (k : Nat) (a1 a2 a3 a4 a5 a6 : U128) : Prop where
  hpath : a1.val = cl ((List.range k).map fun x => rootsMet P A N x * (3 * KDx P A N x + 4)).sum
  hren : a2.val = cl ((List.range k).map fun x => 3 * rootsMet P A N x * regC P A N x).sum
  sw : a3.val = cl ((List.range k).map (rootsMet P A N)).sum
  ent : a4.val = cl (((List.range k).map fun x =>
    if 0 < rootsMet P A N x then entR P A N x else 0).foldr max 0)
  rel : a5.val = cl ((List.range k).map fun x =>
    rootsMet P A N x * ((Room.rho P A N x + 1) * KDx P A N x)).sum
  given : a6.val = cl ((List.range k).map fun x =>
    rootsMet P A N x * ((List.range P.definitions.length).map (ownFrames P A N x)).sum).sum

theorem nat_cl (k : Nat) (h : k ≤ planCap) (x : U128) (hx : x.val = k) : x.val = cl k := by
  rw [hx, cl_of_le h]

theorem lit_cl (k : Nat) (x : U128) (hx : x.val = k) (h : k ≤ planCap) : x.val = cl k := by
  rw [hx, cl_of_le h]

theorem cells_size_val : plan.room.CELLS_SIZE.val = cl 67 := by
  rw [show plan.room.CELLS_SIZE = 67#u128 by unfold plan.room.CELLS_SIZE; rfl]
  rw [cl_of_le (by unfold planCap; omega)]
  rfl

theorem runs_size_val : plan.room.RUNS_SIZE.val = cl 2 := by
  rw [show plan.room.RUNS_SIZE = 2#u128 by unfold plan.room.RUNS_SIZE; rfl]
  rw [cl_of_le (by unfold planCap; omega)]
  rfl

/-- `total`: the sum of a list, saturated. -/
theorem total_spec (xs : Slice U128) (n : Nat) (f : Nat → Nat) (hx : VRep xs.val n f) :
    plan.room.total xs ⦃ r => r.val = cl ((List.range n).map f).sum ⦄ := by
  unfold plan.room.total plan.room.total_loop plan.room.total_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => xs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ xs.val.length ∧ q.1.val = cl ((List.range q.2.val).map f).sum)
  · rintro ⟨m, i⟩ ⟨hi, hm⟩
    dsimp only at hi hm ⊢
    by_cases hil : i < Slice.len xs
    · have hil' : i.val < xs.val.length := (slice_len_lt xs i).mp hil
      simp only [hil, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hil')]
      simp only [bind_ok]
      step with sat_add_cl m xs.val[i.val] _ _ hm (hx.2 _ hil') as ⟨m1, hm1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hm1, hi1, sum_range_succ']
    · have hil' : ¬ i.val < xs.val.length := fun h => hil ((slice_len_lt xs i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = n := by rw [← hx.1]; omega
      rw [hm, hie]
  · exact ⟨by simp, by simp [cl_zero]⟩

/-- The loop of `regions` over the definitions. -/
theorem regions_loop2_spec [ReadPolicy P] (ra : ir.annotations.Annotations) (M : Nat → Nat → Nat) (e1 mm : Nat)
    (w : plan.room.Walk) (h2 : W2 P A N ra M e1 mm w)
    (rho : Slice U128) (hrho : VRep rho.val P.definitions.length (Room.rho P A N))
    (n : Usize) (hn : n.val = P.definitions.length) (dn : U128) (hdn : dn.val = cl P.definitions.length)
    (shapes : alloc.vec.Vec plan.room.Shape) (rows : alloc.vec.Vec (alloc.vec.Vec Usize))
    (places : alloc.vec.Vec U128)
    (hr : Reg0 P A N shapes.val rows.val places.val P.definitions.length)
    (met : alloc.vec.Vec U128) (hmet : VRep met.val P.definitions.length (metAt P A N))
    (fuel : U128) (hfuel : fuel.val = depthFuel P N) :
    plan.room.regions_loop2 w.program.exprs w.program.definitions w.program.measures w.program.root
      w.annotations w.rows w.low w.row w.arg w.keys w.e1 w.mem w.mem_max w.sup rho w.program.exprs
      w.program.definitions w.program.measures w.program.root n dn shapes rows places met fuel
      0#u128 0#u128 0#u128 0#u128 0#u128 0#u128 0#usize ⦃ r =>
        RegAcc P A N P.definitions.length r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 ⦄ := by
  rcases w with ⟨⟨ex, defs, meas, root⟩, ann, wrows, low, row, arg, wreg, keys, we1, mem, wmm, wsup⟩
  have hin := h2.hin
  have hw := h2.hw
  dsimp only at hin hw ⊢
  have hlow := h2.low
  have hrowt := h2.row
  have harg := h2.arg
  have hwrows := h2.rows
  have hproj := h2.proj
  dsimp only at hlow hrowt harg hwrows
  have hrep : Walkable P := hin.2.2.2.2.1
  have h3 : (3#u128 : U128).val = cl 3 := lit_cl 3 _ rfl (by unfold planCap; omega)
  have h4 : (4#u128 : U128).val = cl 4 := lit_cl 4 _ rfl (by unfold planCap; omega)
  have h2c : (2#u128 : U128).val = cl 2 := lit_cl 2 _ rfl (by unfold planCap; omega)
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have hnc : P.definitions.length + 1 ≤ planCap := by
    have := hrep.2.2.1.1; unfold nameLimit at this; unfold planCap; omega
  unfold plan.room.regions_loop2
  apply loop.spec_decr_nat (measure := fun (q : U128 × U128 × U128 × U128 × U128 × U128 × Usize) =>
      P.definitions.length - q.2.2.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.2.2.val ≤ P.definitions.length ∧
      RegAcc P A N q.2.2.2.2.2.2.val q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1)
  · rintro ⟨a1, a2, a3, a4, a5, a6, dd⟩ ⟨hd, ha⟩
    dsimp only at hd ha ⊢
    unfold plan.room.regions_loop2.body
    by_cases hdn' : dd < n
    · have hdd : dd.val < P.definitions.length := by scalar_tac
      simp only [hdn', ↓reduceIte]
      have hml : dd.val < met.val.length := by rw [hmet.1]; exact hdd
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx dd (List.getElem?_eq_getElem hml)]
      simp only [bind_ok]
      step with sat_mul_cl plan.room.CM met.val[dd.val] _ _ cm_val (hmet.2 _ hml) as ⟨rm, hrm⟩
      have hrm' : rm.val = cl (rootsMet P A N dd.val) := by rw [hrm, rootsMet_eq]
      by_cases hpos : rm > 0#u128
      · simp only [hpos, ↓reduceIte]
        have hRM : 0 < rootsMet P A N dd.val := by
          have : 0 < rm.val := by scalar_tac
          rw [hrm'] at this
          exact cl_pos.mp this
        have hrl : dd.val < rho.val.length := by rw [hrho.1]; exact hdd
        rw [slice_at dd (List.getElem?_eq_getElem hrl)]
        simp only [bind_ok]
        step with key_parts_spec rho.val[dd.val] (Room.rho P A N dd.val) (hrho.2 _ hrl) dn
          P.definitions.length hdn as ⟨kd, hkd⟩
        have hkd' : kd.val = cl (KDx P A N dd.val) := hkd
        step with region_rf_spec P A N shapes rows places.val hr dd hdd fuel hfuel as ⟨rf, hrf⟩
        step with new_folds_spec P n as ⟨folds, hfolds⟩
        rw [hn] at hfolds
        have hwr : WalkRep ra P A N true M e1 mm
            ⟨⟨ex, defs, meas, root⟩, ann, wrows, low, row, arg, true, keys, we1, mem, wmm, wsup⟩ :=
          ⟨hw.ann, rfl, hw.keys, hw.e1, hw.mm, hw.mem, hw.sup⟩
        apply spec_bind (walk_all_spec P A N P.definitions.length M e1 mm _ hin hwr
          (member P A N) (member P A N) (argCnt P A N (member P A N)) hlow hrowt harg hwrows hproj
          (alloc.vec.Vec.deref rf) (regionFrames P A N dd.val)
          (fun p hp => ⟨rf.val[p]'(by rw [hrf.1]; exact hp), by
            rw [deref_val]; exact List.getElem?_eq_getElem _, hrf.2 p (by rw [hrf.1]; exact hp)⟩)
          true folds FoldsN.zero hfolds)
        rintro ⟨mem1, folds1⟩ ⟨hF, -, -, -⟩
        rw [envG_root] at hF
        obtain ⟨hcs, hps⟩ := regFields_of P A N P.definitions.length M e1 mm
          (occWG P A N true (rootEnv P A N) true (regionFrames P A N dd.val))
        step with sized_spec ⟨ex, defs, meas, root⟩ ra P A hin (alloc.vec.Vec.deref rf)
          (regionFrames P A N dd.val) (by rw [deref_val]; exact hrf) as ⟨rs, hrs⟩
        step with sat_mul_cl 2#u128 rs _ _ h2c hrs as ⟨i13, hi13⟩
        step with sat_add_cl folds1.places i13 _ _ (by rw [hF.places, hps]) hi13 as ⟨rb, hrb⟩
        step with sat_mul_cl rs plan.room.CELLS_SIZE _ _ hrs cells_size_val as ⟨i14, hi14⟩
        step with sat_add_cl folds1.cells i14 _ _ (by rw [hF.cells, hcs]) hi14 as ⟨i15, hi15⟩
        step with sat_add_cl i15 rb _ _ hi15 hrb as ⟨rc, hrc⟩
        have hrc' : rc.val = cl (regC P A N dd.val) := by rw [hrc, regC_eq']
        step with sat_add_cl dn 1#u128 _ _ hdn h1 as ⟨i16, hi16⟩
        step with region_own_spec P A N shapes rows places.val hr dd hdd i16
          (by rw [hi16, cl_of_le hnc]) as ⟨own, hown⟩
        step with ent_spec P A N shapes rows places hr dd.val own hown n hn as ⟨ent, hent⟩
        step with sat_mul_cl plan.room.CM ent _ _ cm_val hent as ⟨i17, hi17⟩
        step with max_cl a4 i17 _ _ ha.ent hi17 as ⟨i18, hi18⟩
        step with sat_mul_cl 3#u128 kd _ _ h3 hkd' as ⟨i19, hi19⟩
        step with sat_add_cl i19 4#u128 _ _ hi19 h4 as ⟨i20, hi20⟩
        step with sat_mul_cl rm i20 _ _ hrm' hi20 as ⟨i21, hi21⟩
        step with sat_add_cl a1 i21 _ _ ha.hpath hi21 as ⟨i22, hi22⟩
        step with sat_mul_cl 3#u128 rm _ _ h3 hrm' as ⟨i23, hi23⟩
        step with sat_mul_cl i23 rc _ _ hi23 hrc' as ⟨i24, hi24⟩
        step with sat_add_cl a2 i24 _ _ ha.hren hi24 as ⟨i25, hi25⟩
        step with sat_add_cl a3 rm _ _ ha.sw hrm' as ⟨i26, hi26⟩
        step with sat_add_cl rho.val[dd.val] 1#u128 _ _ (hrho.2 _ hrl) h1 as ⟨i26a, hi26a⟩
        step with sat_mul_cl i26a kd _ _ hi26a hkd' as ⟨i26b, hi26b⟩
        step with sat_mul_cl rm i26b _ _ hrm' hi26b as ⟨i27, hi27⟩
        step with sat_add_cl a5 i27 _ _ ha.rel hi27 as ⟨i28, hi28⟩
        step with total_spec (alloc.vec.Vec.deref own) P.definitions.length (ownFrames P A N dd.val)
          (by rw [deref_val]; exact hown) as ⟨tot, htot⟩
        step with sat_mul_cl rm tot _ _ hrm' htot as ⟨i29, hi29⟩
        step with sat_add_cl a6 i29 _ _ ha.given hi29 as ⟨i30, hi30⟩
        step as ⟨dd1, hdd1⟩
        refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [hi22, hdd1, sum_range_succ']
        · rw [hi25, hdd1, sum_range_succ']
        · rw [hi26, hdd1, sum_range_succ']
        · rw [hi18, hdd1, foldr_max_range_succ, ← entR_eq]
          simp [hRM]
        · rw [hi28, hdd1, sum_range_succ']
        · rw [hi30, hdd1, sum_range_succ']
      · simp only [hpos, ↓reduceIte]
        have hRM : rootsMet P A N dd.val = 0 := by
          have : rm.val = 0 := by scalar_tac
          rw [hrm'] at this
          by_contra hc
          have := (cl_pos (a := rootsMet P A N dd.val)).mpr (Nat.pos_of_ne_zero hc)
          omega
        step as ⟨dd1, hdd1⟩
        refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [ha.hpath, hdd1, sum_range_succ', hRM]; simp
        · rw [ha.hren, hdd1, sum_range_succ', hRM]; simp
        · rw [ha.sw, hdd1, sum_range_succ', hRM]; simp
        · rw [ha.ent, hdd1, foldr_max_range_succ, hRM]; simp
        · rw [ha.rel, hdd1, sum_range_succ', hRM]; simp
        · rw [ha.given, hdd1, sum_range_succ', hRM]; simp
    · have hdd : ¬ dd.val < P.definitions.length := by scalar_tac
      simp only [hdn', ↓reduceIte, spec_ok]
      have hde : dd.val = P.definitions.length := by omega
      rw [hde] at ha
      exact ha
  · refine ⟨by simp, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [cl_zero]

/-- `regions`: the cells of the paths and of the renamer, the swaps, the most entries of a region
and the parts of the paths of the global walks, over the definitions whose roots the query meets. -/
theorem regions_spec [ReadPolicy P] (ra : ir.annotations.Annotations) (M : Nat → Nat → Nat) (e1 mm : Nat)
    (w : plan.room.Walk) (h2 : W2 P A N ra M e1 mm w) (hN : N < 2 ^ 64)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (P.framesOf A N))
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep w.program ra) v.val (p.1.occs A p.2 0)) occs.val
        P.definitions.zipIdx)
    (rho : Slice U128) (hrho : VRep rho.val P.definitions.length (Room.rho P A N)) :
    plan.room.regions w frames occs rho ⦃ r =>
      RegAcc P A N P.definitions.length r.hpath r.hren r.sw r.ent_max r.rel r.given ⦄ := by
  have hin := h2.hin
  have hrep : Walkable P := hin.2.2.2.2.1
  have hdl : w.program.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  have hnd := hrep.2.2.1.1
  unfold nameLimit at hnd
  have hann : w.annotations = ra := h2.hw.ann
  unfold plan.room.regions
  step as ⟨dn, hdn⟩
  have hnv : (alloc.vec.Vec.len w.program.definitions).val = P.definitions.length := by simp [hdl]
  have hdn' : dn.val = cl P.definitions.length := by
    rw [hdn, cast_usize_u128, hnv, cl_of_le (by unfold planCap; omega)]
  rw [hann]
  apply spec_bind (regions_loop0_spec P A N w.program ra hin occs hoccs)
  rintro ⟨shapes, rows, places⟩ hr
  dsimp only at hr ⊢
  step with zeros_rep (alloc.vec.Vec.len w.program.definitions) as ⟨met, hmet⟩
  rw [hnv] at hmet
  step with regions_loop1_spec P A N frames hfr rows hr.rwl (fun p hp g => hr.rows p hp g)
    (alloc.vec.Vec.len w.program.definitions) hnv met hmet as ⟨met1, hmet1⟩
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  step with sat_add_cl w.rows 1#u128 _ _ h2.rows h1 as ⟨i, hi⟩
  step with sat_add_cl dn 1#u128 _ _ hdn' h1 as ⟨i1, hi1⟩
  step with sat_mul_cl i i1 _ _ hi hi1 as ⟨fuel, hfuel⟩
  have hfuel' : fuel.val = depthFuel P N := by
    rw [hfuel]
    unfold depthFuel
    apply cl_of_le
    have : (N + 1) * (P.definitions.length + 1) ≤ 2 ^ 64 * 2 ^ 32 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold planCap
    omega
  rw [← hann]
  apply spec_bind (regions_loop2_spec P A N ra M e1 mm w h2 rho hrho
    (alloc.vec.Vec.len w.program.definitions) hnv dn hdn' shapes rows places hr met1 hmet1 fuel hfuel')
  rintro ⟨a1, a2, a3, a4, a5, a6⟩ hacc
  simpa using hacc

end Lemma.Link.RoomQ
