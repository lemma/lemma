module
public import Proofs.Reasons.Size
public import Proofs.Plan.BoundSize
public import Proofs.Plan.BoundSum
public import Proofs.Plan.BoundArith
public import Proofs.Room.Q52Query
public import Proofs.Room.RankedProgram
public import Proofs.Plan.ReportsAnnAll

/-! The premises and the reasons of the kind steps at the program (`Decide.holdsSteps`,
`Decide.reasonsSteps`) from the two decisions of the room (`Decide.queryRoom`: `query_room` is the
room saturated, `RoomQ.queryRoom_proof`; `Decide.unitSpan`: `unit_span_failures` lists where
`Program.HnfRoom` fails, `RoomUnit.unitSpan_proof`), and so `Decide.room` (`room_proof`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomDecide

/-- The reasons of the bound (`steps_reports`). -/
def QBound (P : Program) (A : Annotations) (L : Limits) (c : Reason) : Prop :=
  (c = .boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) ∨
    (c = .boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest)

/-- The failures of the Hermite normal form (`Program.HnfRoom`). -/
def QSpan (P : Program) (A : Annotations) (c : Reason) : Prop :=
  ∃ d l D m dim, c = .unitSpanTooLarge d l ∧ P.definitions[d]? = some D ∧
    D.member l = some m ∧ Hnf.amountDim m.ty = some dim ∧
    ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim)

/-- The reasons of the room (`room_reports`). -/
def QRoom (P : Program) (A : Annotations) (L : Limits) (c : Reason) : Prop :=
  (c = .roomAboveLimit ∧ RankedProgram P A ∧ ¬ P.queryRoom A L.rows ≤ Room.roomCap) ∨
    QSpan P A c

theorem qSteps_split (P : Program) (A : Annotations) (L : Limits) (c : Reason) :
    RS.QSteps P A L c ↔ QBound P A L c ∨ QRoom P A L c := by
  rw [RS.qSteps_iff]
  unfold QBound QRoom QSpan
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem qBound_qRoom (P : Program) (A : Annotations) (L : Limits) (c : Reason)
    (h1 : QBound P A L c) (h2 : QRoom P A L c) : False := by
  unfold QBound at h1
  unfold QRoom QSpan at h2
  rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    rcases h2 with ⟨h, -⟩ | ⟨_, _, _, _, _, h, -⟩ <;> simp at h

/-- `steps_reports`: the reasons of the bound, each once. -/
theorem steps_reports_bound (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (hin : PlanInputs rp ra P A)
    (rl : plan.reports.Limits) (hrl : LimitsRep rl L) (sh : plan.Shared)
    (hsh : SharedOccsFrames rp ra P A L sh) (Qt : Reason → Prop)
    (out : alloc.vec.Vec plan.reports.Report) (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QBound P A L c → Qt c) :
    plan.steps_reasons.steps_reports rp rl sh plan.reports.Spot.Program out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Steps new (QBound P A L) ⦄ := by
  unfold plan.steps_reasons.steps_reports
  dsimp only
  obtain ⟨b, hb, hbv⟩ := Decide.programBound_proof rp ra P A (alloc.vec.Vec.deref sh.occs)
    (alloc.vec.Vec.deref sh.frames) L.rows hin (by simpa using hsh.occs) (by simpa using hsh.frames)
  rw [hb]
  simp only [lift]
  have hcast : ∀ x : Usize, (UScalar.cast .U128 x).val = x.val := cast_usize_u128
  have hsteps : rl.steps.val = L.steps := hrl.1.1
  have hlt : L.steps < nameLimit := hrl.1.2
  have hcap1 : nameLimit < planCap := by unfold nameLimit planCap; omega
  have hL := LONGEST_val
  have hcap2 : longest < planCap := by unfold longest planCap; omega
  have hp1 : (b > UScalar.cast .U128 rl.steps) ↔ ¬ P.bound A L.rows ≤ L.steps := by
    have : (b > UScalar.cast .U128 rl.steps) ↔ b.val > (UScalar.cast .U128 rl.steps).val := Iff.rfl
    rw [this, hbv, hcast, hsteps]
    show min (P.bound A L.rows) planCap > L.steps ↔ _
    omega
  have hp2 : (b > UScalar.cast .U128 plan.bound.LONGEST) ↔ ¬ P.bound A L.rows ≤ longest := by
    have : (b > UScalar.cast .U128 plan.bound.LONGEST) ↔
        b.val > (UScalar.cast .U128 plan.bound.LONGEST).val := Iff.rfl
    rw [this, hbv, hcast, hL]
    show min (P.bound A L.rows) planCap > longest ↔ _
    omega
  have hs1 : ∀ c, (c = Reason.boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) → Qt c := fun c h =>
    hQt c (Or.inl h)
  have hs2 : ∀ c, (c = Reason.boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) → Qt c := fun c h =>
    hQt c (Or.inr h)
  step with RS.push_if_steps (fun c => c = .boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) out
    (b > UScalar.cast .U128 rl.steps) plan.reports.Reason.BoundAboveSteps .boundAboveSteps trivial
    (fun c' => by rw [hp1]) Qt hcap hs1 as ⟨out1, new1, hout1, hnew1⟩
  have hcap0 : Cap out.val.length (fun c => Qt c ∧ ¬ (fun _ => False) c) := hcap.mono (fun _ h => h.1)
  have hcapA := RS.Cap.stage hcap0 hnew1 (fun c h => ⟨hs1 c h, fun h => h⟩)
  have hql1 : out1.val.length = out.val.length + new1.length := by rw [hout1]; simp
  have hdis : ∀ c, (c = Reason.boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) →
      ((fun _ => False) c ∨ (c = Reason.boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps)) → False := by
    rintro c ⟨rfl, -⟩ (h | ⟨h, -⟩) <;> simp at h
  step with RS.push_if_steps (fun c => c = .boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) out1
    (b > UScalar.cast .U128 plan.bound.LONGEST) plan.reports.Reason.BoundAboveLongest
    .boundAboveLongest trivial (fun c' => by rw [hp2])
    (fun c => Qt c ∧ ¬ ((fun _ => False) c ∨ (c = Reason.boundAboveSteps ∧
      ¬ P.bound A L.rows ≤ L.steps)))
    (by rw [hql1]; exact hcapA) (fun c h => ⟨hs2 c h, fun h' => hdis c h h'⟩)
    as ⟨out2, new2, hout2, hnew2⟩
  refine ⟨new1 ++ new2, by rw [hout2, hout1]; simp, ?_⟩
  exact (hnew1.append hnew2 (fun c h h' => hdis c h' (Or.inr h))).congr (fun c => Iff.rfl)

/-- The report of a member whose unit vectors pass the room. -/
def unitReport (p : Usize × Usize) : plan.reports.Report :=
  { spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Steps,
    reason := plan.reports.Reason.UnitSpanTooLarge p.1 p.2, secondary := false }

/-- The loop of `room_reports` pushes a report for each failure, in order. -/
theorem room_reports_loop_spec (failures : alloc.vec.Vec (Usize × Usize))
    (out : alloc.vec.Vec plan.reports.Report)
    (hcap : out.val.length + failures.val.length ≤ Usize.max) :
    plan.steps_reasons.room_reports_loop out failures 0#usize ⦃ out' =>
      out'.val = out.val ++ failures.val.map unitReport ⦄ := by
  unfold plan.steps_reasons.room_reports_loop plan.steps_reasons.room_reports_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) =>
      failures.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ failures.val.length ∧
      q.1.val = out.val ++ (failures.val.take q.2.val).map unitReport)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    by_cases hjl : j.val < failures.val.length
    · have hjl' : j < alloc.vec.Vec.len failures := (vec_len_lt failures j).mpr hjl
      simp only [hjl', ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, failures.val[j.val]? = some x :=
        ⟨failures.val[j.val], List.getElem?_eq_getElem hjl⟩
      rw [vec_idx j hx]
      simp only [bind_ok]
      obtain ⟨x1, x2⟩ := x
      have hroom : o.val.length < Usize.max := by
        rw [ho]
        simp only [List.length_append, List.length_map, List.length_take]
        omega
      step with RS.steps_report_spec o _ hroom as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, List.take_add_one, hx]
      simp [unitReport]
    · have hjl' : ¬ j < alloc.vec.Vec.len failures := by rw [vec_len_lt]; exact hjl
      simp only [hjl', ↓reduceIte, spec_ok]
      have : j.val = failures.val.length := by omega
      rw [ho, this, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem ROOM_CAP_spec : plan.room.ROOM_CAP ⦃ r => r.val = Room.roomCap ⦄ := by
  unfold plan.room.ROOM_CAP Room.roomCap
  have h := UScalar.ShiftLeft_IScalar_spec (1#u128) (61#i32) (UScalar.size .U128) (by simp)
    (by simp) rfl
  simp only [HShiftLeft.hShiftLeft] at h ⊢
  refine spec_mono h ?_
  intro z hz
  rw [hz.1]
  have : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  simp [IScalar.toNat, this]
  decide

theorem roomCap_lt : Room.roomCap < planCap := by
  unfold Room.roomCap planCap; omega

/-- The room saturated is within `roomCap` exactly when the room is. -/
theorem room_le_iff (r : U128) (x : Nat) (hr : r.val = min x planCap) (c : U128)
    (hc : c.val = Room.roomCap) : (r ≤ c) ↔ x ≤ Room.roomCap := by
  have h1 : (r ≤ c) ↔ r.val ≤ c.val := Iff.rfl
  have := roomCap_lt
  rw [h1, hr, hc]
  omega

/-- The labels of the members of a representable program are names. -/
theorem label_lt (P : Program) (hP : P.Representable) {d l : Nat} {D : Definition}
    {m : MemberDecl} (hD : P.definitions[d]? = some D) (hm : D.member l = some m) :
    d < nameLimit ∧ l < nameLimit := by
  obtain ⟨-, hnamed, hcount, -⟩ := hP
  have hDm : D ∈ P.definitions := List.mem_of_getElem? hD
  have hd : d < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  have hmm : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hl : m.label = l := by simpa using List.find?_some hm
  refine ⟨by have := hcount.1; omega, ?_⟩
  rw [← hl]
  exact ((hnamed.2.2.1 D hDm).1 m hmm).1

/-- No failure of the Hermite normal form is listed exactly when `Program.HnfRoom` holds. -/
theorem empty_iff_hnf (P : Program) (A : Annotations) (out : alloc.vec.Vec (Usize × Usize))
    (hiff : ∀ d l, (d, l) ∈ out.val.map (fun p => (p.1.val, p.2.val)) ↔
      ∃ D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧
        Hnf.amountDim m.ty = some dim ∧
        ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim)) :
    out.val.length = 0 ↔ P.HnfRoom A := by
  constructor
  · intro h0 d l D m dim hD hm hdim
    by_contra hno
    have := (hiff d l).mpr ⟨D, m, dim, hD, hm, hdim, hno⟩
    have h0' : out.val = [] := List.length_eq_zero_iff.mp h0
    rw [h0'] at this
    simp at this
  · intro hhnf
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hmem : (p.1.val, p.2.val) ∈ out.val.map (fun p => (p.1.val, p.2.val)) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨D, m, dim, hD, hm, hdim, hno⟩ := (hiff _ _).mp hmem
    exact hno (hhnf _ _ D m dim hD hm hdim)

/-- **`holds_program` of the kind steps** decides `Spot.Holds`, from the two decisions of the
room. The room is computed only for ranked evidence. -/
theorem holdsSteps_of (hQR : Decide.queryRoom) (hUS : Decide.unitSpan) : Decide.holdsSteps := by
  intro rp ra P A L rl sh hin hAll hL hsh
  simp only [plan.holds_program]
  obtain ⟨b, hb, hbv⟩ := Decide.programBound_proof rp ra P A (alloc.vec.Vec.deref sh.occs)
    (alloc.vec.Vec.deref sh.frames) L.rows hin (by simpa using hsh.occs) (by simpa using hsh.frames)
  rw [hb]
  simp only [bind_ok]
  obtain ⟨h, hh, hhi⟩ := Decide.stepsHold_proof b rl L (P.bound A L.rows) hL hbv
  rw [hh]
  simp only [bind_ok]
  have hrows : rl.rows.val = L.rows := hL.2.1
  obtain ⟨out, hout, -, hiff⟩ := hUS rp ra P A hin
  have hemp := empty_iff_hnf P A out hiff
  by_cases hht : h = true
  · simp only [hht, ↓reduceIte]
    obtain ⟨k, hk, hkv⟩ :=
      Lemma.Proofs.spec_imp_exists (RankedProg.ranked_program_spec rp ra P A hin hAll)
    rw [hk]
    simp only [bind_ok]
    by_cases hkt : k = true
    · simp only [hkt, ↓reduceIte]
      have hR : RankedProgram P A := hkv.mp hkt
      obtain ⟨r, hr, hrv⟩ := hQR rp ra P A (alloc.vec.Vec.deref sh.occs)
        (alloc.vec.Vec.deref sh.frames) rl.rows hin hR (by simpa using hsh.occs)
        (by rw [hrows]; simpa using hsh.frames)
      rw [hr]
      simp only [bind_ok]
      obtain ⟨c, hc, hcv⟩ := Lemma.Proofs.spec_imp_exists ROOM_CAP_spec
      rw [hc]
      simp only [bind_ok]
      have hle := room_le_iff r (P.queryRoom A rl.rows.val) hrv c hcv
      rw [hrows] at hle
      by_cases hrc : r ≤ c
      · simp only [hrc, ↓reduceIte]
        rw [hout]
        simp only [bind_ok, alloc.vec.Vec.is_empty]
        refine ⟨_, rfl, ?_⟩
        simp only [Spot.Holds, decide_eq_true_eq]
        constructor
        · intro h0
          exact ⟨(hhi.mp hht).1, (hhi.mp hht).2, fun _ => hle.mp hrc, hemp.mp h0⟩
        · rintro ⟨-, -, -, hhnf⟩
          exact hemp.mpr hhnf
      · simp only [hrc, ↓reduceIte]
        refine ⟨false, rfl, ?_⟩
        simp only [Spot.Holds, Bool.false_eq_true, false_iff]
        rintro ⟨-, -, h3, -⟩
        exact hrc (hle.mpr (h3 hR))
    · have hkf : k = false := by simpa using hkt
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      rw [hout]
      simp only [bind_ok, alloc.vec.Vec.is_empty]
      refine ⟨_, rfl, ?_⟩
      simp only [Spot.Holds, decide_eq_true_eq]
      constructor
      · intro h0
        exact ⟨(hhi.mp hht).1, (hhi.mp hht).2, fun hR => absurd (hkv.mpr hR) hkt, hemp.mp h0⟩
      · rintro ⟨-, -, -, hhnf⟩
        exact hemp.mpr hhnf
  · have hf : h = false := by simpa using hht
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, rfl, ?_⟩
    simp only [Spot.Holds, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, -⟩
    exact hht (hhi.mpr ⟨h1, h2⟩)

/-- The reports of the failures of the Hermite normal form, one per failure. -/
theorem failures_are (P : Program) (A : Annotations) (hP : P.Representable)
    (fs : List (Usize × Usize)) (hnd : (fs.map fun p => (p.1.val, p.2.val)).Nodup)
    (hiff : ∀ d l, (d, l) ∈ fs.map (fun p => (p.1.val, p.2.val)) ↔
      ∃ D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧
        Hnf.amountDim m.ty = some dim ∧
        ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim)) :
    ReasonsAre plan.reports.Rejection.Steps (fs.map unitReport) (QSpan P A) := by
  have hrep : ∀ p ∈ fs, QSpan P A (.unitSpanTooLarge p.1.val p.2.val) ∧
      ReasonRep (plan.reports.Reason.UnitSpanTooLarge p.1 p.2)
        (.unitSpanTooLarge p.1.val p.2.val) := by
    intro p hp
    have hmem : (p.1.val, p.2.val) ∈ fs.map (fun p => (p.1.val, p.2.val)) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨D, m, dim, hD, hm, hdim, hno⟩ := (hiff _ _).mp hmem
    have hlt := label_lt P hP hD hm
    exact ⟨⟨_, _, D, m, dim, rfl, hD, hm, hdim, hno⟩, ⟨rfl, hlt.1⟩, ⟨rfl, hlt.2⟩⟩
  have hinv : ∀ (p : Usize × Usize) (c : Reason),
      ReasonRep (plan.reports.Reason.UnitSpanTooLarge p.1 p.2) c →
        c = .unitSpanTooLarge p.1.val p.2.val := by
    intro p c h
    cases c <;> simp [ReasonRep] at h
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := h
    rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, rfl, rfl, _, (hrep p hp).1, (hrep p hp).2⟩
  · rintro c ⟨d, l, D, m, dim, rfl, hD, hm, hdim, hno⟩
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((hiff d l).mpr ⟨D, m, dim, hD, hm, hdim, hno⟩)
    refine ⟨unitReport p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    have := (hrep p hp).2
    simp only [Prod.mk.injEq] at hpe
    rw [← hpe.1, ← hpe.2]
    exact this
  · rw [List.pairwise_map]
    have hpw := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
    refine hpw.imp (fun {p q} hpq c hc hc' => hpq ?_)
    have e1 := hinv p c hc
    have e2 := hinv q c hc'
    rw [e1] at e2
    simp only [Reason.unitSpanTooLarge.injEq] at e2
    rw [e2.1, e2.2]

/-- `room_reports`: the reasons of the room, each once. -/
theorem room_reports_spec (hQR : Decide.queryRoom) (hUS : Decide.unitSpan)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (hin : PlanInputs rp ra P A)
    (hAll : AnnRepAll ra A)
    (rl : plan.reports.Limits) (hrl : LimitsRep rl L) (sh : plan.Shared)
    (hsh : SharedOccsFrames rp ra P A L sh) (Qt : Reason → Prop)
    (out : alloc.vec.Vec plan.reports.Report) (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QRoom P A L c → Qt c) :
    plan.steps_reasons.room_reports rp ra rl sh plan.reports.Spot.Program out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Steps new (QRoom P A L) ⦄ := by
  unfold plan.steps_reasons.room_reports
  dsimp only
  have hrows : rl.rows.val = L.rows := hrl.2.1
  obtain ⟨k, hk, hkv⟩ :=
    Lemma.Proofs.spec_imp_exists (RankedProg.ranked_program_spec rp ra P A hin hAll)
  rw [hk]
  simp only [bind_ok]
  let Q1 : Reason → Prop := fun c =>
    c = .roomAboveLimit ∧ RankedProgram P A ∧ ¬ P.queryRoom A L.rows ≤ Room.roomCap
  have hs1 : ∀ c, Q1 c → Qt c := fun c h => hQt c (Or.inl h)
  apply spec_bind (Pₘ := fun out1 : alloc.vec.Vec plan.reports.Report => ∃ new1,
    out1.val = out.val ++ new1 ∧ ReasonsAre plan.reports.Rejection.Steps new1 Q1)
  · by_cases hkt : k = true
    · simp only [hkt, ↓reduceIte]
      have hR : RankedProgram P A := hkv.mp hkt
      obtain ⟨r, hr, hrv⟩ := hQR rp ra P A (alloc.vec.Vec.deref sh.occs)
        (alloc.vec.Vec.deref sh.frames) rl.rows hin hR (by simpa using hsh.occs)
        (by rw [hrows]; simpa using hsh.frames)
      rw [hr]
      simp only [bind_ok]
      obtain ⟨c, hc, hcv⟩ := Lemma.Proofs.spec_imp_exists ROOM_CAP_spec
      rw [hc]
      simp only [bind_ok]
      have hle := room_le_iff r (P.queryRoom A rl.rows.val) hrv c hcv
      rw [hrows] at hle
      have hgt : (r > c) ↔ (RankedProgram P A ∧ ¬ P.queryRoom A L.rows ≤ Room.roomCap) := by
        rw [← hle]
        simp only [gt_iff_lt, not_le, hR, true_and]
      exact RS.push_if_steps Q1 out (r > c) plan.reports.Reason.RoomAboveLimit .roomAboveLimit
        trivial (fun c' => by simp only [Q1]; rw [hgt]) Qt hcap hs1
    · have hkf : k = false := by simpa using hkt
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨[], by simp, ?_⟩
      have hno : ∀ c, ¬ Q1 c := fun c ⟨_, hR, _⟩ => hkt (hkv.mpr hR)
      exact ⟨by simp, fun c h => absurd h (hno c), List.Pairwise.nil⟩
  rintro out1 ⟨new1, hout1, hnew1⟩
  obtain ⟨fs, hfs, hnd, hiff⟩ := hUS rp ra P A hin
  rw [hfs]
  simp only [bind_ok]
  have hare2 := failures_are P A hin.2.2.2.2.1 fs.val hnd hiff
  have hdis : ∀ c, Q1 c → QSpan P A c → False := by
    rintro c ⟨rfl, -⟩ ⟨_, _, _, _, _, h, -⟩
    simp at h
  have hcapA := hcap.after hnew1 hs1
  have hroom : out1.val.length + fs.val.length ≤ Usize.max := by
    obtain ⟨cs, hcsn, hcsq, hcsl⟩ := hare2.toList
    have := hcapA cs hcsn (fun c hc => ⟨hQt c (Or.inr (hcsq c hc)),
      fun h => hdis c h (hcsq c hc)⟩)
    rw [hout1]
    simp only [List.length_append, List.length_map] at hcsl ⊢
    omega
  step with room_reports_loop_spec fs out1 hroom as ⟨out2, hout2⟩
  refine ⟨new1 ++ fs.val.map unitReport, by rw [hout2, hout1]; simp, ?_⟩
  exact (hnew1.append hare2 hdis).congr (fun c => Iff.rfl)

/-- **`steps_reasons`** gives the reports of the kind steps at the spot, from the two decisions of
the room. -/
theorem reasonsSteps_of (hQR : Decide.queryRoom) (hUS : Decide.unitSpan) :
    Decide.reasonsSteps := by
  intro d P A L hrep hP hA hL sh hsh s x hsx out hroom
  have hin : PlanInputs d.program d.annotations P A :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hP, hA⟩
  have hAll : AnnRepAll d.annotations A := annRepAll_of hrep.2.2.1 hrep.2.2.2.2.1 hA.2.2
  have hother : x ≠ .program → ∀ y ∈ Reports P A L, y.kind = .steps → y.spot = x → False := by
    intro hx y hy hk hs
    have h := hy.1
    rw [hk, hs] at h
    exact fails_other P A L .steps (Or.inr rfl) x hx y.reason h
  unfold plan.reasons.steps_reasons
  cases s with
  | Program =>
    cases x with
    | program =>
      have hQ : ∀ c, RS.QSteps P A L c ↔ Spot.Fails P A L (rejectionIr .Steps) .program c ∧
          (c.InExpression → ¬ P.TooManyOccurrences A) ∧
          (c.WalksExpression → Spot.RootFits P A .program) := fun c => Iff.rfl
      have hsec : ∀ c, ¬ Spot.Secondary P A L (rejectionIr .Steps) .program c := fun c h => by
        simp [Spot.Secondary] at h
      have hcap := cap_of_room P A L .Steps (RS.QSteps P A L) hQ hsec out.val.length hroom
      have hrl := hrep.2.2.2.2.2
      have hsp := steps_reports_bound d.program d.annotations P A L hin d.limits hrl
        sh hsh (RS.QSteps P A L) out hcap
        (fun c h => (qSteps_split P A L c).mpr (Or.inl h))
      obtain ⟨out1, hout1, new1, hnew1, hare1⟩ := Lemma.Proofs.spec_imp_exists hsp
      rw [hout1]
      simp only [bind_ok]
      have hcap1 := hcap.after hare1 (fun c h => (qSteps_split P A L c).mpr (Or.inl h))
      have hl1 : out1.val.length = out.val.length + new1.length := by rw [hnew1]; simp
      have hsp2 := room_reports_spec hQR hUS d.program d.annotations P A L hin hAll d.limits hrl
        sh hsh (fun c => RS.QSteps P A L c ∧ ¬ QBound P A L c) out1 (by rw [hl1]; exact hcap1)
        (fun c h => ⟨(qSteps_split P A L c).mpr (Or.inr h), fun h' => qBound_qRoom P A L c h' h⟩)
      obtain ⟨out2, hout2, new2, hnew2, hare2⟩ := Lemma.Proofs.spec_imp_exists hsp2
      have hare := (hare1.append hare2 (qBound_qRoom P A L)).congr
        (fun c => (qSteps_split P A L c).symm)
      obtain ⟨h1, h2, h3⟩ := reports_final P A L .Steps (new1 ++ new2) _ hare hQ hsec
      exact ⟨out2, new1 ++ new2, hout2, by rw [hnew2, hnew1]; simp, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Measure m =>
    cases x with
    | measure n =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports, plan.steps_reasons.room_reports],
        by simp, by simp, fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Definition m =>
    cases x with
    | definition n =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports, plan.steps_reasons.room_reports],
        by simp, by simp, fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Member m l =>
    cases x with
    | member n k =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports, plan.steps_reasons.room_reports],
        by simp, by simp, fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Size m n u =>
    cases x with
    | size a b c =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports, plan.steps_reasons.room_reports],
        by simp, by simp, fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])

/-- `Decide.room` from the two decisions of the room. -/
theorem room_of (hQR : Decide.queryRoom) (hUS : Decide.unitSpan) : Decide.room :=
  ⟨holdsSteps_of hQR hUS, reasonsSteps_of hQR hUS⟩

/-- The Rust decides and reports the room of the query. -/
theorem room_proof : Decide.room := room_of RoomQ.queryRoom_proof RoomUnit.unitSpan_proof

end Lemma.Link.RoomDecide
