module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.BoundFramesAll
public import Proofs.Plan.ReportsFacts

/-! `Shared::new`: the occurrences of every definition, the facts, and the frames. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The occurrences of each definition before `d`, as the Rust holds them. -/
def OccsRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (l : List (alloc.vec.Vec plan.occurrences.Occurrence)) (n : Nat) : Prop :=
  List.Forall₂ (fun v q => List.Forall₂ (OccurrenceRep rp ra) v.val (occsAt P A q)) l (List.range n)

theorem occsRep_zipIdx {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {l : List (alloc.vec.Vec plan.occurrences.Occurrence)}
    (h : OccsRep rp ra P A l P.definitions.length) :
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) l P.definitions.zipIdx := by
  unfold OccsRep at h
  rw [List.forall₂_iff_get] at h ⊢
  obtain ⟨hl, hh⟩ := h
  refine ⟨by simpa using hl, fun i h1 h2 => ?_⟩
  have h3 : i < P.definitions.length := by simpa using h2
  have := hh i h1 (by simpa using h3)
  simp only [List.get_eq_getElem, List.getElem_range] at this
  simp only [List.get_eq_getElem, List.getElem_zipIdx]
  unfold occsAt at this
  rw [List.getElem?_eq_getElem h3] at this
  simpa using this

/-- The loop of `Shared::new`: the occurrences and `request_rows` of every definition. -/
theorem shared_loop_for {I : PlanRelation} (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : I rp ra P A) (data : BudgetInputs rp ra P A)
    (hocc : Produce.definitionOccurrences I) (F : plan.premises.Facts)
    (hF : ∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
      Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl)) :
    plan.Shared.new_loop rp.exprs rp.definitions rp.measures rp.root ra
      (alloc.vec.Vec.len rp.definitions) (alloc.vec.Vec.new _) (alloc.vec.Vec.new Bool) F 0#usize
      ⦃ r => OccsRep rp ra P A r.1.val P.definitions.length ∧
        List.Forall₂ (fun (b : Bool) (d : Nat) => b = true ↔ P.RequestRows A d) r.2.val
          (List.range P.definitions.length) ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := data
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  unfold nameLimit at hnd
  unfold plan.Shared.new_loop plan.Shared.new_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec plan.occurrences.Occurrence) ×
        alloc.vec.Vec Bool × Usize) => P.definitions.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ P.definitions.length ∧ OccsRep rp ra P A q.1.val q.2.2.val ∧
      List.Forall₂ (fun (b : Bool) (d : Nat) => b = true ↔ P.RequestRows A d) q.2.1.val
        (List.range q.2.2.val))
  · rintro ⟨oc, rr, d⟩ ⟨hd, hoc, hrr⟩
    simp only at hd hoc hrr ⊢
    have hlen : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
      rw [alloc.vec.Vec.len_val]; exact hpl
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < P.definitions.length := by scalar_tac
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D := ⟨P.definitions[d.val], by simp [hd']⟩
      have hdn : NatRep d d.val := ⟨rfl, by unfold nameLimit; omega⟩
      obtain ⟨v2, hv2, hrep2⟩ := hocc rp ra P A d 0#u128 0 d.val D hin' hdn hD (by simp)
      rw [hv2]
      simp only [bind_ok]
      have hocl : oc.val.length = d.val := by rw [hoc.length_eq]; simp
      have hrl : rr.val.length = d.val := by rw [hrr.length_eq]; simp
      have hp1 : oc.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec oc v2 hp1 as ⟨oc1, hoc1⟩
      obtain ⟨b, hb, hbi⟩ := hF d d.val hdn hd'
      rw [hb]
      simp only [bind_ok]
      have hp2 : rr.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec rr b hp2 as ⟨rr1, hrr1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hd1]
        unfold OccsRep
        rw [hoc1, List.range_succ]
        refine List.rel_append hoc (List.Forall₂.cons ?_ List.Forall₂.nil)
        have : P.definitions[d.val]? = some D := hD
        simp only [occsAt, hD]
        simpa using hrep2
      · rw [hd1, hrr1, List.range_succ]
        exact List.rel_append hrr (List.Forall₂.cons hbi List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = P.definitions.length := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
        omega
      rw [this] at hoc hrr
      exact ⟨hoc, hrr⟩
  · exact ⟨by simp, by simp [OccsRep], by simp⟩

theorem shared_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A)
    (hocc : Produce.definitionOccurrences) (F : plan.premises.Facts)
    (hF : ∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
      Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl)) :
    plan.Shared.new_loop rp.exprs rp.definitions rp.measures rp.root ra
      (alloc.vec.Vec.len rp.definitions) (alloc.vec.Vec.new _) (alloc.vec.Vec.new Bool) F 0#usize
      ⦃ r => OccsRep rp ra P A r.1.val P.definitions.length ∧
        List.Forall₂ (fun (b : Bool) (d : Nat) => b = true ↔ P.RequestRows A d) r.2.val
          (List.range P.definitions.length) ⦄ :=
  shared_loop_for rp ra P A hin hin.budget hocc F hF

/-- What the checks of the spots share, as the Lean data. -/
structure SharedRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (L : Limits) (sh : plan.Shared) : Prop where
  occs : OccsRep rp ra P A sh.occs.val P.definitions.length
  apps : List.Forall₂ (ApplicationRep rp ra) sh.facts.applications.val (P.applications A)
  frames : List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A L.rows d) planCap)
    sh.frames.val (List.range P.definitions.length)
  memberOk : ∀ (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl),
    NatRep d dl → P.definitions[dl]? = some D → D.members[mi.val]? = some m →
    (∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nameLimit) →
    Decides (plan.premises.member_ok_with rp ra sh.facts d mi) (P.MemberOk A dl m)
  sealed : SealedRep sh.facts.sealed.val P A

/-- The portion of Shared used by request admission needs occurrence and frame
counts. Checking the types of members is independent of these two tables. -/
theorem shared_counts {I : PlanRelation} (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (rl : plan.reports.Limits)
    (hin : I rp ra P A) (data : BudgetInputs rp ra P A) (hL : LimitsRep rl L)
    (hocc : Produce.definitionOccurrences I) (hfr : Decide.framesOfAll I)
    (F : plan.premises.Facts) (hF1 : plan.premises.Facts.new rp ra = .ok F)
    (hF3 : ∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
      Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl)) :
    ∃ sh, plan.Shared.new rp ra rl = .ok sh ∧ sh.facts = F ∧
      OccsRep rp ra P A sh.occs.val P.definitions.length ∧
      List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A L.rows d) planCap)
        sh.frames.val (List.range P.definitions.length) := by
  unfold plan.Shared.new
  dsimp only
  rw [hF1]
  simp only [bind_ok]
  obtain ⟨res, hres, hocr, hrrr⟩ := Lemma.Proofs.spec_imp_exists
    (shared_loop_for rp ra P A hin data hocc F hF3)
  rw [hres]
  simp only [bind_ok]
  obtain ⟨oc, rr⟩ := res
  simp only at hocr hrrr
  have hfr' := hfr rp ra P A (alloc.vec.Vec.deref oc) (alloc.vec.Vec.deref rr) rl.rows L.rows hin
    hL.2 (by simpa using occsRep_zipIdx hocr) (by simpa using hrrr)
  obtain ⟨fr, hfr1, hfr2⟩ := hfr'
  refine ⟨⟨oc,F,fr⟩, ?_, rfl, hocr, hfr2⟩
  simp only [uncurry_apply_pair]
  rw [hfr1]
  simp only [bind_ok]

theorem shared_new_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (rl : plan.reports.Limits)
    (hin : PlanInputs rp ra P A) (hL : LimitsRep rl L)
    (hocc : Produce.definitionOccurrences) (hfacts : Decide.facts) (hfr : Decide.framesOfAll) :
    ∃ sh, plan.Shared.new rp ra rl = .ok sh ∧ SharedRep rp ra P A L sh := by
  obtain ⟨F, hF1, hF2, hFs, hF3, hF4⟩ := hfacts rp ra P A hin
  obtain ⟨sh, hr, hF, hocr, hfr2⟩ :=
    shared_counts rp ra P A L rl hin hin.budget hL hocc hfr F hF1 hF3
  subst F
  exact ⟨sh, hr, ⟨hocr, hF2, hfr2, hF4, hFs⟩⟩

end Lemma.Link
