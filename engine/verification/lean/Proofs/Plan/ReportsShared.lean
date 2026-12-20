module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccDef

/-! `Shared::new`: the occurrences of every definition, the facts, and the frames. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The occurrences of the definition `q`, or none. -/
noncomputable def occsAt (P : Program) (A : Annotations) (q : Nat) : List (Expr × Bool × Ann) :=
  match P.definitions[q]? with
  | some D => D.occs A q
  | none => []

/-- The occurrences of each definition before `d`, as the Rust holds them. -/
def OccsRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (l : List (alloc.vec.Vec plan.occurrences.Occurrence)) (n : Nat) : Prop :=
  List.Forall₂ (fun v q => List.Forall₂ (OccurrenceRep rp ra) v.val (occsAt P A q)) l (List.range n)

theorem occsRep_zipIdx {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {l : List (alloc.vec.Vec plan.occurrences.Occurrence)}
    (h : OccsRep rp ra P A l P.definitions.length) :
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2)) l P.definitions.zipIdx := by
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

abbrev OccTable := alloc.vec.Vec (alloc.vec.Vec plan.occurrences.Occurrence)


/-- The loop of `Shared::new`: the occurrences of every definition. -/
theorem shared_loop_for (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A)
    (hocc : Produce.definitionOccurrences)
    {idx : eval.table.KeyTable} (built : eval.context.member_ann_table ra = ok idx) :
    plan.occurrences.collect_loop directRoots rp ra idx (alloc.vec.Vec.new _) () 0#usize
      ⦃ r => Lemma.Machine.History
        (fun q : OccTable × plan.occurrences.Direct × Usize =>
          plan.occurrences.collect_loop.body directRoots rp ra idx q.1 q.2.1 q.2.2)
        (fun q _ => q.1.val.length = q.2.2.val ∧ q.2.2.val ≤ rp.definitions.val.length)
        (alloc.vec.Vec.new _,(),0#usize) r ∧
        ∃ oc, r.1 = .Ok oc ∧ OccsRep rp ra P A oc.val P.definitions.length ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  unfold nameLimit at hnd
  unfold plan.occurrences.collect_loop
  apply Lemma.Machine.history
    (post := fun r : core.result.Result OccTable eval.storage.Stop × plan.occurrences.Direct =>
      ∃ oc, r.1 = .Ok oc ∧ OccsRep rp ra P A oc.val P.definitions.length)
    (measure := fun (q : OccTable × plan.occurrences.Direct × Usize) =>
      P.definitions.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ P.definitions.length ∧ OccsRep rp ra P A q.1.val q.2.2.val)
  · rintro ⟨oc, _, d⟩ ⟨hd, hoc⟩
    simp only at hd hoc ⊢
    have hlen : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
      rw [alloc.vec.Vec.len_val]; exact hpl
    have hocl : oc.val.length = d.val := by rw [hoc.length_eq]; simp
    unfold plan.occurrences.collect_loop.body
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hd' : d.val < P.definitions.length := by scalar_tac
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D := ⟨P.definitions[d.val], by simp [hd']⟩
      have hdn : NatRep d d.val := ⟨rfl, by unfold nameLimit; omega⟩
      obtain ⟨v2, hv2, hrep2⟩ := hocc rp ra P A d d.val D hin' hdn hD
      unfold plan.occurrences.definition_occurrences at hv2
      rw [built,bind_ok] at hv2
      have valid : d.val < rp.definitions.val.length := by omega
      have get := List.getElem?_eq_getElem valid
      simp only [HeapSpec.vec_index_ok get,
        plan.occurrences.Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.roots,
        bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨⟨answer,⟨⟩⟩,walk,rest⟩ := (HeapSpec.bind_eq_ok ..).mp hv2
      cases answer with
      | Err => simp [uncurry] at rest
      | Ok v =>
        have same : v = v2 := ok_injective rest
        subst v
        simp only [directRoots] at walk ⊢
        simp only [walk,bind_ok,uncurry]
        have hp1 : oc.val.length < Usize.max := by omega
        step with alloc.vec.Vec.push_spec oc v2 hp1 as ⟨oc1, hoc1⟩
        step as ⟨d1, hd1⟩
        refine ⟨hocl,by omega,by omega, ?_, by omega⟩
        rw [hd1]
        unfold OccsRep
        rw [hoc1, List.range_succ]
        refine List.rel_append hoc (List.Forall₂.cons ?_ List.Forall₂.nil)
        have : P.definitions[d.val]? = some D := hD
        simp only [occsAt, hD]
        simpa using hrep2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = P.definitions.length := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
        omega
      rw [this] at hoc
      exact ⟨⟨hocl,by omega⟩,oc,rfl,hoc⟩
  · exact ⟨by simp, by simp [OccsRep]⟩

/-- What the checks of the spots share, as the Lean data. -/
structure SharedRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (sh : plan.Shared) : Prop where
  occs : OccsRep rp ra P A sh.occs.val P.definitions.length
  apps : List.Forall₂ (ApplicationRep rp ra) sh.facts.applications.val (P.applications A)
  memberOk : ∀ (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl),
    NatRep d dl → P.definitions[dl]? = some D → D.members[mi.val]? = some m →
    (∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nodeLimit) →
    Decides (plan.premises.member_ok_with rp ra sh.facts d mi) (P.MemberOk A dl m)
  sealed : SealedRep sh.facts.sealed.val P A
  acyclic : sh.facts.acyclic = true ↔ P.Acyclic A

theorem all_occurrences_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A)
    (hocc : Produce.definitionOccurrences) :
    ∃ table, plan.occurrences.all_occurrences rp ra = ok table ∧
      OccsRep rp ra P A table.val P.definitions.length := by
  obtain ⟨idx,built,_⟩ := Lemma.Proofs.spec_imp_exists
    (TableSpec.member_ann_table_spec ra hin.workspace.annotations)
  obtain ⟨⟨r,u⟩, hres, -, oc, eq, hocr⟩ := Lemma.Proofs.spec_imp_exists
    (shared_loop_for rp ra P A hin hocc built)
  change r = .Ok oc at eq
  subst r
  refine ⟨oc,?_,hocr⟩
  simp only [plan.occurrences.all_occurrences,plan.occurrences.collect,built,bind_ok,
    ← show directRoots = plan.occurrences.Direct.Insts.Lemma_irPlanOccurrencesRootBuffer from rfl,
    hres,uncurry]

/-- `Shared::new` gives the occurrences of every definition and the facts. -/
theorem shared_occs (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations)
    (hin : PlanInputs rp ra P A)
    (hocc : Produce.definitionOccurrences)
    (F : plan.premises.Facts) (hF1 : plan.premises.Facts.new rp ra = .ok F) :
    ∃ sh, plan.Shared.new rp ra = .ok sh ∧ sh.facts = F ∧
      OccsRep rp ra P A sh.occs.val P.definitions.length := by
  obtain ⟨oc,run,hocr⟩ := all_occurrences_spec rp ra P A hin hocc
  unfold plan.premises.Facts.new plan.occurrences.applications at hF1
  rw [run,bind_ok] at hF1
  obtain ⟨apps,found,facts⟩ := (HeapSpec.bind_eq_ok ..).mp hF1
  refine ⟨⟨oc,F⟩,?_,rfl,hocr⟩
  simp only [plan.Shared.new,run,bind_ok,plan.Shared.from_occurrences,found,facts]

theorem shared_new_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations)
    (hin : PlanInputs rp ra P A)
    (hocc : Produce.definitionOccurrences) (hfacts : Decide.facts) :
    ∃ sh, plan.Shared.new rp ra = .ok sh ∧ SharedRep rp ra P A sh := by
  obtain ⟨F, hF1, hF2, hFs, hCycle, hF3, hF4⟩ := hfacts rp ra P A hin
  obtain ⟨sh, hr, hF, hocr⟩ := shared_occs rp ra P A hin hocc F hF1
  subst F
  exact ⟨sh, hr, ⟨hocr, hF2, hF4, hFs, hCycle⟩⟩

end Lemma.Link
