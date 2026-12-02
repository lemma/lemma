module
public import Specification.Link.Steps
public import Proofs.Steps.GivenSpecs
public import Proofs.Encode.IntakeBounds
public import Proofs.Encode.IntakeSealed
public import Proofs.Encode.IntakeTop

/-! The lookups of `core/src/eval/context.rs` that read the program (`site`, `application`,
`sealed`) against the evidence of the plan (package F2-A). The proofs are those of the intake
(`Proofs/Encode`): a context of a step environment satisfies what they need. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The context of a step environment is what the lookups need: it stands for the program, the
program is planned, and its table of expressions is well formed. -/
theorem gvCtxAgree {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnvCore ctx heap c L memo es) :
    Encode.CtxAgree ctx c.prog c.ann := by
  obtain ⟨⟨hprog, _, _⟩, ⟨hwp, _, _, _⟩, hrepr, _, hS, _⟩ := h
  have hplat := Encode.usize_max_64 hrepr.1.1
  have hP : c.prog.Representable := hrepr.1
  have hplan : Planned c.prog c.ann L := hS.planned
  refine ⟨hprog, Encode.partsEarlier_of_wf hwp, ?_, hplan.haccepted.hshaped,
    hplan.haccepted.hscope.1⟩
  intro D hD
  obtain ⟨Dl, hDl, hdr⟩ := Encode.List.Forall₂.exists_of_mem_left' hprog.1 hD
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hDl
  refine ⟨fun m hm => ?_, fun t ht row hrow => ?_⟩
  · obtain ⟨dm, hdm, hmr⟩ := Encode.List.Forall₂.exists_of_mem_left' hdr.1 hm
    exact Encode.rootOk_of_plan (A := c.ann) hP hwp hplan.hsmall hplan.haccepted.hshaped hplat hd
      (r := (some dm.label, dm.expr, c.ann.member d dm.label))
      (by simp only [Definition.rootsOf, List.mem_append, List.mem_map]; exact Or.inl ⟨dm, hdm, rfl⟩)
      hmr.2.2.2
  · obtain ⟨tl, htl, htr⟩ := Encode.List.Forall₂.exists_of_mem_left' hdr.2.2 ht
    obtain ⟨rl', hrl, hrr⟩ := Encode.List.Forall₂.exists_of_mem_left' htr.2 hrow
    exact Encode.rootOk_of_plan (A := c.ann) hP hwp hplan.hsmall hplan.haccepted.hshaped hplat hd
      (r := (none, rl'.size, c.ann.size d tl.measure rl'.name))
      (by simp only [Definition.rootsOf, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨tl, htl, rl', hrl, rfl⟩)
      hrr.2

theorem gvSite_proof : GvSite := by
  intro ctx heap c L memo es q k h hp
  have hca := gvCtxAgree h
  refine spec_mono (Encode.site_agree ctx heap h.2.1.2.2.1 q k hca hp) ?_
  intro r ⟨hn, hs⟩
  have hsites := Evidence.ofPlan_sitesRight c.prog c.ann
  cases r with
  | none =>
    simp only []
    cases hv : c.evidence.site k with
    | none => rfl
    | some d => exact (hn rfl d ((hsites k d).mp hv)).elim
  | some d =>
    simp only []
    exact (hsites k d.val).mpr (hs d rfl)

theorem gvSealed_proof : GvSealed := by
  intro ctx heap c L memo es q label k h hp
  exact Encode.sealed_agree ctx heap h.2.1.2.2.1 q label k (gvCtxAgree h) hp

/-- The label of a member of the program is a name. -/
theorem gvOwner_name {c : Ctx} (hP : c.prog.Representable) {d : Nat} {l : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {r : Option Nat × Expr × Ann}
    (hr : r ∈ D.rootsOf c.ann d) (hl : r.1 = some l) : l < nameLimit := by
  have hDm : D ∈ c.prog.definitions := List.mem_of_getElem? hD
  simp only [Definition.rootsOf, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨m, hm, rfl⟩ | ⟨t, _, row, _, rfl⟩
  · simp only [Option.some.injEq] at hl
    subst hl
    exact (hP.2.1.2.2.1 D hDm).1 m hm |>.1
  · simp at hl

theorem gvApplication_proof : GvApplication := by
  intro ctx heap c L memo es d n h
  have hca := gvCtxAgree h
  refine spec_mono (Encode.application_agree ctx d n hca.prog hca.parts hca.roots hca.shaped
    hca.nodup) ?_
  intro r ⟨hn, hs⟩
  cases r with
  | none =>
    simp only []
    cases hv : c.evidence.application d.val n.val with
    | none => rfl
    | some p => exact (hn rfl p.1 p.2 hv).elim
  | some p =>
    obtain ⟨o, e⟩ := p
    obtain ⟨l, x, hx, hev, hl⟩ := hs o e rfl
    refine ⟨l, x, ?_, hx, hev⟩
    have hP : c.prog.Representable := h.2.2.1.1
    cases o with
    | none => simp only [Option.map_none] at hl; subst hl; trivial
    | some u =>
      simp only [Option.map_some] at hl
      subst hl
      refine ⟨rfl, ?_⟩
      have hApp := (Evidence.ofPlan_application hca.nodup _ _ _ _).mp hev
      obtain ⟨D, hD, r, hr, hrl, _⟩ := hApp
      exact gvOwner_name hP hD hr hrl
