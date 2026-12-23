module
public import Proofs.Plan.PremisesGlue
public import Proofs.Plan.Sealed

/-! `Facts.new` against `Program.OpenTo`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- A member with a `given` of the Lean whose label is open to the request. -/
def PremInv (P : Program) (A : Annotations) (d i : Nat) : Prop :=
  ∃ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D ∧ D.members[i]? = some m ∧
    m.expr.IsGiven ∧ P.OpenTo A d m.label

/-- The rule `row` for `PremInv`. -/
theorem PremInv_closed {rp : ir.program.Program} {P : Program} {A : Annotations}
    (hP : ProgramRep rp P) : ∀ d i target, PremInv P A d i → PremRowsAt rp d i = some target →
      ∀ t, PremGv rp target t → PremInv P A target t := by
  rintro d i target ⟨D, m, hD, hm, hg, ho⟩ hrows t ⟨rd, rm, u, f, h1, h2, h3⟩
  obtain ⟨rd0, rm0, a1, a2, a3⟩ := PremMemberAt_of_rep hP hD hm
  -- the rows
  have hrows' : ∃ y, PremRowsOf rm0.ty = some y ∧ y.val = target := by
    simp only [PremRowsAt, a1, a2, Option.bind_some, Option.map_eq_some_iff] at hrows
    exact hrows
  have hty : m.ty = .list (.inst {target}) ∨ m.ty = .list (.row target) :=
    (PremRowsOf_rep a3.2.1 target).mp hrows'
  -- the target definition and member
  obtain ⟨E, hE, hEr⟩ := Tt_F2_get' hP.1 target rd h1
  obtain ⟨mm, hmm, hmmr⟩ := Tt_F2_get' hEr.1 t rm h2
  have hgiven : mm.expr.IsGiven := by
    rw [← PremGiven_of_rep hmmr.2.2.2.1]; exact ⟨u, f, h3⟩
  refine ⟨E, mm, hE, hmm, hgiven, ?_⟩
  exact Program.OpenTo.row target mm.label d m.label D m hD (List.mem_of_getElem? hm) rfl hg ho hty
    E mm hE (List.mem_of_getElem? hmm) rfl hgiven

theorem PremMemLabel (ls : List Usize) (label : Usize) :
    (∃ j, j < ls.length ∧ ls[j]? = some label) ↔ label.val ∈ ls.map (·.val) := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact List.mem_map.mpr ⟨label, List.mem_of_getElem? h, rfl⟩
  · intro h
    obtain ⟨u, hu, hv⟩ := List.mem_map.mp h
    obtain ⟨j, hj, hjj⟩ := List.getElem_of_mem hu
    have : u = label := UScalar.eq_of_val_eq hv
    subst this
    exact ⟨j, hj, by rw [List.getElem?_eq_getElem hj, hjj]⟩

/-- The member that the Rust finds open without `row` is the one the Lean finds. -/
theorem PremDirect_lean {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hP : ProgramRep rp P) {apps : alloc.vec.Vec plan.occurrences.Application}
    (happs : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    {labels : List (alloc.vec.Vec Usize)} (hlab : ∀ k, PremLabelsAt rp apps.val labels k)
    {d i : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
    (hm : D.members[i]? = some m) :
    PremDirectMem rp apps.val labels d i ↔
      (P.root = d ∨ ∃ x ∈ P.applications A, x.2.1 = d ∧ m.label ∉ x.2.2.1.map Prod.fst) := by
  obtain ⟨rd, rm, h1, h2, h3⟩ := PremMemberAt_of_rep hP hD hm
  have hroot : rp.root.val = P.root := hP.2.2.1.1
  have hlbl : rm.label.val = m.label := h3.1.1
  unfold PremDirectMem PremDirectN
  constructor
  · rintro ⟨rd', rm', a1, a2, hdir⟩
    rw [h1] at a1; have := Option.some.inj a1; subst this
    rw [h2] at a2; have := Option.some.inj a2; subst this
    rcases hdir with hr | ⟨k, a, ls, ha, hl, hap, hn⟩
    · exact Or.inl (by omega)
    · right
      obtain ⟨x, hx, hxr⟩ := Tt_F2_get' happs k a ha
      obtain ⟨f, n, args, hnode, hargs, hf⟩ := PremApp_node hxr
      obtain ⟨f', n', args', hnode', ls', hls', hls''⟩ := hlab k a ha
      rw [hnode] at hnode'
      have := Option.some.inj hnode'
      obtain ⟨rfl, rfl, rfl⟩ := (by injection this with h1 h2 h3; exact ⟨h1, h2, h3⟩ :
        f = f' ∧ n = n' ∧ args = args')
      rw [hl] at hls'
      have := Option.some.inj hls'
      subst this
      refine ⟨x, List.mem_of_getElem? hx, ?_, ?_⟩
      · rw [← hxr.2.1.1]; exact hap
      · rw [PremArgsRep_labels hargs, ← hlbl]
        intro hmem
        apply hn
        rw [PremMemLabel, hls'']
        simpa [Function.comp_def] using hmem
  · rintro (hr | ⟨x, hx, hxd, hxn⟩)
    · exact ⟨rd, rm, h1, h2, Or.inl (by omega)⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨a, ha, hxr⟩ := Lemma.Machine.scan_forall₂_get? happs k x hk
      obtain ⟨f, n, args, hnode, hargs, hf⟩ := PremApp_node hxr
      obtain ⟨f', n', args', hnode', ls, hls, hls''⟩ := hlab k a ha
      rw [hnode] at hnode'
      have := Option.some.inj hnode'
      obtain ⟨rfl, rfl, rfl⟩ := (by injection this with h1 h2 h3; exact ⟨h1, h2, h3⟩ :
        f = f' ∧ n = n' ∧ args = args')
      refine ⟨rd, rm, h1, h2, Or.inr ⟨k, a, ls, ha, hls, by rw [hxr.2.1.1]; exact hxd, ?_⟩⟩
      rw [PremMemLabel, hls'']
      intro hmem
      apply hxn
      rw [PremArgsRep_labels hargs, ← hlbl]
      simpa [Function.comp_def] using hmem

/-- A member of the Rust, as a member of the Lean. -/
theorem PremLean_of_rust {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) {d i : Nat}
    {rd : ir.program.Definition} {rm : ir.program.Member} (h1 : rp.definitions.val[d]? = some rd)
    (h2 : rd.members.val[i]? = some rm) :
    ∃ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D ∧ D.members[i]? = some m ∧
      MemberRep rp.exprs.nodes.val rm m := by
  obtain ⟨D, hD, hDr⟩ := Tt_F2_get' hP.1 d rd h1
  obtain ⟨m, hm, hmr⟩ := Tt_F2_get' hDr.1 i rm h2
  exact ⟨D, m, hD, hm, hmr⟩

theorem PremFacts_from_apps (hApps : Produce.applications) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    (hP : ProgramRep rp P) :
    ∃ F : plan.premises.Facts, plan.premises.Facts.new rp ra = .ok F ∧
      List.Forall₂ (ApplicationRep rp ra) F.applications.val (P.applications A) ∧
      F.labels.val.length = F.applications.val.length ∧
      (∀ k, PremLabelsAt rp F.applications.val F.labels.val k) ∧ PremShape rp F.open.val ∧
      ∀ d i D m, P.definitions[d]? = some D → D.members[i]? = some m →
        (PremOn F.open.val d i ↔ m.expr.IsGiven ∧ P.OpenTo A d m.label) := by
  obtain ⟨apps, happs, hrep⟩ := hApps rp ra P A hI
  have hw : PremWf rp := PremWf_of_rep hP
  have hA : PremAppsOk rp apps.val := PremAppsOk_of_rep hrep
  have hcore := PremFactsNew_core rp ra hw apps happs hA (PremInv P A)
    (by
      intro labels hl hlab d i ⟨rd, rm, u, f, h1, h2, h3⟩ hdir
      obtain ⟨D, m, hD, hm, hmr⟩ := PremLean_of_rust hP h1 h2
      have hg : m.expr.IsGiven := by
        rw [← PremGiven_of_rep hmr.2.2.2.1]; exact ⟨u, f, h3⟩
      refine ⟨D, m, hD, hm, hg, ?_⟩
      rcases (PremDirect_lean hP hrep hlab hD hm).mp hdir with hr | ⟨x, hx, hxd, hxn⟩
      · rw [← hr]; exact Program.OpenTo.root _
      · exact Program.OpenTo.applied d m.label x hx hxd hxn)
    (PremInv_closed hP) (fun _ _ => True)
    (spec_mono (sealed_spec (A := A) (ra := ra) hP (alloc.vec.Vec.deref apps) (by rw [Lemma.Proofs.deref_val]; exact hrep))
      (fun _ ⟨v,hv,_⟩ => ⟨v,hv,trivial⟩))
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5, hF6, hF7, -⟩ := Lemma.Proofs.spec_imp_exists hcore
  have hFa : F.applications = apps := hF1
  refine ⟨F, hF, ?_, ?_, ?_, hF4, ?_⟩
  · rw [hFa]; exact hrep
  · rw [hFa]; exact hF2
  · rw [hFa]; exact hF3
  · intro d i D m hD hm
    constructor
    · intro hon
      obtain ⟨D', m', hD', hm', hg, ho⟩ := hF6 d i hon
      rw [hD] at hD'; have := Option.some.inj hD'; subst this
      rw [hm] at hm'; have := Option.some.inj hm'; subst this
      exact ⟨hg, ho⟩
    · rintro ⟨hg, ho⟩
      have key : ∀ d' l, P.OpenTo A d' l → ∀ (D : Definition) (m : MemberDecl) (idx : Nat),
          P.definitions[d']? = some D → D.members[idx]? = some m → m.label = l →
          m.expr.IsGiven → PremOn F.open.val d' idx := by
        intro d' l hopen
        induction hopen with
        | root l =>
          intro D m idx hD hm hl hg
          refine hF5 _ _ ((PremGv_iff hP hD hm).mpr hg) ?_
          exact (PremDirect_lean hP hrep hF3 hD hm).mpr (Or.inl rfl)
        | applied d' l a ha hd hl =>
          intro D m idx hD hm hlab hg
          refine hF5 _ _ ((PremGv_iff hP hD hm).mpr hg) ?_
          exact (PremDirect_lean hP hrep hF3 hD hm).mpr (Or.inr ⟨a, ha, hd, by rw [hlab]; exact hl⟩)
        | row d' l d'' l'' D'' m'' hD'' hm'' hlab'' hg'' ho'' hty E mm hE hmm hmlab hmg ih =>
          intro D m idx hD hm hlab hg
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm''
          have hon := ih D'' m'' j hD'' hj hlab'' hg''
          obtain ⟨rd, rm, a1, a2, a3⟩ := PremMemberAt_of_rep hP hD'' hj
          have hrows : PremRowsAt rp d'' j = some d' := by
            have := (PremRowsOf_rep a3.2.1 d').mpr hty
            obtain ⟨u, hu1, hu2⟩ := this
            simp [PremRowsAt, a1, a2, hu1, hu2]
          have hdlt : d'' < rp.definitions.val.length := (PremIndex_of_getElem? a1).1
          have hjl : j < rd.members.val.length := (PremIndex_of_getElem? a2).1
          have hgv := (PremGv_iff hP hD hm).mpr hg
          exact hF7 d'' hdlt rd a1 j hjl hon d' hrows idx hgv
      exact key d m.label ho D m i hD hm rfl hg

theorem PremFacts_lean (hApps : Produce.applications) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) :
    ∃ F : plan.premises.Facts, plan.premises.Facts.new rp ra = .ok F ∧
      List.Forall₂ (ApplicationRep rp ra) F.applications.val (P.applications A) ∧
      F.labels.val.length = F.applications.val.length ∧
      (∀ k, PremLabelsAt rp F.applications.val F.labels.val k) ∧ PremShape rp F.open.val ∧
      ∀ d i D m, P.definitions[d]? = some D → D.members[i]? = some m →
        (PremOn F.open.val d i ↔ m.expr.IsGiven ∧ P.OpenTo A d m.label) :=
  PremFacts_from_apps hApps hI hI.1

/-- `Facts.new` decides `Program.Sealed` of every definition. -/
theorem PremFacts_sealed (hApps : Produce.applications) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    (F : plan.premises.Facts) (hF : plan.premises.Facts.new rp ra = .ok F) :
    SealedRep F.sealed.val P A ∧ (F.acyclic = true ↔ P.Acyclic A) := by
  obtain ⟨apps, happs, hrep⟩ := hApps rp ra P A hI
  have hP := hI.1
  have hcore := PremFactsNew_core rp ra (PremWf_of_rep hP) apps happs (PremAppsOk_of_rep hrep)
    (fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun out cycle => SealedRep out P A ∧ (cycle = true ↔ P.Acyclic A))
    (sealed_spec hP (alloc.vec.Vec.deref apps) (by rw [Lemma.Proofs.deref_val]; exact hrep))
  obtain ⟨F', hF', -, -, -, -, -, -, -, hS⟩ := Lemma.Proofs.spec_imp_exists hcore
  rw [hF] at hF'
  have hFF : F = F' := by simpa using hF'
  rw [hFF]
  exact hS

end Lemma.Link
