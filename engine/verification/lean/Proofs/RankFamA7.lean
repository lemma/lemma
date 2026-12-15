module
public import Proofs.RankFamA3
public import Proofs.FramesSited

/-! `RankFam Fam.apply`: the instance that an application makes is as a request makes it, and its
arguments are ranked places of a rank below the member they bind. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankA

theorem ranked_apply_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {f n : Nat} {args : List (Nat × Expr)} {a : Ann} (h : Ranked P A Γ ops (.apply f n args) a) :
    a.parts.length = args.length ∧
      ∀ p ∈ args.zip a.parts, p.2.rank < (A.member f p.1.1).rank := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | apply hl hb hr hk => exact ⟨hl, hk⟩
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- An argument of a tied application is tied, of a rank below the member it binds. -/
theorem apply_arg_tied {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)} (hT : TiedP c A ⟨Φ, .apply f n args⟩) {l : Nat}
    {x : Expr} (hx : (l, x) ∈ args) :
    TiedP c A ⟨Φ, x⟩ ∧ ∃ r' l'', c.Tied A ⟨Φ, x⟩ r' l'' ∧ r' < (A.member f l).rank := by
  obtain ⟨r0, l0, d, Γ, ns, ops, a, hd, hocc, hm⟩ := hT
  have hr := hocc.ranked hS.planned.haccepted.hranked
  obtain ⟨hl, hk⟩ := ranked_apply_inv hr
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  have hi' : i < a.parts.length := by omega
  have hmem : (args[i], a.parts[i]) ∈ args.zip a.parts :=
    List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩
  have hn : (Expr.apply f n args).bodyOp? = none := by simp [Expr.bodyOp?]
  have hg : ¬ (Expr.apply f n args).IsGiven := by simp [Expr.IsGiven]
  have hxp : x ∈ (Expr.apply f n args).parts := List.mem_map.mpr ⟨(l, x), hx, rfl⟩
  have hmem2 : (x, a.parts[i]) ∈ (Expr.apply f n args).parts.zip a.parts := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, Expr.parts]; omega, ?_⟩
    simp [Expr.parts, hxi]
  have hocc2 := OccR.part hocc hmem2 hn hg
  have ht := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨Φ, x⟩)
    (hocc.part_not_sizeOf hS hxp hn hg) hd hocc2
  have hrk := hk _ hmem
  rw [hxi] at hrk
  exact ⟨⟨_, _, ht⟩, _, _, ht, hrk⟩

theorem argument_mem {f : Nat} {p : Key} {Φ : Frame} {args : List (Nat × Expr)} {l : Nat}
    {t : Thunk} (h : (Instance.mk f p (args.map fun a => (a.1, Thunk.pending a.2 Φ))).argument l =
      some t) : l ∈ args.map Prod.fst ∧ ∃ x, (l, x) ∈ args ∧ t = .pending x Φ := by
  unfold Instance.argument Instance.arguments at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl := List.find?_some ha
  have hm := List.mem_of_find?_eq_some ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  simp only [decide_eq_true_eq] at hl
  subst hl
  exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, x.2, by simpa using hx, rfl⟩

/-- The path of an application is of an instance at a site only when no list element encloses it, and
then the site is the definition applied, and what the application binds is sealed. -/
theorem apply_site {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)}
    (hFr : ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat), FrameTy c.prog A Φ Γ ns ∧
      Occ c.prog A d Γ ns (.apply f n args) a ∧ ∃ T, Typed c.prog Γ (.apply f n args) T)
    (hsite : ∀ d, c.evidence.site Φ.instance.path = some d → d = Φ.instance.definition) :
    ∀ d', c.evidence.site
      (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position) = some d' →
      Φ.positions = [] ∧ d' = f ∧
        ∀ l ∈ args.map Prod.fst, c.evidence.Sealed (Φ.instance.path ++ [.application n]) l := by
  intro d' hs
  by_cases hpos : Φ.positions = []
  · rw [hpos, List.map_nil, List.append_nil] at hs
    obtain ⟨d0, l, args', hs0, hap⟩ := FramesSitedProof.site_app_inv (Ctx.sitesRight c) hs
    have hd0 : d0 = Φ.instance.definition := hsite d0 hs0
    obtain ⟨d1, Γ, a, ns, hFT, hocc, -⟩ := hFr
    have hΓ : Γ.definition = d1 := infra.occDefinition c.prog A d1 Γ ns _ a hocc
    cases hFT with
    | mk hw hi hd hl hn hb =>
      have hdd : Φ.instance.definition = d1 := hd.trans hΓ
      have hbound : Φ.bound = [] := List.map_eq_nil_iff.mp hpos
      have hbl : Φ.binders = [] := by simp [Frame.binders, hbound]
      have hns : ns = [] := by
        have h1 : Γ.binders.length = 0 := by rw [← hl, hbl]; rfl
        rw [h1] at hn
        exact List.length_eq_zero_iff.mp hn
      obtain ⟨D, hD, r, hr, F, b, hm, hflag⟩ :=
        FramesSitedProof.occ_flag hocc (by simp [Expr.IsSizeOf])
      have hb : b = false := hflag hns
      subst hb
      have hd01 : d0 = d1 := hd0.trans hdd
      subst hd01
      obtain ⟨D', hD', r', hr', hr'l, o, ho, hofl, hoe, -⟩ :=
        (hS.agrees.2.2 d0 n l (.apply d' n args')).mp hap
      have hDD : D' = D := by
        rw [hD] at hD'
        exact (Option.some.inj hD').symm
      subst hDD
      have hnd := hS.planned.haccepted.hscope.1 d0 D' hD
      unfold Definition.names at hnd
      have hx : ((Expr.apply f n args), F, false, a) ∈ D'.occs A d0 0 :=
        List.mem_flatMap.mpr ⟨r, hr, hm⟩
      have hy : o ∈ D'.occs A d0 0 :=
        List.mem_flatMap.mpr ⟨r'.2, List.mem_map.mpr ⟨r', hr', rfl⟩, ho⟩
      have gx : (fun (o : Expr × Nat × Bool × Ann) =>
          match o.1 with
          | .apply _ n _ => some n
          | _ => none) (Expr.apply f n args, F, false, a) = some n := rfl
      have gy : (fun (o : Expr × Nat × Bool × Ann) =>
          match o.1 with
          | .apply _ n _ => some n
          | _ => none) o = some n := by
        simp only [hoe]
      have := FramesSitedProof.filterMap_nodup_inj hnd hx hy gx gy
      rw [← this] at hoe
      simp only [Expr.apply.injEq] at hoe
      obtain ⟨hf, -, hargs⟩ := hoe
      refine ⟨hpos, hf.symm, ?_⟩
      intro l' hl'
      refine ⟨Φ.instance.path, d0, n, d', args', rfl, hs0, ⟨l, hap⟩, ?_⟩
      rw [← hargs]
      exact hl'
  · exact (FramesSitedProof.site_pos_none (Ctx.sitesRight c) hpos hs).elim

end RankA

end Lemma.Ir
