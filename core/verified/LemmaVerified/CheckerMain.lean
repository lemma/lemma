import LemmaVerified.CheckerRank
import LemmaVerified.CheckerOrig

/-!
# Proof 2: what `check` establishes

`check_spec`: `check.check` returns `ok` on every program, and when it accepts one, the
term pass (`TermsOK`), the member pass (`MembersOK`), the origin pass (`PathsL`, `OriginsOK`,
`ParamOrigOK`), the facts passes (pass-through globals, `ShapesOK`, `HeightsOK`, the reach of
every context) and ranking (`RankedOK`) hold.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- Everything the checker establishes about an accepted program. -/
def Accepted (inst : program.Scalar S) (P : program.Program S) (c : check.Checked) : Prop :=
  ∃ (lists : List (Option Usize)) (scopes : List check.Scope) (F : check.Facts) (B : check.Bounds),
    lists.length = P.binders.val.length ∧
    TermsOK inst P lists scopes c.syns.val ∧ MembersOK P scopes c.syns.val ∧
    FamiliesOK inst P scopes c.syns.val ∧
    FactsN P c.syns.val lists F ∧ FactsR P F ∧
    (∀ g : Usize, g.val < P.implicits.val.length → F.passes.val[g.val]! = passC P g) ∧
    ShapesOK P F.passes.val ∧ HeightsOK P c.aheights.val c.heights.val ∧
    ReachOK P F.passes.val none F.reaches.reach.val ∧ PassReachOK P F.passes.val F.reaches.pass_reach.val ∧
    B.needs = c.needs ∧ RankedOK P c.syns.val lists F B c.ranks ∧
    PathsL P c.paths.val ∧ OriginsOK P c.syns.val lists c.paths.val c.origins.val ∧
    (∀ (d : Usize) dd, P.defs.val[d.val]? = some dd →
      (∀ pd ∈ dd.params.val, ParamOrigOK P c.paths.val c.origins.val pd) ∧
        (∀ rd ∈ dd.results.val, ResOrigOK c.origins.val rd) ∧ ProvOrigOK P c.origins.val dd) ∧
    GlobOrigOK P c.origins.val

theorem facts_pre (inst : program.Scalar S) (P : program.Program S) (lists : List (Option Usize))
    (scopes : List check.Scope) (syns : List check.Syn) (hT : TermsOK inst P lists scopes syns)
    (hM : MembersOK P scopes syns) (hFm : FamiliesOK inst P scopes syns) : FactsPre P := by
  obtain ⟨hsl, -, hts⟩ := hT
  have hdef : ∀ d (hd : d < P.defs.val.length), P.defs.val[(⟨d, by scalar_tac⟩ : Usize).val]? =
      some P.defs.val[d] := fun d hd => by show P.defs.val[d]? = _; simp [hd]
  refine ⟨fun d hd pd hpd => ?_, fun d hd rd hrd => ?_, fun d hd pv hpv => ?_, fun g hg a ha => ?_,
    fun t ht d nm args provides callees he => ?_, fun t ht => (hts t ht).1.lt, fun d hd pd hpd a ha => ?_,
    fun f hf => ?_, fun d hd pd hpd f sz hm => ?_⟩
  · obtain ⟨-, -, h1, h2, -⟩ := hM.params ⟨d, by scalar_tac⟩ _ (hdef d hd) pd hpd
    exact ⟨fun a ha => by have := (h1 a ha).1; omega, fun pr hpr a ha => by have := (h2 pr hpr a ha).1; omega⟩
  · have := (hM.results ⟨d, by scalar_tac⟩ _ (hdef d hd) rd hrd).2.1; omega
  · obtain ⟨ig, hig, hm⟩ := hM.providers ⟨d, by scalar_tac⟩ _ (hdef d hd) pv hpv
    exact ⟨(List.getElem?_eq_some_iff.1 hig).1, by have := hm.1; omega⟩
  · have := hM.implicits P.implicits.val[g] (List.getElem_mem hg)
    rw [ha] at this
    have := this.1; omega
  · obtain ⟨hso, htl⟩ := hts t ht
    rw [he] at hso htl
    obtain ⟨dd, hdd, ha, hp, -⟩ := htl
    have hd : d.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd).1
    have hdd' : P.defs.val[d.val] = dd := (List.getElem?_eq_some_iff.1 hdd).2
    refine ⟨hd, fun b hb => ⟨fun hd' => ?_, ?_⟩, fun b hb => ?_⟩
    · obtain ⟨pd, hpd, -⟩ := ha b hb
      rw [hdd']; exact (List.getElem?_eq_some_iff.1 hpd).1
    · have := hso.lt (b.2, none) (by simp [kidsOf]; exact Or.inl ⟨b.1, by simpa using hb⟩)
      simpa using this
    · obtain ⟨ig, hig, -⟩ := hp b hb
      refine ⟨(List.getElem?_eq_some_iff.1 hig).1, ?_⟩
      have := hso.lt (b.2, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, by simpa using hb⟩)
      simpa using this
  · obtain ⟨-, -, -, -, hor⟩ := hM.params ⟨d, by scalar_tac⟩ _ (hdef d hd) pd hpd
    unfold OriginOK at hor
    cases hm : elemMeasP pd.ty with
    | none => rw [hm] at hor; rw [hor] at ha; cases ha
    | some x =>
      obtain ⟨f, sz⟩ := x
      rw [hm] at hor
      obtain ⟨fam, -, h1, -⟩ := hor
      obtain ⟨v, -, hv⟩ := h1 a ha
      have := hv.1; omega
  · have hfam : P.families.val[f]? = some P.families.val[f] := List.getElem?_eq_getElem hf
    obtain ⟨h1, h2⟩ := hFm f _ hfam
    refine ⟨h1, fun u a hu => ?_⟩
    have := h2 u _ hu
    have := this.1; omega
  · obtain ⟨-, -, -, -, hor⟩ := hM.params ⟨d, by scalar_tac⟩ _ (hdef d hd) pd hpd
    unfold OriginOK at hor
    rw [elemMeasP_of_meas hm] at hor
    obtain ⟨fam, hfam, -⟩ := hor
    exact (List.getElem?_eq_some_iff.1 hfam).1

/-- `check` returns `ok` on every program, and an accepted program satisfies `Accepted`. -/
theorem check_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) :
    ∃ r, check.check inst P = ok r ∧ ∀ c, r = .Ok c → Accepted inst P c := by
  unfold check.check
  obtain ⟨lists, hlists, hll⟩ := binder_lists_spec P
  obtain ⟨r, hr, hri⟩ := check_loop_spec inst hl P lists
  cases r with
  | Err e => exact ⟨_, by simp [hlists, hr]; rfl, fun c h => by cases h⟩
  | Ok pr =>
    rcases pr with ⟨scopes, syns⟩
    have hT := hri scopes syns rfl
    have hlen : (alloc.vec.Vec.deref syns).val.length = (alloc.vec.Vec.deref scopes).val.length := by
      simp [hT.1, hT.2.1]
    obtain ⟨m, hm, hmi⟩ := check_members_spec inst hl P (alloc.vec.Vec.deref scopes) (alloc.vec.Vec.deref syns) hlen
    cases m with
    | Err e => exact ⟨_, by simp [hlists, hr, hm]; rfl, fun c h => by cases h⟩
    | Ok u =>
      have hM : MembersOK P scopes.val syns.val := by simpa using (hmi rfl).1
      have hFm : FamiliesOK inst P scopes.val syns.val := by simpa using (hmi rfl).2
      have hkids : ∀ j (h : j < P.terms.val.length), ∀ r f, P.terms.val[j] = .Project r f → r.val < j :=
        fun j h r f hr => by
          have := (hT.2.2 j h).1.lt (r, none) (by rw [hr]; simp [kidsOf])
          simpa using this
      obtain ⟨pax, hpax, hpaxi⟩ := paths_of_spec P hkids
      cases pax with
      | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax]; rfl, fun c h => by cases h⟩
      | Ok paths =>
      have hPL := hpaxi paths rfl
      have hE : OEnv inst P (alloc.vec.Vec.deref lists).val scopes.val (alloc.vec.Vec.deref syns).val
          (alloc.vec.Vec.deref paths).val := ⟨by simpa using hT, by simpa using hM, by simpa using hPL⟩
      obtain ⟨ox, hox, hoxi⟩ := origins_of_spec inst P scopes.val (alloc.vec.Vec.deref syns)
        (alloc.vec.Vec.deref lists) (alloc.vec.Vec.deref paths) hE
      cases ox with
      | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox]; rfl, fun c h => by cases h⟩
      | Ok origs =>
      have hOK := hoxi origs rfl
      obtain ⟨dx, hdx, hdxi⟩ := origin_defs_spec P (alloc.vec.Vec.deref paths) (alloc.vec.Vec.deref origs)
        hM.implicitFams
        (fun d dd hdd pd hpd => ⟨by simpa using (hE.declOK hdd hpd).1, fun a ha => by
          have := ((hM.params d dd hdd pd hpd).2.2.1 a ha).1
          have h1 := hOK.1
          have h2 := hT.1
          simp only [deref_val] at h1 ⊢
          omega⟩)
        (fun d dd hdd rd hrd => by
          have := (hM.results d dd hdd rd hrd).2.1
          have h1 := hOK.1
          have h2 := hT.1
          simp only [deref_val] at h1 ⊢
          omega)
        (fun d dd hdd q hq => by
          obtain ⟨ig, hig, hmq⟩ := hM.providers d dd hdd q hq
          refine ⟨(List.getElem?_eq_some_iff.1 hig).1, ?_⟩
          have h1 := hOK.1
          have h2 := hT.1
          have h3 := hmq.1
          simp only [deref_val] at h1 ⊢
          omega)
      cases dx with
      | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox, hdx]; rfl, fun c h => by cases h⟩
      | Ok u3 =>
      have hPO := hdxi (by cases u3; rfl)
      obtain ⟨gx, hgx, hgxi⟩ := origin_globals_spec P (alloc.vec.Vec.deref origs) hM.implicitFams
        (fun g ig a hig hra => by
          have hmi := hM.implicits ig (List.mem_of_getElem? hig)
          rw [hra] at hmi
          have h1 := hOK.1
          have h2 := hT.1
          have h3 := hmi.1
          simp only [deref_val] at h1 ⊢
          omega)
      cases gx with
      | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox, hdx, hgx]; rfl, fun c h => by cases h⟩
      | Ok u4 =>
      have hGO := hgxi (by cases u4; rfl)
      have hpre := facts_pre inst P lists.val scopes.val syns.val hT hM hFm
      obtain ⟨passes, hps, hpl, hpv⟩ := passes_of_spec P hpre.globals
      have hpl' : (alloc.vec.Vec.deref passes).val.length = P.implicits.val.length := by simpa using hpl
      obtain ⟨sh, hsh, hshi⟩ := shapes_spec P hpre (alloc.vec.Vec.deref passes) hpl'
      cases sh with
      | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox, hdx, hgx, hps, hsh]; rfl, fun c h => by cases h⟩
      | Ok u2 =>
        have hS : ShapesOK P passes.val := by simpa using hshi (by cases u2; rfl)
        obtain ⟨hx, hhx, hhxi⟩ := heights_of_spec P hpre
        cases hx with
        | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox, hdx, hgx, hps, hsh, hhx]; rfl, fun c h => by cases h⟩
        | Ok ahs =>
          rcases ahs with ⟨ah, hs⟩
          have hH := hhxi ah hs rfl
          obtain ⟨rx, hrx, hrxi⟩ := reach_of_spec P hpre (alloc.vec.Vec.deref passes) hpl' none
          cases rx with
          | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox, hdx, hgx, hps, hsh, hhx, hrx]; rfl,
              fun c h => by cases h⟩
          | Ok reach =>
            have hRe := hrxi reach rfl
            obtain ⟨px, hpx, hpxi⟩ := pass_reaches_spec P hpre (alloc.vec.Vec.deref passes) hpl'
            cases px with
            | Err e => exact ⟨_, by simp [hlists, hr, hm, hpax, hox, hdx, hgx, hps, hsh, hhx, hrx, hpx]; rfl,
                fun c h => by cases h⟩
            | Ok preach =>
              have hPR := hpxi preach rfl
              obtain ⟨insts, hins, hinl, hini⟩ := insts_of_spec (alloc.vec.Vec.deref syns)
              let F : check.Facts := ⟨lists, passes, insts, ⟨reach, preach⟩⟩
              have hFN : FactsN P syns.val lists.val F := by
                refine ⟨rfl, hpl, fun r hr => ?_⟩
                have hrs : r < (alloc.vec.Vec.deref syns).val.length := by simp [hT.2.1]; exact hr
                obtain ⟨h', hh⟩ := hini r hrs
                refine ⟨h', ?_⟩
                have : syns.val[r]! = (alloc.vec.Vec.deref syns).val[r] := by
                  rw [get!_eq _ _ (by simpa using hrs)]; simp
                rw [this]; exact hh
              have hFR : FactsR P F := by
                refine ⟨hpl, by simpa using hRe.len, by simpa using hPR.len, fun g hg hne => ?_⟩
                by_cases hsome : (passes.val[g.val]!).isSome = true
                · exact ⟨hsome, by simpa using (hPR.some g hg (by simpa using hsome)).len⟩
                · have hnone : passes.val[g.val]! = none := by
                    cases h : passes.val[g.val]! with
                    | none => rfl
                    | some x => rw [h] at hsome; simp at hsome
                  exact absurd (by simpa using hPR.none g hg (by simpa using hnone)) hne
              have hv : ∀ j (h : j < P.terms.val.length), TermValid P syns.val lists.val j P.terms.val[j] :=
                fun j h => valid_of_tlocal inst P syns.val lists.val j _ P.terms.val[j] (hpre.kids j h) (hT.2.2 j h).2
              obtain ⟨x, hx, hxi⟩ := rank_spec P hpre F syns.val lists.val hFN hFR hv
              cases x with
              | Err e =>
                exact ⟨.Err e, by simp [hlists, hr, hm, hpax, hox, hdx, hgx, hps, hsh, hhx, hrx, hpx, hins]; rw [hx]; simp,
                  fun c h => by cases h⟩
              | Ok nr =>
                rcases nr with ⟨B, R⟩
                refine ⟨.Ok ⟨syns, B.needs, R, hs, ah, paths, origs⟩,
                  by simp [hlists, hr, hm, hpax, hox, hdx, hgx, hps, hsh, hhx, hrx, hpx, hins]; rw [hx]; simp,
                  fun c h => ?_⟩
                cases h
                exact ⟨lists.val, scopes.val, F, B, hll, hT, hM, hFm, hFN, hFR, hpv, by simpa using hS, hH,
                  by simpa using hRe, by simpa using hPR, rfl, hxi B R rfl, hPL, by simpa using hOK,
                  by simpa using hPO, by simpa using hGO⟩

end LemmaVerified
