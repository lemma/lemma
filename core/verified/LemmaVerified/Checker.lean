import LemmaVerified.CheckerRanked

/-!
# Proof 2: a program the checker accepts is well typed and ranked

`check_sound`: if the translated `check.check` accepts program `P`, then its model
`absProgram P` is well typed (`LemmaCore.WTProgram`, for every root definition) and
ranked (`LemmaCore.Ranked`, for every depth `L` of request rows, with the ranks and the
heights the checker returns, the width `width P + 1` and the height bound
`heightBound c`), so type soundness (`LemmaCore.type_soundness`) and termination
(`LemmaCore.termination`) hold for it.

`check_total`: `check.check` returns `ok` on every program: an acceptance or a
rejection, never the translation's failure.

The hypotheses on the scalar type `S` (`LawfulScalar` and `hfits`) and on the name
table (`P.names.val.Nodup`) are the only ones. The checker itself establishes every
other property (`check_spec`).
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

theorem usize_bound (n : Nat) (h : n ≤ Usize.max) : n < 2 ^ UScalarTy.Usize.numBits := by
  rw [Usize.max_def, Usize.numBits_def] at h
  have : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
  omega

/-- The Usize with value `k`, for `k` in range. -/
def usizeOf (k : Nat) : Usize :=
  if h : k < 2 ^ UScalarTy.Usize.numBits then UScalar.ofNatCore k h else 0#usize

theorem usizeOf_val (k : Nat) (h : k ≤ Usize.max) : (usizeOf k).val = k := by
  unfold usizeOf
  simp only [usize_bound k h, ↓reduceDIte]
  simp only [UScalar.ofNatCore, UScalar.val, BitVec.toNat_ofFin]

theorem usizeOf_eq (i : Usize) : usizeOf i.val = i :=
  (usize_eq_iff _ _).2 (usizeOf_val i.val (by scalar_tac))

/-- A width above the size of every term of the program. -/
def width (P : program.Program S) : Nat :=
  ((List.range P.terms.val.length).map fun k => (absTerm P (usizeOf k)).size).sum + 1

theorem size_lt_width (P : program.Program S) (a : Usize) (h : a.val < P.terms.val.length) :
    (absTerm P a).size < width P := by
  unfold width
  have : (absTerm P a).size ∈ (List.range P.terms.val.length).map fun k => (absTerm P (usizeOf k)).size :=
    List.mem_map.2 ⟨a.val, List.mem_range.2 h, by rw [usizeOf_eq]⟩
  have := List.le_sum_of_mem this
  omega

theorem exists_usize (n : Nat) (h : n ≤ Usize.max) : ∃ u : Usize, u.val = n := ⟨usizeOf n, usizeOf_val n h⟩

theorem predBounds_abs (P : program.Program S) (pr : program.Pred) :
    LemmaCore.predBounds (absPred P pr) = (predTerms pr).map (absTerm P) := by
  cases pr <;> simp [absPred, LemmaCore.predBounds, predTerms]

theorem ctxT_root (scopes : List check.Scope) (syns : List check.Syn) (lists : List (Option Usize))
    (a : Usize) (d : Option Usize) (ty : Option program.Ty) (h : MemberOK scopes syns a d ty)
    (dn : Nat) (hd : ∀ o, d = some o → dn = o.val) :
    CtxT scopes syns lists ⟨dn, []⟩ a.val :=
  ⟨fun o ho => hd o (h.2.2.1 o ho), fun b hb => by rw [h.2.1] at hb; cases hb⟩

theorem ctxR_root (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn)
    (lists : List (Option Usize)) (needs : List Usize) (a : Usize) (d : Option Usize) (ty : Option program.Ty)
    (h : MemberOK scopes syns a d ty) : CtxR P scopes syns lists needs [] a.val :=
  fun b hb => by rw [h.2.1] at hb; cases hb

/-- A bound on the heights of definitions and on the heights their terms need. -/
def heightBound (c : check.Checked) : Nat :=
  (c.heights.val.map (·.val)).sum + (c.aheights.val.map (·.val)).sum

/-- The ranking of an accepted program, for request rows at most `L` segments deep. -/
def cfgOf (P : program.Program S) (c : check.Checked) (L : Nat) : LemmaCore.Cfg :=
  ⟨rankOf c.ranks, htOf c.heights.val, width P + 1, L, heightBound c⟩

theorem get_le_sum (l : List Usize) (i : Nat) : (l[i]!).val ≤ (l.map (·.val)).sum := by
  by_cases h : i < l.length
  · rw [get!_eq _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨l[i], List.getElem_mem h, rfl⟩)
  · simp [h]

/-- What the checker assumes of the scalar type: its operations return, and the kind
of a literal is a kind it fits. -/
structure LawfulKinds (inst : program.Scalar S) (pr : LemmaCore.Prim S program.ScalarKind) : Prop where
  lawful : LawfulScalar inst
  fits : ∀ s k, inst.kind s = ok k → pr.fits s k = true
  /-- `is_one` is the literal 1 of `pr` (`LemmaCore.Scale.isOne`), which decides fallback units. -/
  one : OneOK inst pr

/-- `check` never fails: it accepts or rejects every program. -/
theorem check_total (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) :
    ∃ r, check.check inst P = ok r := by
  obtain ⟨r, hr, -⟩ := check_spec inst hl P
  exact ⟨r, hr⟩

/-- Proof 2: an accepted program is well typed and ranked. -/
theorem check_sound (inst : program.Scalar S) (pr : LemmaCore.Prim S program.ScalarKind)
    (hk : LawfulKinds inst pr) (P : program.Program S) (hn : P.names.val.Nodup) (c : check.Checked)
    (h : check.check inst P = ok (.Ok c)) :
    (∀ root, root < P.defs.val.length → LemmaCore.WTProgram (absProgram P) pr (typingOf inst) root) ∧
      ∀ L, LemmaCore.Ranked (absProgram P) (cfgOf P c L) := by
  obtain ⟨r, hr, hri⟩ := check_spec inst hk.lawful P
  rw [h] at hr
  simp only [ok.injEq] at hr
  obtain ⟨lists, scopes, F, B, hll, hT, hM, hFm, hFN, hFR, hpas, hS, hH, hRe, hPR, hBn, hR, -⟩ := hri c hr.symm
  obtain ⟨hshape, hBo, hRa⟩ := hR
  have hK : RankFacts inst P lists scopes c.syns.val F B c.ranks c.aheights.val c.heights.val :=
    ⟨hT, hM, hFm, hFN, hpas, hS, hH, hRe, hPR, hBo, hRa⟩
  have hpre := facts_pre inst P lists scopes c.syns.val hT hM hFm
  have hsl := hT.1
  have hsy := hT.2.1
  have typed := typed_terms inst pr hk.fits hk.lawful hk.one P hn lists scopes c.syns.val hll hT hM
  have hdlen : P.defs.val.length ≤ Usize.max := P.defs.property
  have himp : P.implicits.val.length ≤ Usize.max := P.implicits.property
  -- abstract definitions, parameters, results
  have getdef : ∀ d (dd : LemmaCore.Def S program.ScalarKind), (absProgram P).defs[d]? = some dd →
      ∃ (du : Usize) (dd0 : program.Def), du.val = d ∧ P.defs.val[du.val]? = some dd0 ∧ dd = absDef P dd0 := by
    intro d dd hd
    obtain ⟨hdl, rfl⟩ := (abs_defs P d dd).1 hd
    obtain ⟨du, hdu⟩ := exists_usize d (by omega)
    exact ⟨du, _, hdu, by simp [hdu, hdl], rfl⟩
  have mem_param : ∀ (dd0 : program.Def) pd, pd ∈ (absDef P dd0).params →
      ∃ pd0 ∈ dd0.params.val, pd = absParam P pd0 := by
    intro dd0 pd hpd
    simp only [absDef, List.mem_map] at hpd
    obtain ⟨pd0, h0, rfl⟩ := hpd
    exact ⟨pd0, h0, rfl⟩
  have get_param : ∀ (dd0 : program.Def) i pd, (absDef P dd0).params[i]? = some pd →
      ∃ (iu : Usize) (pd0 : program.ParamDecl), iu.val = i ∧ dd0.params.val[i]? = some pd0 ∧ pd = absParam P pd0 := by
    intro dd0 i pd hp
    simp only [absDef, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨pd0, h0, rfl⟩ := hp
    have hil : i < dd0.params.val.length := (List.getElem?_eq_some_iff.1 h0).1
    obtain ⟨iu, hiu⟩ := exists_usize i (by have := dd0.params.property; omega)
    exact ⟨iu, pd0, hiu, h0, rfl⟩
  have get_result : ∀ (dd0 : program.Def) i rd, (absDef P dd0).results[i]? = some rd →
      ∃ (iu : Usize) (rd0 : program.ResultDecl), iu.val = i ∧ dd0.results.val[i]? = some rd0 ∧ rd = absResult P rd0 := by
    intro dd0 i rd hp
    simp only [absDef, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨rd0, h0, rfl⟩ := hp
    have hil : i < dd0.results.val.length := (List.getElem?_eq_some_iff.1 h0).1
    obtain ⟨iu, hiu⟩ := exists_usize i (by have := dd0.results.property; omega)
    exact ⟨iu, rd0, hiu, h0, rfl⟩
  have term_typed : ∀ (a : Usize) (d : Option Usize) (ty : Option program.Ty) (dn : Nat),
      MemberOK scopes c.syns.val a d ty → (∀ o, d = some o → dn = o.val) → ∀ t,
      (∀ t0, ty = some t0 → t = absTy t0) → (ty = none → Sem c.syns.val[a.val]! t) →
      LemmaCore.Typed (absProgram P) pr (typingOf inst) ⟨dn, []⟩ (absTerm P a) t := by
    intro a d ty dn hm hd t ht hnone
    have ha : a.val < P.terms.val.length := by have := hm.1; omega
    refine typed a ha _ ha _ (ctxT_root scopes c.syns.val lists a d ty hm dn hd) t ?_
    cases hty : ty with
    | none => exact hnone hty
    | some t0 => rw [ht t0 hty]; exact hm.2.2.2 t0 hty
  refine ⟨fun root hroot => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- params
      intro d dd pd hd hpd
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨pd0, hpd0, rfl⟩ := mem_param dd0 pd hpd
      obtain ⟨-, hkind, -, -, -⟩ := hM.params du dd0 hdd0 pd0 hpd0
      constructor
      · intro rd hrd
        unfold KindOK at hkind
        simp only [absParam] at hrd ⊢
        rcases hkk : pd0.kind with _ | _ | rd0
        · rw [hkk] at hrd; cases hrd
        · rw [hkk] at hrd; cases hrd
        · rw [hkk] at hrd hkind
          simp only [absKind, LemmaCore.ParamKind.rows.injEq] at hrd
          subst hrd
          obtain ⟨hrdl, hl1, ds, hb, hds⟩ := hkind
          refine ⟨?_, ?_⟩
          · simp [absTy, hl1, hb, absBase, ids, hds, wrap]
          · simp [absProgram, hrdl]
      · intro hlist
        unfold KindOK at hkind
        simp only [absParam] at hlist ⊢
        rcases hkk : pd0.kind with _ | _ | rd0
        · rw [hkk] at hlist; cases hlist
        · rw [hkk] at hkind
          obtain ⟨k, hk⟩ : ∃ k, pd0.ty.lists.val = k + 1 := ⟨pd0.ty.lists.val - 1, by omega⟩
          exact ⟨wrap k (absBase pd0.ty.base), by simp [absTy, hk, wrap]⟩
        · rw [hkk] at hlist; cases hlist
      · intro F sz hty
        obtain ⟨-, -, -, -, hor⟩ := hM.params du dd0 hdd0 pd0 hpd0
        obtain ⟨f, hm, hfv⟩ := measOfP_of_abs (show absTy pd0.ty = .measure F sz from hty.resolve_right (absTy_not_mrange pd0.ty F sz))
        unfold OriginOK at hor
        rw [elemMeasP_of_meas hm] at hor
        obtain ⟨fam, hfam, horig, hnone⟩ := hor
        refine ⟨absFamily P fam, by rw [← hfv]; exact abs_family_get P hfam, fun t ht => ?_, fun ho => ?_⟩
        · simp only [absParam, Option.map_eq_some_iff] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          obtain ⟨v, hv, hmo⟩ := horig a ha
          exact term_typed a (some du) (some ⟨0#usize, .Inst v⟩) du.val hmo (fun o h => by cases h; rfl) _
            (fun t0 h => by cases h; exact (absTy_inst v fam.owner hv).symm) (fun h => by cases h)
        · simp only [absParam, Option.map_eq_none_iff] at ho
          rcases hnone ho with h | h
          · exact Or.inl (by rw [absFamily_static]; exact h)
          · exact Or.inr (by simp [absFamily, h])
    · -- families: owned by a definition; literal scales are numbers, scale terms numbers of the owner
      intro F fam h
      simp only [absProgram, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨fam0, hfam0, rfl⟩ := h
      obtain ⟨hown, hsc⟩ := hFm F fam0 hfam0
      refine ⟨by simp [absProgram, absFamily, hown], fun u sc hu => ?_, fun u t hu => ?_⟩
      · have := hsc u _ (absFamily_lit P fam0 u sc hu)
        exact hk.fits sc .Number this
      · obtain ⟨a, ha, rfl⟩ := absFamily_term P fam0 u t hu
        have hmo := hsc u _ ha
        exact term_typed a (some fam0.owner) (some numberTy) fam0.owner.val hmo (fun o h => by cases h; rfl) _
          (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- defaults
      intro d dd pd t hd hpd ht
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨pd0, hpd0, rfl⟩ := mem_param dd0 pd hpd
      obtain ⟨-, -, hdef, -, -⟩ := hM.params du dd0 hdd0 pd0 hpd0
      simp only [absParam, Option.map_eq_some_iff] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact term_typed a (some du) (some pd0.ty) du.val (hdef a ha) (fun o h => by cases h; rfl) _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- bounds
      intro d dd pd t hd hpd ht
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨pd0, hpd0, rfl⟩ := mem_param dd0 pd hpd
      obtain ⟨-, -, -, hpr, -⟩ := hM.params du dd0 hdd0 pd0 hpd0
      simp only [absParam, List.map_map, List.mem_flatten, List.mem_map] at ht
      obtain ⟨l, ⟨pr0, hpr0, rfl⟩, htl⟩ := ht
      simp only [Function.comp, predBounds_abs, List.mem_map] at htl
      obtain ⟨a, ha, rfl⟩ := htl
      exact ⟨_, term_typed a (some du) none du.val (hpr pr0 hpr0 a ha) (fun o h => by cases h; rfl) _
        (fun t0 h => by cases h) (fun _ => sem_pick _)⟩
    · -- results
      intro d dd r hd hr'
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      simp only [absDef, List.mem_map] at hr'
      obtain ⟨rd0, hrd0, rfl⟩ := hr'
      obtain ⟨-, hm⟩ := hM.results du dd0 hdd0 rd0 hrd0
      exact term_typed _ (some du) (some rd0.ty) du.val hm (fun o h => by cases h; rfl) _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- providers
      intro d dd g t ty hd hgt hty
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      simp only [absDef, List.mem_map, Prod.mk.injEq] at hgt
      obtain ⟨pv, hpv, rfl, rfl⟩ := hgt
      obtain ⟨ig, hig, hm⟩ := hM.providers du dd0 hdd0 pv hpv
      rw [abs_implTy_get P hig] at hty
      cases hty
      exact term_typed _ (some du) (some ig.ty) du.val hm (fun o h => by cases h; rfl) _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- now
      intro ty hmem
      simp only [absProgram, List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨ig, hig, hroot, rfl⟩ := hmem
      have := hM.implicits ig hig
      rcases hr0 : ig.root with _ | _ | a
      · rw [hr0] at this; exact this
      · rw [hr0] at hroot; cases hroot
      · rw [hr0] at hroot; cases hroot
    · -- effective
      intro ty hmem
      simp only [absProgram, List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨ig, hig, hroot, rfl⟩ := hmem
      have := hM.implicits ig hig
      rcases hr0 : ig.root with _ | _ | a
      · rw [hr0] at hroot; cases hroot
      · rw [hr0] at this; exact this
      · rw [hr0] at hroot; cases hroot
    · -- globals
      intro t ty hmem
      simp only [absProgram, List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨ig, hig, hroot, rfl⟩ := hmem
      have := hM.implicits ig hig
      rcases hr0 : ig.root with _ | _ | a
      · rw [hr0] at hroot; cases hroot
      · rw [hr0] at hroot; cases hroot
      · rw [hr0] at this hroot
        simp only [absRoot, LemmaCore.RootBinding.global.injEq] at hroot
        subst hroot
        exact term_typed a none (some ig.ty) root this (fun o h => by cases h) _
          (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- root
      simp [absProgram, hroot]
  · intro L
    have ranked := ranked_terms inst P hn lists scopes c.syns.val F B c.ranks c.aheights.val c.heights.val hK
      (cfgOf P c L) rfl rfl
    have term_ranked : ∀ (a : Usize) (d : Option Usize) (ty : Option program.Ty) (c' : Option Usize) (ρ α : Nat),
        MemberOK scopes c.syns.val a d ty → CtxValid P F.passes.val c' → (cReach F c')[a.val]! = true →
        ((cN B.needs.val B.pass_needs.val c')[a.val]!).val ≤ ρ → (c.aheights.val[a.val]!).val ≤ α → ∀ t,
        (∀ t0, ty = some t0 → t = absTy t0) → (ty = none → Sem c.syns.val[a.val]! t) →
        LemmaCore.Bnd (absProgram P) (cfgOf P c L) α (c'.map (·.val)) [] ρ (absTerm P a) t ∧
          (absTerm P a).size + 1 < (cfgOf P c L).W := by
      intro a d ty c' ρ α hm hc' hreach hρ hα t ht hnone
      have ha : a.val < P.terms.val.length := by have := hm.1; omega
      refine ⟨ranked a ha _ ha c' hc' hreach [] ρ α
        (ctxR_root P scopes c.syns.val lists B.needs.val a d ty hm) (Or.inl hρ) hα t ?_, ?_⟩
      · cases hty : ty with
        | none => exact hnone hty
        | some t0 => rw [ht t0 hty]; exact hm.2.2.2 t0 hty
      · show _ < width P + 1
        have := size_lt_width P a ha
        omega
    refine ⟨fun d => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- heights
      show htOf c.heights.val d ≤ heightBound c
      unfold htOf heightBound
      have := get_le_sum c.heights.val d
      omega
    · -- defaults
      intro d dd i pd t hd hpd ht
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
      have hmem := List.getElem_mem (List.getElem?_eq_some_iff.1 hpd0).1
      rw [(List.getElem?_eq_some_iff.1 hpd0).2] at hmem
      obtain ⟨-, -, hdef, -, -⟩ := hM.params du dd0 hdd0 pd0 hmem
      simp only [absParam, Option.map_eq_some_iff] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      have hdl : du.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd0).1
      have hdd : P.defs.val[du.val] = dd0 := (List.getElem?_eq_some_iff.1 hdd0).2
      have hmem' : pd0 ∈ P.defs.val[du.val].params.val := by rw [hdd]; exact hmem
      have hil : iu.val < P.defs.val[du.val].params.val.length := by
        rw [hdd]; exact (List.getElem?_eq_some_iff.1 hpd0).1
      have hraise := (hRa.params du hdl iu hil).1.1 a
      have hpdeq : P.defs.val[du.val].params.val[iu.val] = pd0 := by
        have h2 : P.defs.val[du.val].params.val[iu.val]? = some pd0 := by rw [hdd]; exact hpd0
        exact (List.getElem?_eq_some_iff.1 h2).2
      rw [hpdeq] at hraise
      exact term_ranked a (some du) (some pd0.ty) none (rankOf c.ranks (.param du.val iu.val))
        (htOf c.heights.val du.val) (hdef a ha) trivial ((hRe.roots.params rfl du.val hdl pd0 hmem').1 a ha)
        (by rw [rankOf_param]; exact hraise ha) ((hH.params du.val hdl pd0 hmem').1 a ha) _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- bounds
      intro d dd i pd t hd hpd ht
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
      have hmem := List.getElem_mem (List.getElem?_eq_some_iff.1 hpd0).1
      rw [(List.getElem?_eq_some_iff.1 hpd0).2] at hmem
      obtain ⟨-, -, -, hpr, -⟩ := hM.params du dd0 hdd0 pd0 hmem
      simp only [absParam, List.map_map, List.mem_flatten, List.mem_map] at ht
      obtain ⟨l, ⟨pr0, hpr0, rfl⟩, htl⟩ := ht
      simp only [Function.comp, predBounds_abs, List.mem_map] at htl
      obtain ⟨a, ha, rfl⟩ := htl
      have hdl : du.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd0).1
      have hdd : P.defs.val[du.val] = dd0 := (List.getElem?_eq_some_iff.1 hdd0).2
      have hmem' : pd0 ∈ P.defs.val[du.val].params.val := by rw [hdd]; exact hmem
      have hil : iu.val < P.defs.val[du.val].params.val.length := by
        rw [hdd]; exact (List.getElem?_eq_some_iff.1 hpd0).1
      have hraise := (hRa.params du hdl iu hil).1.2
      have hpdeq : P.defs.val[du.val].params.val[iu.val] = pd0 := by
        have h2 : P.defs.val[du.val].params.val[iu.val]? = some pd0 := by rw [hdd]; exact hpd0
        exact (List.getElem?_eq_some_iff.1 h2).2
      rw [hpdeq] at hraise
      obtain ⟨hb, hs⟩ := term_ranked a (some du) none none (rankOf c.ranks (.param du.val iu.val))
        (htOf c.heights.val du.val) (hpr pr0 hpr0 a ha) trivial
        ((hRe.roots.params rfl du.val hdl pd0 hmem').2 pr0 hpr0 a ha)
        (by rw [rankOf_param]; exact hraise pr0 hpr0 a ha) ((hH.params du.val hdl pd0 hmem').2 pr0 hpr0 a ha) _
        (fun t0 h => by cases h) (fun _ => sem_pick _)
      exact ⟨⟨_, hb⟩, hs⟩
    · -- results
      intro d dd i r hd hr'
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨iu, rd0, rfl, hrd0, rfl⟩ := get_result dd0 i r hr'
      have hmem := List.getElem_mem (List.getElem?_eq_some_iff.1 hrd0).1
      rw [(List.getElem?_eq_some_iff.1 hrd0).2] at hmem
      obtain ⟨-, hm⟩ := hM.results du dd0 hdd0 rd0 hmem
      have hdl : du.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd0).1
      have hdd : P.defs.val[du.val] = dd0 := (List.getElem?_eq_some_iff.1 hdd0).2
      have hmem' : rd0 ∈ P.defs.val[du.val].results.val := by rw [hdd]; exact hmem
      have hil : iu.val < P.defs.val[du.val].results.val.length := by
        rw [hdd]; exact (List.getElem?_eq_some_iff.1 hrd0).1
      have hraise := hRa.results du hdl iu hil
      have hrdeq : P.defs.val[du.val].results.val[iu.val] = rd0 := by
        have h2 : P.defs.val[du.val].results.val[iu.val]? = some rd0 := by rw [hdd]; exact hrd0
        exact (List.getElem?_eq_some_iff.1 h2).2
      rw [hrdeq] at hraise
      exact term_ranked _ (some du) (some rd0.ty) none (rankOf c.ranks (.result du.val iu.val))
        (htOf c.heights.val du.val) hm trivial (hRe.roots.results rfl du.val hdl rd0 hmem')
        (by rw [rankOf_result]; exact hraise) (hH.results du.val hdl rd0 hmem') _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- providers
      intro d dd g t ty hd hgt hty
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      simp only [absDef, List.mem_map, Prod.mk.injEq] at hgt
      obtain ⟨pv, hpv, rfl, rfl⟩ := hgt
      obtain ⟨ig, hig, hm⟩ := hM.providers du dd0 hdd0 pv hpv
      rw [abs_implTy_get P hig] at hty
      cases hty
      have hdl : du.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd0).1
      have hdd : P.defs.val[du.val] = dd0 := (List.getElem?_eq_some_iff.1 hdd0).2
      have hpv' : pv ∈ P.defs.val[du.val].providers.val := by rw [hdd]; exact hpv
      have hg : pv.1.val < P.implicits.val.length := (List.getElem?_eq_some_iff.1 hig).1
      have hroot : ∀ x, P.implicits.val[pv.1.val].root = .Global x → x.val < P.terms.val.length :=
        fun x hx => hpre.globals pv.1.val hg x hx
      have hpt := ptOf_abs P F.passes.val pv.1 hg hroot (hpas pv.1 hg)
      have hcv := ctxOf_valid (P := P) F.passes.val pv.1 hg
      obtain ⟨hb, hs⟩ := term_ranked pv.2 (some du) (some ig.ty) (ctxOf F.passes.val pv.1)
        (rankOf c.ranks (.implicit pv.1.val)) (htOf c.heights.val du.val) hm hcv
        ((ctx_reach_ok hK _ hcv).roots.providers du.val hdl pv hpv' rfl)
        (by rw [rankOf_implicit]; exact hRa.providers du hdl pv hpv') (hH.providers du.val hdl pv hpv') _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
      refine ⟨⟨?_, ?_⟩, hs⟩
      · rw [hpt]; exact hb
      · intro Rd hRd
        rw [passOf_abs P pv.1 hg hroot] at hRd
        obtain ⟨Rd', hRd', rfl⟩ := Option.map_eq_some_iff.1 hRd
        obtain ⟨nm, args, provides, callees, hte⟩ := hS.providers du.val hdl pv hpv' Rd'
          (by rw [hpas pv.1 hg]; exact hRd')
        have hal : pv.2.val < P.terms.val.length := (hpre.providers du.val hdl pv hpv').2
        obtain ⟨n, hn'⟩ := absTerm_eq P pv.2 hal
        rw [List.getElem?_eq_getElem hal, Option.some.injEq] at hte
        rw [hn', hte]
        exact ⟨_, _, _, rfl⟩
    · -- globals
      intro g t ty hg
      simp only [absProgram, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hg
      obtain ⟨ig, hig, hroot, rfl⟩ := hg
      have hgl : g < P.implicits.val.length := (List.getElem?_eq_some_iff.1 hig).1
      obtain ⟨gu, hgu⟩ := exists_usize g (by omega)
      subst hgu
      have hige : P.implicits.val[gu.val] = ig := (List.getElem?_eq_some_iff.1 hig).2
      have hmem : ig ∈ P.implicits.val := hige ▸ List.getElem_mem hgl
      have := hM.implicits ig hmem
      rcases hr0 : ig.root with _ | _ | a
      · rw [hr0] at hroot; cases hroot
      · rw [hr0] at hroot; cases hroot
      · rw [hr0] at this hroot
        simp only [absRoot, LemmaCore.RootBinding.global.injEq] at hroot
        subst hroot
        have hraise := hRa.globals gu hgl a (by rw [hige, hr0])
        exact term_ranked a none (some ig.ty) none (rankOf c.ranks (.implicit gu.val)) (heightBound c + 1) this
          trivial (hRe.roots.globals rfl gu.val hgl a (by rw [hige, hr0]))
          (by rw [rankOf_implicit]; exact hraise)
          (by have := get_le_sum c.aheights.val a.val; unfold heightBound; omega) _
          (fun t0 h => by cases h; rfl) (fun h => by cases h)
    · -- rows
      intro d dd i pd rd hd hpd hk'
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
      have hmem := List.getElem_mem (List.getElem?_eq_some_iff.1 hpd0).1
      rw [(List.getElem?_eq_some_iff.1 hpd0).2] at hmem
      obtain ⟨-, hkind, -, -, -⟩ := hM.params du dd0 hdd0 pd0 hmem
      unfold KindOK at hkind
      simp only [absParam] at hk' ⊢
      rcases hkk : pd0.kind with _ | _ | rd0
      · rw [hkk] at hk'; cases hk'
      · rw [hkk] at hk'; cases hk'
      · rw [hkk] at hk' hkind
        simp only [absKind, LemmaCore.ParamKind.rows.injEq] at hk'
        subst hk'
        obtain ⟨-, hl1, ds, hb, hds⟩ := hkind
        exact ⟨[rd0.val], by simp [absTy, hl1, hb, absBase, ids, hds, wrap], by simp⟩
    · -- scales: a scale term is bounded by its rank, in its owner's terms
      intro F fam u t h hu
      simp only [absProgram, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨fam0, hfam0, rfl⟩ := h
      obtain ⟨a, ha, rfl⟩ := absFamily_term P fam0 u t hu
      have hFl : F < P.families.val.length := (List.getElem?_eq_some_iff.1 hfam0).1
      have hfe : P.families.val[F] = fam0 := (List.getElem?_eq_some_iff.1 hfam0).2
      obtain ⟨Fu, hFu⟩ := exists_usize F (by have := P.families.property; omega)
      have hul : u < fam0.units.val.length := (List.getElem?_eq_some_iff.1 ha).1
      obtain ⟨uu, huu⟩ := exists_usize u (by have := fam0.units.property; omega)
      subst hFu huu
      obtain ⟨hown, hsc⟩ := hFm Fu.val fam0 hfam0
      have hmo := hsc uu.val _ ha
      have hraise := hRa.scales Fu hFl uu a (by rw [hfe]; exact ha)
      obtain ⟨hb, hs⟩ := term_ranked a (some fam0.owner) (some numberTy) none (rankOf c.ranks (.scale Fu.val uu.val))
        (htOf c.heights.val fam0.owner.val) hmo trivial
        (hRe.roots.scales rfl Fu.val hFl uu.val a (by rw [hfe]; exact ha))
        (by rw [rankOf_scale]; exact hraise)
        (by have := hH.scales Fu.val hFl uu.val a (by rw [hfe]; exact ha); rw [hfe] at this; exact this) _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
      exact ⟨⟨_, hb⟩, hs⟩
    · -- origins: bounded by the parameter's rank
      intro d dd i pd t hd hpd ho
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
      have hmem := List.getElem_mem (List.getElem?_eq_some_iff.1 hpd0).1
      rw [(List.getElem?_eq_some_iff.1 hpd0).2] at hmem
      obtain ⟨-, -, -, -, hor⟩ := hM.params du dd0 hdd0 pd0 hmem
      simp only [absParam, Option.map_eq_some_iff] at ho
      obtain ⟨a, ha, rfl⟩ := ho
      have hmo : ∃ v : alloc.vec.Vec Usize, MemberOK scopes c.syns.val a (some du) (some ⟨0#usize, .Inst v⟩) := by
        unfold OriginOK at hor
        cases hm : elemMeasP pd0.ty with
        | none => rw [hm] at hor; rw [hor] at ha; cases ha
        | some x =>
          obtain ⟨f, sz⟩ := x
          rw [hm] at hor
          obtain ⟨fam, -, horig, -⟩ := hor
          obtain ⟨v, -, hv⟩ := horig a ha
          exact ⟨v, hv⟩
      obtain ⟨v, hmo⟩ := hmo
      have hdl : du.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd0).1
      have hdd : P.defs.val[du.val] = dd0 := (List.getElem?_eq_some_iff.1 hdd0).2
      have hmem' : pd0 ∈ P.defs.val[du.val].params.val := by rw [hdd]; exact hmem
      have hil : iu.val < P.defs.val[du.val].params.val.length := by
        rw [hdd]; exact (List.getElem?_eq_some_iff.1 hpd0).1
      have hraise := (hRa.params du hdl iu hil).2.1 a
      have hpdeq : P.defs.val[du.val].params.val[iu.val] = pd0 := by
        have h2 : P.defs.val[du.val].params.val[iu.val]? = some pd0 := by rw [hdd]; exact hpd0
        exact (List.getElem?_eq_some_iff.1 h2).2
      rw [hpdeq] at hraise
      obtain ⟨hb, hs⟩ := term_ranked a (some du) (some ⟨0#usize, .Inst v⟩) none
        (rankOf c.ranks (.param du.val iu.val)) (htOf c.heights.val du.val) hmo trivial
        (hRe.roots.origins rfl du.val hdl pd0 hmem' a ha)
        (by rw [rankOf_param]; exact hraise ha) (hH.origins du.val hdl pd0 hmem' a ha) _
        (fun t0 h => by cases h; rfl) (fun h => by cases h)
      exact ⟨⟨_, hb⟩, hs⟩
    · -- measure parameters: above the scales of their family's units
      intro d dd i pd F sz fam u t hd hpd hty hfam hu
      obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
      obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
      obtain ⟨f, hm, hfv⟩ := measOfP_of_abs (show absTy pd0.ty = .measure F sz from hty.resolve_right (absTy_not_mrange pd0.ty F sz))
      subst hfv
      simp only [absProgram, List.getElem?_map, Option.map_eq_some_iff] at hfam
      obtain ⟨fam0, hfam0, rfl⟩ := hfam
      obtain ⟨a, ha, -⟩ := absFamily_term P fam0 u t hu
      have hul : u < fam0.units.val.length := (List.getElem?_eq_some_iff.1 ha).1
      obtain ⟨uu, huu⟩ := exists_usize u (by have := fam0.units.property; omega)
      subst huu
      have hdl : du.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd0).1
      have hdd : P.defs.val[du.val] = dd0 := (List.getElem?_eq_some_iff.1 hdd0).2
      have hil : iu.val < P.defs.val[du.val].params.val.length := by
        rw [hdd]; exact (List.getElem?_eq_some_iff.1 hpd0).1
      have hpdeq : P.defs.val[du.val].params.val[iu.val] = pd0 := by
        have h2 : P.defs.val[du.val].params.val[iu.val]? = some pd0 := by rw [hdd]; exact hpd0
        exact (List.getElem?_eq_some_iff.1 h2).2
      have hraise := (hRa.params du hdl iu hil).2.2 f sz (by rw [hpdeq]; exact hm) uu a fam0 hfam0 ha
      show rankOf c.ranks (.scale f.val uu.val) < rankOf c.ranks (.param du.val iu.val)
      rw [rankOf_scale, rankOf_param]
      exact hraise

end LemmaVerified
