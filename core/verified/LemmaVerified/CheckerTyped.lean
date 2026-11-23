import LemmaVerified.CheckerSem

/-!
# Proof 2: every accepted term is typed (`LemmaCore.Typed`)
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- `check.fallback_unit` is the model's fallback unit of the family
(`LemmaCore.Family.fallback`). -/
theorem fallbackL_abs (inst : program.Scalar S) (hlw : LawfulScalar inst)
    (pr : LemmaCore.Prim S program.ScalarKind) (hone : OneOK inst pr) (P : program.Program S)
    (fam : program.Family S) (u : Usize) (h : FallbackL inst fam.units.val u) :
    u.val = (absFamily P fam).fallback pr := by
  have key1 : ∀ r, FirstBy (OneAt inst fam.units.val) fam.units.val.length r →
      (absFamily P fam).units.findIdx? (LemmaCore.Scale.isOne pr) = r.map (·.val) := by
    intro r hr
    simp only [absFamily, List.findIdx?_map]
    refine findIdx_firstBy _ _ _ (fun k hk => ?_) r hr
    simp only [Function.comp, OneAt, List.getElem?_eq_getElem hk, Option.some.injEq, exists_eq_left']
    cases hs : fam.units.val[k] with
    | Lit s =>
      obtain ⟨b, hb⟩ := hlw.is_one s
      have hbe := hone s b hb
      simp only [check.is_one_scale, absScale]
      rw [hb, ← hbe]
      simp
    | Term t => simp [check.is_one_scale, absScale, LemmaCore.Scale.isOne]
  have key2 : ∀ r, FirstBy (LitAt fam.units.val) fam.units.val.length r →
      (absFamily P fam).units.findIdx? LemmaCore.Scale.isLit = r.map (·.val) := by
    intro r hr
    simp only [absFamily, List.findIdx?_map]
    refine findIdx_firstBy _ _ _ (fun k hk => ?_) r hr
    simp only [Function.comp, LitAt, List.getElem?_eq_getElem hk, Option.some.injEq, exists_eq_left']
    cases fam.units.val[k] <;> simp [isTermL, absScale, LemmaCore.Scale.isLit]
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · simp only [LemmaCore.Family.fallback, key1 _ h, Option.map_some]
  · simp only [LemmaCore.Family.fallback, key1 _ h1, key2 _ h2, Option.map_none, Option.map_some]
  · simp only [LemmaCore.Family.fallback, key1 _ h1, key2 _ h2, Option.map_none]
    exact h3

/-- The zero of an accepted sum is the model's zero literal (`LemmaCore.ZeroLit`). -/
theorem zeroLit_abs (inst : program.Scalar S) (hlw : LawfulScalar inst)
    (pr : LemmaCore.Prim S program.ScalarKind) (hone : OneOK inst pr) (P : program.Program S)
    {f zc : Usize} (hz : ZeroIn inst P f zc) {n : Nat} (hn : zc.val < n) :
    LemmaCore.ZeroLit (absProgram P) pr f.val (absT P n zc) := by
  obtain ⟨fam, u, m, own, w, hfam, hu, ht⟩ := hz
  obtain ⟨u', hu', hfb⟩ := fallback_unit_spec inst hlw fam
  rw [hu] at hu'
  simp only [ok.injEq] at hu'
  subst hu'
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hb : zc.val < P.terms.val.length := (List.getElem?_eq_some_iff.1 ht).1
  rw [absT_succ P n' zc hb]
  rw [List.getElem?_eq_getElem hb, Option.some.injEq] at ht
  rw [ht]
  refine ⟨m, absOwn own, w.map (absT P n'), absFamily P fam, ?_, abs_family_get P hfam⟩
  simp only [absNode]
  rw [← fallbackL_abs inst hlw pr hone P fam u hfb]

theorem typed_terms (inst : program.Scalar S) (pr : LemmaCore.Prim S program.ScalarKind)
    (hfits : ∀ s k, inst.kind s = ok k → pr.fits s k = true)
    (hlw : LawfulScalar inst) (hone : OneOK inst pr)
    (P : program.Program S) (hn : P.names.val.Nodup)
    (lists : List (Option Usize)) (scopes : List check.Scope) (syns : List check.Syn)
    (hll : lists.length = P.binders.val.length)
    (hT : TermsOK inst P lists scopes syns) (hM : MembersOK P scopes syns) :
    ∀ (i : Usize), i.val < P.terms.val.length → ∀ m, i.val < m →
      ∀ Γ, CtxT scopes syns lists Γ i.val → ∀ ty, Sem syns[i.val]! ty →
        LemmaCore.Typed (absProgram P) pr (typingOf inst) Γ (absT P m i) ty := by
  intro i
  obtain ⟨t, ht⟩ : ∃ t, i.val = t := ⟨_, rfl⟩
  induction t using Nat.strong_induction_on generalizing i with
  | _ t ih =>
  intro hi m hm Γ hΓ ty hty
  subst ht
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [absT_succ P m' i hi]
  obtain ⟨hso, htl⟩ := hT.2.2 i.val hi
  generalize hterm : P.terms.val[i.val] = term at hso htl
  have child : ∀ (c : Usize) ty', (c, none) ∈ kidsOf term → Sem (syns.take i.val)[c.val]! ty' →
      LemmaCore.Typed (absProgram P) pr (typingOf inst) Γ (absT P m' c) ty' := by
    intro c ty' hk hs
    have hc := hso.lt (c, none) hk
    simp only at hc
    rw [take_get! _ _ _ hc] at hs
    exact ih c.val hc c rfl (by omega) m' (by omega) Γ (ctxT_child hso hΓ (c, none) hk rfl) ty' hs
  have body : ∀ (c b : Usize) ty', (c, some b) ∈ kidsOf term → Sem (syns.take i.val)[c.val]! ty' →
      LemmaCore.Typed (absProgram P) pr (typingOf inst) (Γ.push b.val (bty syns lists b.val)) (absT P m' c) ty' := by
    intro c b ty' hk hs
    have hc := hso.lt (c, some b) hk
    simp only at hc
    rw [take_get! _ _ _ hc] at hs
    exact ih c.val hc c rfl (by omega) m' (by omega) _ (ctxT_body hso hΓ (c, some b) hk b rfl) ty' hs
  have listop : ∀ (l b : Usize) (te : program.Ty), (l, none) ∈ kidsOf term → ListOp (syns.take i.val) lists l b te →
      LemmaCore.Typed (absProgram P) pr (typingOf inst) Γ (absT P m' l) (.list (absTy te)) ∧
      ((absProgram P).binders[b.val]?).isSome = true ∧ bty syns lists b.val = absTy te := by
    intro l b te hk hop
    have hl := hso.lt (l, none) hk
    simp only at hl
    exact ⟨child l _ hk hop.2.2.2, abs_binders P b.val (by rw [← hll]; exact hop.1), bty_listOp hop hl⟩
  cases term with
  | Lit l =>
    cases l with
    | Bool b => rw [htl ty hty]; exact .litBool b
    | Scalar s =>
      obtain ⟨k, hk, hk2⟩ := htl
      rw [hk2 ty hty]
      exact .litScalar (hfits s k hk)
  | Veto msg => exact .veto msg
  | Param d j =>
    obtain ⟨pd, hpd, hpt⟩ := htl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_split hpd
    rw [hpt ty hty]
    exact .param (hΓ.1 d (hso.base_owner d rfl)).symm (abs_def_get P hdd) (abs_param_get P hpd')
  | Result d j =>
    obtain ⟨rd, hrd, hrt⟩ := htl
    obtain ⟨dd, hdd, hrd'⟩ := resultDecl_split hrd
    rw [hrt ty hty]
    exact .result (hΓ.1 d (hso.base_owner d rfl)).symm (abs_def_get P hdd) (abs_result_get P hrd')
  | Rows d j =>
    obtain ⟨pd, rd, hpd, hk, hpt⟩ := htl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_split hpd
    rw [hpt ty hty]
    exact .rows (rd := rd.val) (hΓ.1 d (hso.base_owner d rfl)).symm (abs_def_get P hdd) (abs_param_get P hpd')
      (by simp [absParam, hk, absKind])
  | Bound b =>
    obtain ⟨l, te, hb, hlb, hlt, hbt, hte⟩ := htl
    rw [hte ty hty]
    refine .bound ?_
    rw [hΓ.2 b (hso.base_free b rfl)]
    simp only [bty, hlb]
    rw [take_get! _ _ _ hlt] at hbt
    rw [hbt]
    rfl
  | Implicit g =>
    obtain ⟨ig, hig, hgt⟩ := htl
    rw [hgt ty hty]
    exact .implicit (abs_implTy_get P hig)
  | Project r fl =>
    obtain ⟨hfl, ds, fty, hds, hne, hfields, hft⟩ := htl
    rw [hft ty hty]
    have hk : (r, none) ∈ kidsOf (program.Term.Project r fl : program.Term S) := by simp [kidsOf]
    refine .project (ds := ids ds) (child r _ hk (inst_defs_sem hds)) (by simpa [ids] using hne) ?_ ?_
    · intro d hd dd' hdd'
      obtain ⟨x, hx, rfl⟩ := mem_ids hd
      obtain ⟨dd, fld, fty', h1, h2, h3, h4, h5⟩ := hfields x hx
      rw [abs_def_get P h1] at hdd'
      cases hdd'
      rw [fieldTerm_abs P hn dd (names_in P scopes syns hM x dd h1) fl hfl fld h3]
      rfl
    · intro d hd dd' ft hdd' hft'
      obtain ⟨x, hx, rfl⟩ := mem_ids hd
      obtain ⟨dd, fld, fty', h1, h2, h3, h4, h5⟩ := hfields x hx
      rw [abs_def_get P h1] at hdd'
      cases hdd'
      rw [fieldTerm_abs P hn dd (names_in P scopes syns hM x dd h1) fl hfl fld h3] at hft'
      cases hft'
      cases fld with
      | Param j =>
        simp only [fieldTyOf, Option.map_eq_some_iff] at h4
        obtain ⟨pd, hpd, rfl⟩ := h4
        rw [← h5]
        exact .param rfl (abs_def_get P h1) (abs_param_get P hpd)
      | Result j =>
        simp only [fieldTyOf, Option.map_eq_some_iff] at h4
        obtain ⟨rd, hrd, rfl⟩ := h4
        rw [← h5]
        exact .result rfl (abs_def_get P h1) (abs_result_get P hrd)
  | Apply d nm args provides callees =>
    obtain ⟨dd, hdd, hargs, hprov, hty', hcal⟩ := htl
    obtain ⟨es, rfl, hd⟩ := hty' ty hty
    refine .apply (abs_def_get P hdd) hd ?_ ?_ ?_
    · intro p hp pd hpd hnc
      rcases List.mem_append.1 hp with hp | hp
      · simp only [List.mem_map] at hp
        obtain ⟨a, ha, rfl⟩ := hp
        obtain ⟨pd0, hpd0, hs⟩ := hargs a ha
        rw [abs_param_get P hpd0] at hpd
        cases hpd
        exact child a.2 _ (by simp [kidsOf]; exact Or.inl ⟨a.1, ha⟩) hs
      · simp only [List.mem_map] at hp
        obtain ⟨c, _, rfl⟩ := hp
        exact (hnc (.lit _ _ _ _)).elim
    · intro p hp pd hpd hc
      rcases List.mem_append.1 hp with hp | hp
      · simp only [List.mem_map] at hp
        obtain ⟨a, _, rfl⟩ := hp
        exact (absT_not_callee P _ _ hc).elim
      · simp only [List.mem_map] at hp
        obtain ⟨c, hcm, rfl⟩ := hp
        obtain ⟨fam, pd0, sz, ⟨hfam, hu⟩, hk, ho, hpd0, hpt⟩ := hcal c hcm
        simp only [absCallee] at hpd
        rw [abs_param_get P hpd0] at hpd
        cases hpd
        exact Or.inl ⟨c.n, c.family.val, c.unit.val, none, absFamily P fam, sz, rfl, abs_family_get P hfam,
          by rw [← ho]; rfl, by rw [absFamily_units_len]; exact hu, hfits _ _ hk, hpt⟩
    · intro p hp ty' hty''
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨ig, hig, hs⟩ := hprov a ha
      rw [abs_implTy_get P hig] at hty''
      cases hty''
      exact child a.2 _ (by simp [kidsOf]; exact Or.inr ⟨a.1, ha⟩) hs
  | Select key cands =>
    obtain ⟨⟨k, hk⟩, hc⟩ := htl
    refine .select (k := k) (child key _ (by simp [kidsOf]) hk) ?_
    intro c hcm
    simp only [List.mem_map] at hcm
    obtain ⟨c', hc', rfl⟩ := hcm
    exact child c'.2 _ (by simp [kidsOf]; exact Or.inr ⟨c'.1, hc'⟩) (hc ty hty c' hc')
  | Op o ts =>
    rcases htl with ⟨args, rt, hlen, hsem, hop, hrt⟩ | ⟨hne, hall⟩
    · rw [hrt ty hty]
      refine .op (tys := args.val.map absTy) (by simp [hlen]) ?_ ⟨o, alloc.vec.Vec.deref args, rt, rfl, by simp, hop, rfl⟩
      refine zip_typed (fun k h1 h2 => ?_)
      simp only [List.getElem_map]
      exact child _ _ (by simp [kidsOf]) (hsem k (by simpa using h1) (by simpa using h2))
    · refine .opVeto (by simpa using hne) (fun c hc ty' => ?_)
      simp only [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact child c' _ (by simp [kidsOf]; exact hc') (hall c' hc' ty')
  | And ts =>
    obtain ⟨hb, hbt⟩ := htl
    rw [hbt ty hty]
    refine .and (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact child c' _ (by simp [kidsOf]; exact hc') (hb c' hc')
  | Or ts =>
    obtain ⟨hb, hbt⟩ := htl
    rw [hbt ty hty]
    refine .or (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact child c' _ (by simp [kidsOf]; exact hc') (hb c' hc')
  | Choose d bs =>
    obtain ⟨hcond, hbr⟩ := htl
    obtain ⟨hd, hb⟩ := hbr ty hty
    refine .choose (child d _ (by simp [kidsOf]) hd) ?_ ?_
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨b, hb', rfl⟩ := hp
      exact child b.1 _ (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩) (hcond b hb')
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨b, hb', rfl⟩ := hp
      exact child b.2 _ (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩) (hb b hb')
  | IsVeto c =>
    rw [htl ty hty]
    exact .isVeto (child c _ (by simp [kidsOf]) (sem_pick _))
  | ListLit ts =>
    obtain ⟨te, rfl, hts⟩ := htl ty hty
    refine .listLit (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact child c' _ (by simp [kidsOf]; exact hc') (hts c' hc')
  | EmptyList =>
    obtain ⟨te, rfl⟩ := htl ty hty
    exact .emptyList
  | Map l b bd =>
    obtain ⟨te, hop, hbt⟩ := htl
    obtain ⟨u, rfl, hu⟩ := hbt ty hty
    obtain ⟨hl, hbs, hbty⟩ := listop l b te (by simp [kidsOf]) hop
    refine .map hl hbs ?_
    have := body bd b u (by simp [kidsOf]) hu
    rwa [hbty] at this
  | Fold k l b bd z =>
    obtain ⟨te, hop, hfl⟩ := htl
    obtain ⟨hl, hbs, hbty⟩ := listop l b te (by simp [kidsOf]) hop
    have bd' : ∀ ty', Sem (syns.take i.val)[bd.val]! ty' →
        LemmaCore.Typed (absProgram P) pr (typingOf inst) (Γ.push b.val (absTy te)) (absT P m' bd) ty' := by
      intro ty' hs
      have := body bd b ty' (by simp [kidsOf]) hs
      rwa [hbty] at this
    cases k with
    | Count =>
      rw [hfl ty hty]
      exact .foldCount hl hbs
    | Any =>
      rw [hfl.2 ty hty]
      exact .foldAny hl hbs (bd' _ hfl.1)
    | All =>
      rw [hfl.2 ty hty]
      exact .foldAll hl hbs (bd' _ hfl.1)
    | Min =>
      obtain ⟨fty, hs, hord, hft⟩ := hfl
      rw [hft ty hty]
      exact .fold hl hbs (bd' _ hs) (ordL_ordTy inst hord)
    | Max =>
      obtain ⟨fty, hs, hord, hft⟩ := hfl
      rw [hft ty hty]
      exact .fold hl hbs (bd' _ hs) (ordL_ordTy inst hord)
    | Sum =>
      obtain ⟨fty, hs, ⟨sl, r, hsl, hop', hr⟩, ⟨zz, kd, hz, hk, hkz⟩, hft⟩ := hfl
      rw [hft ty hty]
      refine .fold hl hbs (bd' _ hs) ⟨⟨.Add, sl, r, rfl, by simp [hsl], hop', hr⟩, zz, hz, ?_⟩
      rw [hk]
      exact hfits zz kd hkz
    | Avg =>
      obtain ⟨fty, hs, ⟨sl, r, hsl, hop', hr⟩, ⟨sl2, r2, hsl2, hop2, hr2⟩, hft⟩ := hfl
      rw [hft ty hty]
      refine .fold hl hbs (bd' _ hs) ⟨⟨.Add, sl, r, rfl, by simp [hsl], hop', hr⟩,
        ⟨.Div, sl2, r2, rfl, by simp [hsl2, numberTy, absTy, wrap, absBase]; rfl, hop2, hr2⟩⟩
    | Product =>
      obtain ⟨fty, hs, ⟨sl, r, hsl, hop', hr⟩, hft⟩ := hfl
      rw [hft ty hty]
      exact .fold hl hbs (bd' _ hs) ⟨.Mul, sl, r, rfl, by simp [hsl], hop', hr⟩
  | Filter l b bd =>
    obtain ⟨te, hop, hbb, hft⟩ := htl
    obtain ⟨hl, hbs, hbty⟩ := listop l b te (by simp [kidsOf]) hop
    rw [hft ty hty]
    refine .filter hl hbs ?_
    have := body bd b _ (by simp [kidsOf]) hbb
    rwa [hbty] at this
  | «Sort» l b bd desc =>
    obtain ⟨te, hop, ⟨kty, hks, hko⟩, hft⟩ := htl
    obtain ⟨hl, hbs, hbty⟩ := listop l b te (by simp [kidsOf]) hop
    rw [hft ty hty]
    have := body bd b _ (by simp [kidsOf]) hks
    rw [hbty] at this
    exact .sort hl hbs this (ordL_ordTy inst hko)
  | Find l b bd =>
    obtain ⟨te, hop, hbb, hft⟩ := htl
    obtain ⟨hl, hbs, hbty⟩ := listop l b te (by simp [kidsOf]) hop
    rw [hft ty hty]
    refine .find hl hbs ?_
    have := body bd b _ (by simp [kidsOf]) hbb
    rwa [hbty] at this
  | First c => exact .first (child c _ (by simp [kidsOf]) (htl ty hty))
  | Last c => exact .last (child c _ (by simp [kidsOf]) (htl ty hty))
  | Top l c =>
    obtain ⟨hc, hl⟩ := htl
    obtain ⟨hls, te, rfl⟩ := hl ty hty
    exact .top (child l _ (by simp [kidsOf]) hls) (child c _ (by simp [kidsOf]) hc)
  | Append l r =>
    obtain ⟨hl, hr, te, rfl⟩ := htl ty hty
    exact .append (child l _ (by simp [kidsOf]) hl) (child r _ (by simp [kidsOf]) hr)
  | MeasLit n f u o w =>
    obtain ⟨fam, ⟨hfam, hu⟩, hk, hcase⟩ := htl
    have hu' : u.val < (absFamily P fam).units.length := by rw [absFamily_units_len]; exact hu
    rcases hcase with ⟨hll, hty'⟩ | ⟨hown, hty'⟩
    · rw [hty' ty hty]
      obtain ⟨rfl, rfl, -, hlit⟩ := looseLitB_static hll
      exact .measLitLoose (abs_family_get P hfam)
        (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hlit a ha) hu' (hfits _ _ hk)
    rw [hty' ty hty]
    cases o with
    | Static =>
      obtain ⟨rfl, hst⟩ := hown
      exact .measLitStatic (abs_family_get P hfam) (by rw [absFamily_static]; exact hst) hu' (hfits _ _ hk)
    | Frame =>
      have hown' : scopes[i.val]!.owner = some fam.owner := hso.base_owner fam.owner (by
        simp [baseOwner, frameOwnerL, famOwner, hfam])
      exact .measLitSelf (abs_family_get P hfam) (by simp [absFamily, hΓ.1 _ hown']) hu' (hfits _ _ hk)
    | Term =>
      obtain ⟨c, rfl, hc⟩ := hown
      exact .measLitTerm (abs_family_get P hfam)
        (child c _ (by simp [kidsOf, optKid]) hc)
        hu' (hfits _ _ hk)
  | Conv e f u b =>
    obtain ⟨fam, sz, ⟨hfam, hu⟩, hse, hdyn, hty'⟩ := htl
    rw [hty' ty hty]
    have hu' : u.val < (absFamily P fam).units.length := by rw [absFamily_units_len]; exact hu
    have := LemmaCore.Typed.conv (P := absProgram P) (pr := pr) (T := typingOf inst) (toNum := b)
      (child e _ (by simp [kidsOf]) hse) (abs_family_get P hfam) hu'
      (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hdyn a ha)
    cases b <;> exact this
  | Mop o ts r w =>
    obtain ⟨args, bases, rt, hlen, hsem, honef, hbv, hop, hmop⟩ := htl
    have hts : ∀ p ∈ (ts.val.map (absT P m')).zip (args.val.map absTy),
        LemmaCore.Typed (absProgram P) pr (typingOf inst) Γ p.1 p.2 := by
      refine zip_typed (fun k h1 h2 => ?_)
      simp only [List.getElem_map]
      exact child _ _ (by simp [kidsOf]) (hsem k (by simpa using h1) (by simpa using h2))
    have hlen' : (ts.val.map (absT P m')).length = (args.val.map absTy).length := by simp [hlen]
    have hbase : bases.val.map absTy = (args.val.map absTy).map (LemmaCore.baseTy (typingOf inst)) := by
      rw [hbv, List.map_map, List.map_map]
      congr 1
      funext a
      exact baseTyP_abs (typingOf inst) rfl a
    have hopT : ∀ r', absTy rt = r' → (typingOf inst).opTy (absOp o)
        ((args.val.map absTy).map (LemmaCore.baseTy (typingOf inst))) r' :=
      fun r' hr' => ⟨o, alloc.vec.Vec.deref bases, rt, rfl, by simpa using hbase, hop, hr'⟩
    cases r with
    | Plain =>
      obtain ⟨rfl, hty'⟩ := hmop
      rw [hty' ty hty]
      exact .mopPlain hlen' hts honef (hopT _ rfl)
    | Keep k =>
      obtain ⟨rfl, hrt, F, sz, hk, hty'⟩ := hmop
      rw [hty' ty hty]
      exact .mopKeep hlen' hts hk honef (hopT _ hrt)
    | Loose u =>
      obtain ⟨rfl, hrt, f, fam, hmf, ⟨⟨hfam, hu⟩, hlit⟩, hty'⟩ := hmop
      rw [hty' ty hty]
      exact .mopLoose hlen' hts hmf (abs_family_get P hfam) (by rw [absFamily_units_len]; exact hu)
        (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hlit a ha) honef (hopT _ hrt)
    | Fresh g u own =>
      obtain ⟨hrt, fam, ⟨hfam, hu⟩, hown, hty'⟩ := hmop
      rw [hty' ty hty]
      have hu' : u.val < (absFamily P fam).units.length := by rw [absFamily_units_len]; exact hu
      cases own with
      | Static =>
        obtain ⟨rfl, hst⟩ := hown
        exact .mopFresh hlen' hts (abs_family_get P hfam) hu' honef (hopT _ hrt)
          (Or.inl ⟨rfl, by rw [absFamily_static]; exact hst⟩)
      | Frame =>
        obtain rfl := hown
        have hown' : scopes[i.val]!.owner = some fam.owner := hso.base_owner fam.owner (by
          simp [baseOwner, freshOwnerL, frameOwnerL, famOwner, hfam])
        exact .mopFresh hlen' hts (abs_family_get P hfam) hu' honef (hopT _ hrt)
          (Or.inr ⟨rfl, by simp [absFamily, hΓ.1 _ hown']⟩)
      | Term =>
        obtain ⟨c, rfl, hc⟩ := hown
        exact .mopFreshTerm hlen' hts (abs_family_get P hfam) hu' honef (hopT _ hrt)
          (child c _ (by simp [kidsOf, optKid]) hc)
  | Mfold k l b bd r z =>
    obtain ⟨te, f, sz, hop, hbs, hml⟩ := htl
    obtain ⟨hl, hbsm, hbty⟩ := listop l b te (by simp [kidsOf]) hop
    have bd' : LemmaCore.Typed (absProgram P) pr (typingOf inst) (Γ.push b.val (absTy te)) (absT P m' bd)
        (.measure f.val sz) := by
      have := body bd b _ (by simp [kidsOf]) hbs
      rwa [hbty] at this
    have zero : ∀ zc sz, z = some zc → Sem (syns.take i.val)[zc.val]! (.measure f.val sz) →
        LemmaCore.Typed (absProgram P) pr (typingOf inst) Γ (absT P m' zc) (.measure f.val sz) :=
      fun zc sz hz hs => child zc _ (by simp [kidsOf, optKid, hz]) hs
    cases k with
    | Min =>
      obtain ⟨-, hsum⟩ := hml
      cases r with
      | Keep x =>
        rw [hsum ty hty]
        exact .mfoldPickKeep (Or.inl rfl) hl hbsm bd'
      | Loose u =>
        obtain ⟨⟨fam, ⟨hfam, hu⟩, hlit⟩, hty'⟩ := hsum
        rw [hty' ty hty]
        exact .mfoldPickLoose (Or.inl rfl) hl hbsm bd' (abs_family_get P hfam)
          (by rw [absFamily_units_len]; exact hu) (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hlit a ha)
      | Plain => exact hsum.elim
      | Fresh _ _ _ => exact hsum.elim
    | Max =>
      obtain ⟨-, hsum⟩ := hml
      cases r with
      | Keep x =>
        rw [hsum ty hty]
        exact .mfoldPickKeep (Or.inr rfl) hl hbsm bd'
      | Loose u =>
        obtain ⟨⟨fam, ⟨hfam, hu⟩, hlit⟩, hty'⟩ := hsum
        rw [hty' ty hty]
        exact .mfoldPickLoose (Or.inr rfl) hl hbsm bd' (abs_family_get P hfam)
          (by rw [absFamily_units_len]; exact hu) (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hlit a ha)
      | Plain => exact hsum.elim
      | Fresh _ _ _ => exact hsum.elim
    | Sum =>
      obtain ⟨⟨zc, rfl, -, hzs, hzi⟩, hsum⟩ := hml
      have hzc : zc.val < m' := by
        have := hso.lt (zc, none) (by simp [kidsOf, optKid])
        simp only at this
        omega
      have hzl := zeroLit_abs inst hlw pr hone P hzi hzc
      cases r with
      | Keep x =>
        rw [hsum ty hty]
        obtain ⟨sz, hzs', hsz⟩ := hzs
        obtain rfl := hsz rfl
        exact .mfoldSumKeep hl hbsm bd' (zero zc true rfl hzs') hzl
      | Loose u =>
        obtain ⟨⟨fam, ⟨hfam, hu⟩, hlit⟩, hty'⟩ := hsum
        rw [hty' ty hty]
        obtain ⟨sz, hzs', -⟩ := hzs
        exact .mfoldSumLoose hl hbsm bd' (zero zc sz rfl hzs') hzl (abs_family_get P hfam)
          (by rw [absFamily_units_len]; exact hu) (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hlit a ha)
      | Plain => exact hsum.elim
      | Fresh _ _ _ => exact hsum.elim
    | Avg =>
      obtain ⟨rfl, hsum⟩ := hml
      cases r with
      | Keep x =>
        rw [hsum ty hty]
        exact .mfoldAvgKeep hl hbsm bd'
      | Loose u =>
        obtain ⟨⟨fam, ⟨hfam, hu⟩, hlit⟩, hty'⟩ := hsum
        rw [hty' ty hty]
        exact .mfoldAvgLoose hl hbsm bd' (abs_family_get P hfam) (by rw [absFamily_units_len]; exact hu)
          (fun t ht => by obtain ⟨a, ha, -⟩ := absFamily_term P fam u.val t ht; exact hlit a ha)
      | Plain => exact hsum.elim
      | Fresh _ _ _ => exact hsum.elim
    | Product => exact hml.elim
    | Count => exact hml.elim
    | Any => exact hml.elim
    | All => exact hml.elim

end LemmaVerified
