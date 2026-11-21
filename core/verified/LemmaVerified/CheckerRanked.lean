import LemmaVerified.CheckerTyped

/-!
# Proof 2: every accepted term is ranked (`LemmaCore.Bnd`)
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- The rank of a member, from the ranks the checker returns. -/
def rankOf (R : check.Ranks) : LemmaCore.Member → Nat
  | .param d i => match R.params.val[d]? with
    | some v => match v.val[i]? with
      | some x => x.val
      | none => 0
    | none => 0
  | .result d i => match R.results.val[d]? with
    | some v => match v.val[i]? with
      | some x => x.val
      | none => 0
    | none => 0
  | .implicit g => match R.implicits.val[g]? with
    | some x => x.val
    | none => 0

theorem rankOf_param (R : check.Ranks) (d i : Usize) : rankOf R (.param d.val i.val) = rp R d i := rfl
theorem rankOf_result (R : check.Ranks) (d i : Usize) : rankOf R (.result d.val i.val) = rr R d i := rfl
theorem rankOf_implicit (R : check.Ranks) (g : Usize) : rankOf R (.implicit g.val) = ri R g := rfl

theorem exists_tys {α : Type} (l : List α) (R : α → LTy → Prop) (h : ∀ x ∈ l, ∃ ty, R x ty) :
    ∃ tys : α → LTy, ∀ x ∈ l, R x (tys x) := by
  classical
  refine ⟨fun x => if hx : x ∈ l then Classical.choose (h x hx) else .bool, fun x hx => ?_⟩
  simp only [hx, _root_.dite_true]
  exact Classical.choose_spec (h x hx)

theorem ranked_terms (inst : program.Scalar S) (P : program.Program S) (hn : P.names.val.Nodup)
    (lists : List (Option Usize)) (scopes : List check.Scope) (syns : List check.Syn)
    (needs : List Usize) (R : check.Ranks)
    (hT : TermsOK inst P lists scopes syns) (hM : MembersOK P scopes syns)
    (hN : NeedsOK P syns lists R needs) (hRa : RaiseOK P needs R) :
    ∀ (i : Usize), i.val < P.terms.val.length → ∀ m, i.val < m →
      ∀ Γ ρ, CtxR scopes syns lists needs Γ i.val → (needs[i.val]!).val ≤ ρ → ∀ ty, Sem syns[i.val]! ty →
        LemmaCore.Bnd (absProgram P) (rankOf R) Γ ρ (absT P m i) ty := by
  intro i
  obtain ⟨t, ht⟩ : ∃ t, i.val = t := ⟨_, rfl⟩
  induction t using Nat.strong_induction_on generalizing i with
  | _ t ih =>
  intro hi m hm Γ ρ hΓ hρ ty hty
  subst ht
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [absT_succ P m' i hi]
  obtain ⟨hso, htl⟩ := hT.2.2 i.val hi
  have hnl := hN.2 i.val hi
  generalize hterm : P.terms.val[i.val] = term at hso htl hnl
  have hlt : ∀ (k : Kid), k ∈ kidsOf term → k.1.val < i.val := fun k hk => hso.lt k hk
  have child : ∀ (c : Usize) ty' ρ', (c, none) ∈ kidsOf term → Sem (syns.take i.val)[c.val]! ty' →
      ((needs.take i.val)[c.val]!).val ≤ ρ' →
      LemmaCore.Bnd (absProgram P) (rankOf R) Γ ρ' (absT P m' c) ty' := by
    intro c ty' ρ' hk hs hr
    have hc := hso.lt (c, none) hk
    simp only at hc
    rw [take_get! _ _ _ hc] at hs hr
    exact ih c.val hc c rfl (by omega) m' (by omega) Γ ρ' (ctxR_child hso hΓ (c, none) hk rfl) hr ty' hs
  have body : ∀ (c b : Usize) ty' ρ', (c, some b) ∈ kidsOf term → Sem (syns.take i.val)[c.val]! ty' →
      ((needs.take i.val)[c.val]!).val ≤ ρ' →
      LemmaCore.Bnd (absProgram P) (rankOf R) (Γ.push b.val (bnd needs lists b.val) (bty syns lists b.val)) ρ'
        (absT P m' c) ty' := by
    intro c b ty' ρ' hk hs hr
    have hc := hso.lt (c, some b) hk
    simp only at hc
    rw [take_get! _ _ _ hc] at hs hr
    exact ih c.val hc c rfl (by omega) m' (by omega) _ ρ' (ctxR_body hso hΓ (c, some b) hk b rfl) hr ty' hs
  -- a list operator with list `l`, binder `b` and body `bd`
  have listop : ∀ (l b bd : Usize) (te : program.Ty), (l, none) ∈ kidsOf term → (bd, some b) ∈ kidsOf term →
      ListOp (syns.take i.val) lists l b te →
      ((needs.take i.val)[l.val]!).val < (needs[i.val]!).val →
      ((needs.take i.val)[bd.val]!).val ≤ (needs[i.val]!).val →
      (needs[l.val]!).val < ρ ∧
      LemmaCore.Bnd (absProgram P) (rankOf R) Γ (needs[l.val]!).val (absT P m' l) (.list (absTy te)) ∧
      ∀ ty', Sem (syns.take i.val)[bd.val]! ty' →
        LemmaCore.Bnd (absProgram P) (rankOf R) (Γ.push b.val (needs[l.val]!).val (absTy te)) ρ (absT P m' bd) ty' := by
    intro l b bd te hk hkb hop h1 h2
    have hl := hso.lt (l, none) hk
    simp only at hl
    rw [take_get! _ _ _ hl] at h1
    refine ⟨by omega, child l _ _ hk hop.2.2.2 (by rw [take_get! _ _ _ hl]), fun ty' hs => ?_⟩
    have := body bd b ty' ρ hkb hs (by omega)
    rwa [bnd_listOp hop, bty_listOp hop hl] at this
  cases term with
  | Lit l => exact .lit
  | Veto msg => exact .veto
  | Param d j =>
    obtain ⟨pd, hpd, hpt⟩ := htl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_split hpd
    rw [hpt ty hty]
    exact .param (abs_def_get P hdd) (abs_param_get P hpd') (by rw [rankOf_param]; exact Nat.lt_of_lt_of_le hnl hρ)
  | Rows d j =>
    obtain ⟨pd, rd, hpd, hk, hpt⟩ := htl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_split hpd
    rw [hpt ty hty]
    exact .rows (abs_def_get P hdd) (abs_param_get P hpd') (by rw [rankOf_param]; exact Nat.lt_of_lt_of_le hnl hρ)
  | Result d j =>
    obtain ⟨rd, hrd, hrt⟩ := htl
    obtain ⟨dd, hdd, hrd'⟩ := resultDecl_split hrd
    rw [hrt ty hty]
    exact .result (abs_def_get P hdd) (abs_result_get P hrd') (by rw [rankOf_result]; exact Nat.lt_of_lt_of_le hnl hρ)
  | Implicit g =>
    obtain ⟨ig, hig, hgt⟩ := htl
    rw [hgt ty hty]
    exact .implicit (abs_implTy_get P hig) (by rw [rankOf_implicit]; exact Nat.lt_of_lt_of_le hnl hρ)
  | Bound b =>
    obtain ⟨l, te, hb, hlb, hl, hbt, hte⟩ := htl
    rw [hte ty hty]
    have hnb := hnl l hlb
    rw [take_get! _ _ _ hl] at hnb
    refine .bound (ρb := (needs[l.val]!).val) ?_ (by omega)
    rw [hΓ b (hso.base_free b rfl)]
    simp only [bnd, bty, hlb]
    rw [take_get! _ _ _ hl] at hbt
    rw [hbt]
    rfl
  | Project r fl =>
    obtain ⟨hfl, ds, fty, hds, hne, hfields, hft⟩ := htl
    obtain ⟨hnr, hnf⟩ := hnl
    rw [hft ty hty]
    have hk : (r, none) ∈ kidsOf (program.Term.Project r fl : program.Term S) := by simp [kidsOf]
    have hr := hso.lt (r, none) hk
    simp only at hr
    refine .project (ds := ids ds) (child r _ ρ hk (inst_defs_sem hds) (by omega)) ?_
    intro d hd dd' ft hdd' hft'
    obtain ⟨x, hx, rfl⟩ := mem_ids hd
    obtain ⟨dd, fld, fty', h1, h2, h3, h4, h5⟩ := hfields x hx
    rw [abs_def_get P h1] at hdd'
    cases hdd'
    rw [fieldTerm_abs P hn dd (names_in P scopes syns hM x dd h1) fl hfl fld h3] at hft'
    cases hft'
    have hrank := hnf ds (by rwa [take_get! _ _ _ hr] at hds) x hx dd fld h1 h2
    cases fld with
    | Param j =>
      simp only [fieldTyOf, Option.map_eq_some_iff] at h4
      obtain ⟨pd, hpd, rfl⟩ := h4
      rw [← h5]
      exact .param (abs_def_get P h1) (abs_param_get P hpd) (by rw [rankOf_param]; exact Nat.lt_of_lt_of_le hrank hρ)
    | Result j =>
      simp only [fieldTyOf, Option.map_eq_some_iff] at h4
      obtain ⟨rd, hrd, rfl⟩ := h4
      rw [← h5]
      exact .result (abs_def_get P h1) (abs_result_get P hrd) (by rw [rankOf_result]; exact Nat.lt_of_lt_of_le hrank hρ)
  | Apply d nm args provides =>
    obtain ⟨dd, hdd, hargs, hprov, hty'⟩ := htl
    obtain ⟨es, rfl, hd⟩ := hty' ty hty
    obtain ⟨hra, hrp⟩ := hRa.applies i.val hi d nm args provides hterm
    refine .apply hd ?_ ?_
    · intro p hp dd' pd hdd' hpd
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨pd0, hpd0, hs⟩ := hargs a ha
      rw [abs_def_get P hdd] at hdd'
      cases hdd'
      rw [abs_param_get P hpd0] at hpd
      cases hpd
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply d nm args provides : program.Term S) := by
        simp [kidsOf]; exact Or.inl ⟨a.1, ha⟩
      have hc := hso.lt _ hk
      simp only at hc
      exact child a.2 _ _ hk hs (by rw [take_get! _ _ _ hc, rankOf_param]; exact hra a ha)
    · intro p hp ty' hty''
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨ig, hig, hs⟩ := hprov a ha
      rw [abs_implTy_get P hig] at hty''
      cases hty''
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply d nm args provides : program.Term S) := by
        simp [kidsOf]; exact Or.inr ⟨a.1, ha⟩
      have hc := hso.lt _ hk
      simp only at hc
      exact child a.2 _ _ hk hs (by rw [take_get! _ _ _ hc, rankOf_implicit]; exact hrp a ha)
  | Select key cands =>
    obtain ⟨⟨k, hk⟩, hc⟩ := htl
    obtain ⟨hnk, hnc⟩ := hnl
    refine .select (child key _ ρ (by simp [kidsOf]) hk (by omega)) ?_
    intro c hcm
    simp only [List.mem_map] at hcm
    obtain ⟨c', hc', rfl⟩ := hcm
    exact child c'.2 _ ρ (by simp [kidsOf]; exact Or.inr ⟨c'.1, hc'⟩) (hc ty hty c' hc') (by
      have := hnc c' hc'; omega)
  | Op o ts =>
    obtain ⟨args, rt, hlen, hsem, hop, hrt⟩ := htl
    obtain ⟨tys, htys⟩ := exists_tys (ts.val.map (absT P m'))
      (fun x ty' => LemmaCore.Bnd (absProgram P) (rankOf R) Γ ρ x ty') (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        exact ⟨_, child c _ ρ (by simp [kidsOf]; exact hc) (sem_pick _) (by have := hnl c hc; omega)⟩)
    exact .op (tys := tys) htys
  | And ts =>
    obtain ⟨hb, hbt⟩ := htl
    rw [hbt ty hty]
    refine .and (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact child c' _ ρ (by simp [kidsOf]; exact hc') (hb c' hc') (by have := hnl c' hc'; omega)
  | Or ts =>
    obtain ⟨hb, hbt⟩ := htl
    rw [hbt ty hty]
    refine .or (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact child c' _ ρ (by simp [kidsOf]; exact hc') (hb c' hc') (by have := hnl c' hc'; omega)
  | Choose d bs =>
    obtain ⟨hcond, hbr⟩ := htl
    obtain ⟨hd, hb⟩ := hbr ty hty
    obtain ⟨hnd, hnb⟩ := hnl
    refine .choose (tys := fun _ => .bool) (child d _ ρ (by simp [kidsOf]) hd (by omega)) ?_ ?_
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨b, hb', rfl⟩ := hp
      exact child b.1 _ ρ (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩) (hcond b hb')
        (by have := (hnb b hb').1; omega)
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨b, hb', rfl⟩ := hp
      exact child b.2 _ ρ (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩) (hb b hb')
        (by have := (hnb b hb').2; omega)
  | IsVeto c => exact .isVeto (child c _ ρ (by simp [kidsOf]) (sem_pick _) (Nat.le_trans hnl hρ))
  | ListLit ts =>
    obtain ⟨te, rfl, hts⟩ := htl ty hty
    refine .listLit (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact child c' _ ρ (by simp [kidsOf]; exact hc') (hts c' hc') (by have := hnl c' hc'; omega)
  | EmptyList => exact .emptyList
  | Map l b bd =>
    obtain ⟨te, hop, hbt⟩ := htl
    obtain ⟨u, rfl, hu⟩ := hbt ty hty
    obtain ⟨h1, h2⟩ := hnl
    obtain ⟨hlρ, hl, hbd⟩ := listop l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    exact .map hlρ hl (hbd u hu)
  | Fold k l b bd z =>
    obtain ⟨te, hop, hfl⟩ := htl
    obtain ⟨h1, h2⟩ := hnl
    obtain ⟨hlρ, hl, hbd⟩ := listop l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    cases k with
    | Count => exact .foldCount hlρ hl (hbd _ (sem_pick _))
    | Any => rw [hfl.2 ty hty]; exact .fold hlρ hl (hbd _ hfl.1)
    | All => rw [hfl.2 ty hty]; exact .fold hlρ hl (hbd _ hfl.1)
    | Min => exact .fold hlρ hl (hbd _ (hfl ty hty))
    | Max => exact .fold hlρ hl (hbd _ (hfl ty hty))
    | Sum =>
      obtain ⟨fty, hs, -, -, hft⟩ := hfl
      rw [hft ty hty]
      exact .fold hlρ hl (hbd _ hs)
    | Avg =>
      obtain ⟨fty, hs, -, -, hft⟩ := hfl
      rw [hft ty hty]
      exact .fold hlρ hl (hbd _ hs)
    | Product =>
      obtain ⟨fty, hs, -, hft⟩ := hfl
      rw [hft ty hty]
      exact .fold hlρ hl (hbd _ hs)
  | Filter l b bd =>
    obtain ⟨te, hop, hbb, hft⟩ := htl
    obtain ⟨h1, h2⟩ := hnl
    obtain ⟨hlρ, hl, hbd⟩ := listop l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    rw [hft ty hty]
    exact .filter hlρ hl (hbd _ hbb)
  | «Sort» l b bd desc =>
    obtain ⟨te, hop, hft⟩ := htl
    obtain ⟨h1, h2⟩ := hnl
    obtain ⟨hlρ, hl, hbd⟩ := listop l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    rw [hft ty hty]
    exact .sort hlρ hl (hbd _ (sem_pick _))
  | Find l b bd =>
    obtain ⟨te, hop, hbb, hft⟩ := htl
    obtain ⟨h1, h2⟩ := hnl
    obtain ⟨hlρ, hl, hbd⟩ := listop l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    rw [hft ty hty]
    exact .find hlρ hl (hbd _ hbb)
  | First c => exact .first (child c _ ρ (by simp [kidsOf]) (htl ty hty) (Nat.le_trans hnl hρ))
  | Last c => exact .last (child c _ ρ (by simp [kidsOf]) (htl ty hty) (Nat.le_trans hnl hρ))
  | Top l c =>
    obtain ⟨hc, hl⟩ := htl
    obtain ⟨hls, te, rfl⟩ := hl ty hty
    obtain ⟨h1, h2⟩ := hnl
    exact .top (child l _ ρ (by simp [kidsOf]) hls (by omega)) (child c _ ρ (by simp [kidsOf]) hc (by omega))
  | Append l r =>
    obtain ⟨hl, hr, te, rfl⟩ := htl ty hty
    obtain ⟨h1, h2⟩ := hnl
    exact .append (child l _ ρ (by simp [kidsOf]) hl (by omega)) (child r _ ρ (by simp [kidsOf]) hr (by omega))

end LemmaVerified
