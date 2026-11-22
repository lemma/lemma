import LemmaVerified.CheckerTyped

/-!
# Proof 2: every accepted term is ranked (`LemmaCore.Bnd`)

A term evaluated in a context (`cReach`: the strict one, or that of a pass-through
global) has every bound at least the one it needs in that context, or at least its
strict one: the list of a list operator is bounded by its strict bound, so its binder
has the same bound wherever it is read.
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
  | .scale f u => match R.scales.val[f]? with
    | some v => match v.val[u]? with
      | some x => x.val
      | none => 0
    | none => 0

theorem rankOf_scale (R : check.Ranks) (f u : Usize) : rankOf R (.scale f.val u.val) = rs R f u := rfl

theorem rankOf_param (R : check.Ranks) (d i : Usize) : rankOf R (.param d.val i.val) = rp R d i := rfl
theorem rankOf_result (R : check.Ranks) (d i : Usize) : rankOf R (.result d.val i.val) = rr R d i := rfl
theorem rankOf_implicit (R : check.Ranks) (g : Usize) : rankOf R (.implicit g.val) = ri R g := rfl

/-- The height of a definition, from the heights the checker returns. -/
def htOf (hs : List Usize) (d : Nat) : Nat := (hs[d]!).val

theorem exists_tys {α : Type} (l : List α) (R : α → LTy → Prop) (h : ∀ x ∈ l, ∃ ty, R x ty) :
    ∃ tys : α → LTy, ∀ x ∈ l, R x (tys x) := by
  classical
  refine ⟨fun x => if hx : x ∈ l then Classical.choose (h x hx) else .bool, fun x hx => ?_⟩
  simp only [hx, _root_.dite_true]
  exact Classical.choose_spec (h x hx)

/-! ## Pass-through globals in the model -/

theorem absTerm_eq (P : program.Program S) (a : Usize) (ha : a.val < P.terms.val.length) :
    ∃ n, absTerm P a = absNode P (absT P n) P.terms.val[a.val] := by
  obtain ⟨n, hn⟩ : ∃ n, P.terms.val.length = n + 1 := ⟨P.terms.val.length - 1, by omega⟩
  refine ⟨n, ?_⟩
  unfold absTerm
  rw [hn, absT_succ P n a ha]

theorem passOf_abs (P : program.Program S) (g : Usize) (hg : g.val < P.implicits.val.length)
    (ha : ∀ a, P.implicits.val[g.val].root = .Global a → a.val < P.terms.val.length) :
    LemmaCore.passOf (absProgram P) g.val = (passC P g).map (·.val) := by
  unfold LemmaCore.passOf passC
  simp only [absProgram, List.getElem?_map, List.getElem?_eq_getElem hg, Option.map_some]
  generalize hig : P.implicits.val[g.val] = ig at ha
  rcases ig with ⟨root, ty⟩
  cases root with
  | Now => simp [absRoot]
  | Effective => simp [absRoot]
  | Global a =>
    have hal := ha a rfl
    obtain ⟨n, hn⟩ := absTerm_eq P a hal
    simp only [absRoot, hn, List.getElem?_eq_getElem hal]
    generalize P.terms.val[a.val] = tm
    cases tm
    case Apply d nm args provides callees =>
      simp only [absNode]
      rcases hargs : args.val with _ | ⟨x, xs⟩
      · rcases hcal : callees.val with _ | ⟨z, zs⟩
        swap
        · simp
        rcases hprov : provides.val with _ | ⟨y, ys⟩
        · simp only [List.map_nil, true_and, List.nil_append]
          rcases ty with ⟨lists, base⟩
          by_cases hl : lists.val = 0
          · have hl' : lists = 0#usize := (usize_eq_iff _ _).2 hl
            subst hl'
            cases base with
            | Bool => simp [absTy, wrap, absBase]
            | Scalar k => simp [absTy, wrap, absBase]
            | Measure f sz => simp [absTy, wrap, absBase]
            | Inst ds =>
              simp only [absTy, absBase, ids]
              have hw : wrap (0#usize).val (LemmaCore.Ty.inst (ds.val.map (·.val))) =
                  LemmaCore.Ty.inst (ds.val.map (·.val)) := rfl
              rw [hw]
              rcases hds : ds.val with _ | ⟨e, es⟩
              · simp
              · rcases es with _ | ⟨e2, es2⟩
                · by_cases hde : d = e
                  · subst hde; simp
                  · have : d.val ≠ e.val := fun h => hde ((usize_eq_iff _ _).2 h)
                    simp [this, Ne.symm hde]
                · simp
          · obtain ⟨k, hk⟩ : ∃ k, lists.val = k + 1 := ⟨lists.val - 1, by omega⟩
            simp only [absTy, hk]
            simp [wrap]
        · simp
      · simp
    all_goals simp [absNode]

theorem ptOf_abs (P : program.Program S) (passes : List (Option Usize)) (g : Usize)
    (hg : g.val < P.implicits.val.length)
    (ha : ∀ a, P.implicits.val[g.val].root = .Global a → a.val < P.terms.val.length)
    (hp : passes[g.val]! = passC P g) :
    LemmaCore.ptOf (absProgram P) g.val = (ctxOf passes g).map (·.val) := by
  unfold LemmaCore.ptOf ctxOf
  rw [passOf_abs P g hg ha, ← hp]
  cases passes[g.val]! <;> simp

/-! ## Contexts -/

/-- The terms evaluated in context `c`. -/
def cReach (F : check.Facts) : Option Usize → List Bool
  | none => F.reaches.reach.val
  | some g => (F.reaches.pass_reach.val[g.val]!).val

/-- A context: the strict one, or that of a pass-through global. -/
def CtxValid (P : program.Program S) (passes : List (Option Usize)) : Option Usize → Prop
  | none => True
  | some g => g.val < P.implicits.val.length ∧ (passes[g.val]!).isSome = true

/-- Everything ranking reads of an accepted program. -/
structure RankFacts (inst : program.Scalar S) (P : program.Program S) (lists : List (Option Usize))
    (scopes : List check.Scope) (syns : List check.Syn) (F : check.Facts) (B : check.Bounds)
    (R : check.Ranks) (ah hs : List Usize) : Prop where
  terms : TermsOK inst P lists scopes syns
  members : MembersOK P scopes syns
  families : FamiliesOK inst P scopes syns
  factsN : FactsN P syns lists F
  passes : ∀ g : Usize, g.val < P.implicits.val.length → F.passes.val[g.val]! = passC P g
  shapes : ShapesOK P F.passes.val
  heights : HeightsOK P ah hs
  reach : ReachOK P F.passes.val none F.reaches.reach.val
  preach : PassReachOK P F.passes.val F.reaches.pass_reach.val
  bounds : BoundsOK P syns lists F R B
  raise : RaiseOK P F B R

section Ctx

variable {inst : program.Scalar S} {P : program.Program S} {lists : List (Option Usize)}
  {scopes : List check.Scope} {syns : List check.Syn} {F : check.Facts} {B : check.Bounds}
  {R : check.Ranks} {ah hs : List Usize}

theorem ctx_needs_ok (hK : RankFacts inst P lists scopes syns F B R ah hs) (c : Option Usize)
    (hc : CtxValid P F.passes.val c) :
    NeedsOK P syns lists F.passes.val R c (cN B.needs.val B.pass_needs.val c) B.needs.val := by
  cases c with
  | none => exact hK.bounds.needs
  | some g => exact hK.bounds.psome g hc.1 hc.2

theorem ctx_reach_ok (hK : RankFacts inst P lists scopes syns F B R ah hs) (c : Option Usize)
    (hc : CtxValid P F.passes.val c) : ReachOK P F.passes.val c (cReach F c) := by
  cases c with
  | none => exact hK.reach
  | some g => exact hK.preach.some g hc.1 hc.2

theorem ctx_raise (hK : RankFacts inst P lists scopes syns F B R ah hs) (c : Option Usize)
    (hc : CtxValid P F.passes.val c) (t : Nat) (ht : t < P.terms.val.length) (d nm : Usize)
    (args provides : alloc.vec.Vec (Usize × Usize)) (callees : alloc.vec.Vec (program.CalleeLit S)) (he : P.terms.val[t] = .Apply d nm args provides callees)
    (hr : (cReach F c)[t]! = true) :
    ∀ b ∈ args.val, ((cN B.needs.val B.pass_needs.val c)[b.2.val]!).val ≤ rp R d b.1 := by
  obtain ⟨h1, h2, -⟩ := hK.raise.applies t ht d nm args provides callees he
  cases c with
  | none => exact h1 hr
  | some g => exact h2 g hc.1 hr

theorem ctxOf_valid (passes : List (Option Usize)) (g : Usize) (hg : g.val < P.implicits.val.length) :
    CtxValid P passes (ctxOf passes g) := by
  unfold ctxOf
  split
  · rename_i h; exact ⟨hg, h⟩
  · trivial

end Ctx

/-! ## The ranking of terms -/

/-- A measure literal is ranked at every type. -/
theorem bnd_measLit_any {P : LemmaCore.Program S program.ScalarKind} {Q : LemmaCore.Cfg} {α : Nat}
    {pt : Option Nat} {Γ : LemmaCore.RCtx program.ScalarKind} {ρ : Nat} {n : S} {F u : Nat}
    {o : LemmaCore.OwnKind} {w : Option (LemmaCore.Term S)} {ty ty' : LTy}
    (h : LemmaCore.Bnd P Q α pt Γ ρ (.measLit n F u o w) ty) : LemmaCore.Bnd P Q α pt Γ ρ (.measLit n F u o w) ty' := by
  cases h with
  | measLit h1 h2 => exact .measLit h1 h2

theorem take_get_lt {T : Type} [Inhabited T] (l : List T) (t r : Nat) (h : r < t) : (l.take t)[r]! = l[r]! :=
  take_get! l t r h

theorem ranked_terms (inst : program.Scalar S) (P : program.Program S) (hn : P.names.val.Nodup)
    (lists : List (Option Usize)) (scopes : List check.Scope) (syns : List check.Syn) (F : check.Facts)
    (B : check.Bounds) (R : check.Ranks) (ah hs : List Usize)
    (hK : RankFacts inst P lists scopes syns F B R ah hs) (Q : LemmaCore.Cfg)
    (hQr : Q.rank = rankOf R) (hQh : Q.ht = htOf hs) :
    ∀ (i : Usize), i.val < P.terms.val.length → ∀ m, i.val < m → ∀ c, CtxValid P F.passes.val c →
      (cReach F c)[i.val]! = true → ∀ Γ ρ α, CtxR P scopes syns lists B.needs.val Γ i.val →
      (((cN B.needs.val B.pass_needs.val c)[i.val]!).val ≤ ρ ∨ (B.needs.val[i.val]!).val ≤ ρ) →
      (ah[i.val]!).val ≤ α → ∀ ty, Sem syns[i.val]! ty →
      LemmaCore.Bnd (absProgram P) Q α (c.map (·.val)) Γ ρ (absT P m i) ty := by
  intro i
  obtain ⟨t, ht⟩ : ∃ t, i.val = t := ⟨_, rfl⟩
  induction t using Nat.strong_induction_on generalizing i with
  | _ t ih =>
  intro hi m hm c hc hreach Γ ρ α hΓ hρ hα ty hty
  subst ht
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [absT_succ P m' i hi]
  have hT := hK.terms
  have hM := hK.members
  have hpre := facts_pre inst P lists scopes syns hT hM hK.families
  obtain ⟨hso, htl⟩ := hT.2.2 i.val hi
  have hNc := ctx_needs_ok hK c hc
  have hN0 := hK.bounds.needs
  have hRc := ctx_reach_ok hK c hc
  have hnlc := hNc.2 i.val hi
  have hnl0 := hN0.2 i.val hi
  have hkids := hRc.closed i.val hi hreach
  -- the induction hypothesis, in context `c`
  have IH : ∀ (k : Usize), k.val < i.val → (cReach F c)[k.val]! = true → ∀ Γ' ρ' α',
      CtxR P scopes syns lists B.needs.val Γ' k.val →
      (((cN B.needs.val B.pass_needs.val c)[k.val]!).val ≤ ρ' ∨ (B.needs.val[k.val]!).val ≤ ρ') →
      (ah[k.val]!).val ≤ α' → ∀ ty', Sem syns[k.val]! ty' →
      LemmaCore.Bnd (absProgram P) Q α' (c.map (·.val)) Γ' ρ' (absT P m' k) ty' :=
    fun k hk hr Γ' ρ' α' hΓ' hρ' hα' ty' hty' =>
      ih k.val hk k rfl (by omega) m' (by omega) c hc hr Γ' ρ' α' hΓ' hρ' hα' ty' hty'
  have hahk : ∀ k ∈ kidsOf P.terms.val[i.val], (ah[k.1.val]!).val ≤ α := fun k hk =>
    Nat.le_trans (hK.heights.kids i.val hi k hk) hα
  -- a non-application evaluates all its children in its own context
  have kid_reach : ∀ k ∈ kidsOf P.terms.val[i.val], (∀ d nm args provides callees,
      P.terms.val[i.val] ≠ .Apply d nm args provides callees) → (cReach F c)[k.1.val]! = true := by
    intro k hk hne
    exact hkids k.1 (by rw [reachKids_other _ hne]; exact List.mem_map.2 ⟨k, hk, rfl⟩)
  -- the bound the term is checked at: in context `c`, or strict
  obtain ⟨c0, needs0, hc0, hn0, hρ0⟩ : ∃ c0 needs0, ((c0 = c ∧ needs0 = cN B.needs.val B.pass_needs.val c) ∨
      (c0 = none ∧ needs0 = B.needs.val)) ∧ NeedsOK P syns lists F.passes.val R c0 needs0 B.needs.val ∧
      (needs0[i.val]!).val ≤ ρ := by
    rcases hρ with h | h
    · exact ⟨c, _, Or.inl ⟨rfl, rfl⟩, hNc, h⟩
    · exact ⟨none, _, Or.inr ⟨rfl, rfl⟩, hN0, h⟩
  have hloc := hn0.2 i.val hi
  have hnl : ∀ l : Usize, l.val < i.val → ((lneedsOf c0 needs0 B.needs.val i.val)[l.val]!) = B.needs.val[l.val]! := by
    intro l hl
    rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases c0 with
      | none => exact take_get! _ _ _ hl
      | some g => rfl
    · exact take_get! _ _ _ hl
  have hneeds0 : ∀ k : Usize, k.val < i.val → ((needs0.take i.val)[k.val]!) = needs0[k.val]! :=
    fun k hk => take_get! _ _ _ hk
  have hchild_or : ∀ (k : Usize) ρ', (needs0[k.val]!).val ≤ ρ' →
      (((cN B.needs.val B.pass_needs.val c)[k.val]!).val ≤ ρ' ∨ (B.needs.val[k.val]!).val ≤ ρ') := by
    intro k ρ' h
    rcases hc0 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  generalize hterm : P.terms.val[i.val] = term at hso htl hnlc hnl0 hloc hkids hahk kid_reach
  have hlt : ∀ (k : Kid), k ∈ kidsOf term → k.1.val < i.val := fun k hk => hso.lt k hk
  have hne_app : (∀ d nm args provides callees, term ≠ .Apply d nm args provides callees) →
      ∀ k ∈ kidsOf term, (cReach F c)[k.1.val]! = true := fun hne k hk => kid_reach k hk hne
  -- a child read in the same context and binders, at a bound at least its own
  have child : (∀ d nm args provides callees, term ≠ .Apply d nm args provides callees) → ∀ (c' : Usize) ty' ρ',
      (c', none) ∈ kidsOf term → Sem (syns.take i.val)[c'.val]! ty' →
      ((needs0.take i.val)[c'.val]!).val ≤ ρ' →
      LemmaCore.Bnd (absProgram P) Q α (c.map (·.val)) Γ ρ' (absT P m' c') ty' := by
    intro hne c' ty' ρ' hk hs' hr
    have hc' := hso.lt (c', none) hk
    simp only at hc'
    rw [take_get! _ _ _ hc'] at hs'
    rw [hneeds0 c' hc'] at hr
    exact IH c' hc' (hne_app hne _ hk) Γ ρ' α (ctxR_child hso hΓ (c', none) hk rfl) (hchild_or c' ρ' hr)
      (hahk _ hk) ty' hs'
  -- a list operator with list `l`, binder `b` and body `bd`
  have listop : (∀ d nm args provides callees, term ≠ .Apply d nm args provides callees) → ∀ (l b bd : Usize) (te : program.Ty),
      (l, none) ∈ kidsOf term → (bd, some b) ∈ kidsOf term →
      ListOp (syns.take i.val) lists l b te →
      ((lneedsOf c0 needs0 B.needs.val i.val)[l.val]!).val < (needs0[i.val]!).val →
      ((needs0.take i.val)[bd.val]!).val ≤ (needs0[i.val]!).val →
      (B.needs.val[l.val]!).val < ρ ∧
      LemmaCore.Bnd (absProgram P) Q α (c.map (·.val)) Γ (B.needs.val[l.val]!).val (absT P m' l)
        (.list (absTy te)) ∧
      ∀ ty', Sem (syns.take i.val)[bd.val]! ty' →
        LemmaCore.Bnd (absProgram P) Q α (c.map (·.val))
          (Γ.push b.val (B.needs.val[l.val]!).val (absTy te) (LemmaCore.rowList (absProgram P) (absT P m' l)))
          ρ (absT P m' bd) ty' := by
    intro hne l b bd te hk hkb hop h1 h2
    have hl := hso.lt (l, none) hk
    have hbd := hso.lt (bd, some b) hkb
    simp only at hl hbd
    rw [hnl l hl] at h1
    rw [hneeds0 bd hbd] at h2
    refine ⟨by omega, ?_, fun ty' hs' => ?_⟩
    · have hs := hop.2.2.2
      rw [take_get! _ _ _ hl] at hs
      exact IH l hl (hne_app hne _ hk) Γ _ α (ctxR_child hso hΓ (l, none) hk rfl) (Or.inr (le_refl _))
        (hahk _ hk) _ hs
    · rw [take_get! _ _ _ hbd] at hs'
      have hrow : LemmaCore.rowList (absProgram P) (absT P m' l) = rowB P lists b := by
        obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
        rw [rowList_abs P m'' l (by omega)]
        simp [rowB, hop.2.1]
      have := IH bd hbd (hne_app hne _ hkb) _ ρ α (ctxR_body hso hΓ (bd, some b) hkb b rfl)
        (hchild_or bd ρ (by omega)) (hahk _ hkb) ty' hs'
      rwa [bnd_listOp hop, bty_listOp hop hl, ← hrow] at this
  cases term with
  | Lit l => exact .lit
  | Veto msg => exact .veto
  | Param d j =>
    obtain ⟨pd, hpd, hpt⟩ := htl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_split hpd
    rw [hpt ty hty]
    exact .param (abs_def_get P hdd) (abs_param_get P hpd') (by
      rw [hQr, rankOf_param]; exact Nat.lt_of_lt_of_le hloc hρ0)
  | Rows d j =>
    obtain ⟨pd, rd, hpd, hk, hpt⟩ := htl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_split hpd
    rw [hpt ty hty]
    exact .rows (abs_def_get P hdd) (abs_param_get P hpd') (by
      rw [hQr, rankOf_param]; exact Nat.lt_of_lt_of_le hloc hρ0)
  | Result d j =>
    obtain ⟨rd, hrd, hrt⟩ := htl
    obtain ⟨dd, hdd, hrd'⟩ := resultDecl_split hrd
    rw [hrt ty hty]
    exact .result (abs_def_get P hdd) (abs_result_get P hrd') (by
      rw [hQr, rankOf_result]; exact Nat.lt_of_lt_of_le hloc hρ0)
  | Implicit g =>
    obtain ⟨ig, hig, hgt⟩ := htl
    rw [hgt ty hty]
    exact .implicit (abs_implTy_get P hig) (by rw [hQr, rankOf_implicit]; exact Nat.lt_of_lt_of_le hloc hρ0)
  | Bound b =>
    obtain ⟨l, te, hb, hlb, hl, hbt, hte⟩ := htl
    rw [hte ty hty]
    have hnb := hloc l hlb
    rw [hnl l hl] at hnb
    refine .bound (ρb := (B.needs.val[l.val]!).val) (row := rowB P lists b) ?_ (by omega)
    rw [hΓ b (hso.base_free b rfl)]
    simp only [bnd, bty, hlb]
    rw [take_get! _ _ _ hl] at hbt
    rw [hbt]
    rfl
  | Project r fl =>
    have hne : ∀ d nm args provides callees, (program.Term.Project r fl : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨hfl, ds, fty, hds, hdsne, hfields, hft⟩ := htl
    obtain ⟨hnr, hnf⟩ := hloc
    rw [hft ty hty]
    have hk : (r, none) ∈ kidsOf (program.Term.Project r fl : program.Term S) := by simp [kidsOf]
    have hr := hso.lt (r, none) hk
    simp only at hr
    have hrl : r.val < P.terms.val.length := by omega
    have hds' : check.inst_defs syns[r.val]! = ok (some ds) := by rwa [take_get! _ _ _ hr] at hds
    -- the bound of each field, and its rule
    have field : ∀ x ∈ ds.val, ∀ dd' ft, (absProgram P).defs[x.val]? = some dd' →
        LemmaCore.fieldTerm dd' (nameOf P fl) x.val = some ft → ∀ ρ', (∀ dd fld,
          P.defs.val[x.val]? = some dd → check.field_of dd fl = ok (some fld) → fieldRank R x fld < ρ') →
        LemmaCore.Bnd (absProgram P) Q 0 none [] ρ' ft (absTy fty) := by
      intro x hx dd' ft hdd' hft' ρ' hρ'
      obtain ⟨dd, fld, fty', h1, h2, h3, h4, h5⟩ := hfields x hx
      rw [abs_def_get P h1] at hdd'
      cases hdd'
      rw [fieldTerm_abs P hn dd (names_in P scopes syns hM x dd h1) fl hfl fld h3] at hft'
      cases hft'
      have hrank := hρ' dd fld h1 h2
      cases fld with
      | Param j =>
        simp only [fieldTyOf, Option.map_eq_some_iff] at h4
        obtain ⟨pd, hpd, rfl⟩ := h4
        rw [← h5]
        exact .param (abs_def_get P h1) (abs_param_get P hpd) (by rw [hQr, rankOf_param]; exact hrank)
      | Result j =>
        simp only [fieldTyOf, Option.map_eq_some_iff] at h4
        obtain ⟨rd, hrd, rfl⟩ := h4
        rw [← h5]
        exact .result (abs_def_get P h1) (abs_result_get P hrd) (by rw [hQr, rankOf_result]; exact hrank)
    have hrank := hnf ds hds'
    by_cases hrel : Relaxed P lists F.passes.val c0 r
    · unfold Relaxed at hrel
      rw [List.getElem?_eq_getElem hrl] at hrel
      have hnr0 := hn0.2 r.val hrl
      generalize hrt : P.terms.val[r.val] = rt at hrel hnr0
      cases rt with
      | Bound b =>
        -- a field of a request row
        have htr := (hT.2.2 r.val hrl).2
        have hsr := (hT.2.2 r.val hrl).1
        rw [hrt] at htr hsr
        obtain ⟨l, te, -, hlb, hl, hbt, hte⟩ := htr
        have hΓr := ctxR_child hso hΓ (r, none) hk rfl
        have hlk := hΓr b (hsr.base_free b rfl)
        have hbty : bty syns lists b.val = .inst (ids ds) := by
          have h1 := hte _ (inst_defs_sem hds')
          simp only [bty, hlb]
          rw [take_get! _ _ _ hl] at hbt
          rw [hbt]
          exact h1.symm
        rw [hbty, hrel] at hlk
        have hnb := hnr0 l hlb
        have hlr : ((lneedsOf c0 needs0 B.needs.val r.val)[l.val]!) = B.needs.val[l.val]! := by
          rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases c0 with
            | none => exact take_get! _ _ _ hl
            | some g => rfl
          · exact take_get! _ _ _ hl
        rw [hlr] at hnb
        have hab : absT P m' r = .bound b.val := by
          obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
          rw [absT_succ P m'' r hrl, hrt]; rfl
        show LemmaCore.Bnd _ _ _ _ _ _ (.project (absT P m' r) (nameOf P fl)) _
        rw [hab]
        refine .projectRow (ρb := (B.needs.val[l.val]!).val) (ds := ids ds) ?_ ?_ ?_
        · simp only [bnd, hlb] at hlk; exact hlk
        · rw [hneeds0 r hr] at hnr; omega
        · intro d hd dd' ft hdd' hft'
          obtain ⟨x, hx, rfl⟩ := mem_ids hd
          exact field x hx dd' ft hdd' hft' (ρ + 1) (fun dd fld h1 h2 => by
            have := (hrank x hx dd fld h1 h2).1; omega)
      | Implicit g =>
        -- a field of the outer binding of the pass-through global of `c`
        obtain ⟨hcg, hps⟩ := hrel
        have hcc : c = some g := by
          rcases hc0 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hcg
          · cases hcg
        subst hcc
        have hg : g.val < P.implicits.val.length := hc.1
        have hpg := hK.passes g hg
        obtain ⟨Rd, hRd⟩ : ∃ Rd, passC P g = some Rd := by
          rw [← hpg]; exact Option.isSome_iff_exists.1 hps
        have hroot : ∀ a, P.implicits.val[g.val].root = .Global a → a.val < P.terms.val.length :=
          fun a ha => hpre.globals g.val hg a ha
        have hpo : LemmaCore.passOf (absProgram P) g.val = some Rd.val := by
          rw [passOf_abs P g hg hroot, hRd]; rfl
        -- the record has the global's type, `inst [Rd]`
        have htr := (hT.2.2 r.val hrl).2
        rw [hrt] at htr
        obtain ⟨ig, hig, hgt⟩ := htr
        have hity : absTy ig.ty = .inst (ids ds) := (hgt _ (inst_defs_sem hds')).symm
        have hRin : ∃ x ∈ ds.val, x.val = Rd.val := by
          obtain ⟨n', hn'⟩ := LemmaCore.passOf_root hpo
          simp only [absProgram, List.getElem?_map, hig, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hn'
          rw [hn'.2] at hity
          simp only [LemmaCore.Ty.inst.injEq] at hity
          have hm : Rd.val ∈ ids ds := by rw [← hity]; simp
          exact mem_ids hm
        obtain ⟨x, hx, hxR⟩ := hRin
        have hab : absT P m' r = .implicit g.val := by
          obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
          rw [absT_succ P m'' r hrl, hrt]; rfl
        show LemmaCore.Bnd _ _ _ _ _ _ (.project (absT P m' r) (nameOf P fl)) _
        rw [hab]
        refine .pass hpo ?_ ?_
        · have hgr : ri R g < (needs0[r.val]!).val := hnr0
          rw [hQr, rankOf_implicit]
          rw [hneeds0 r hr] at hnr
          omega
        · intro dd' ft hdd' hft'
          rw [← hxR] at hdd' hft'
          exact field x hx dd' ft hdd' hft' (ρ + 1) (fun dd fld h1 h2 => by
            have := (hrank x hx dd fld h1 h2).1; omega)
      | _ => exact absurd hrel id
    · refine .project (ds := ids ds) (child hne r _ ρ hk (by rw [take_get! _ _ _ hr]; exact inst_defs_sem hds')
        (by omega)) ?_
      intro d hd dd' ft hdd' hft'
      obtain ⟨x, hx, rfl⟩ := mem_ids hd
      exact field x hx dd' ft hdd' hft' ρ (fun dd fld h1 h2 => by
        have := (hrank x hx dd fld h1 h2).2 hrel; omega)
  | Apply d nm args provides callees =>
    obtain ⟨dd, hdd, hargs, hprov, hty', hcal⟩ := htl
    obtain ⟨es, rfl, hd⟩ := hty' ty hty
    have hdl : d.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd).1
    have hdde : P.defs.val[d.val] = dd := (List.getElem?_eq_some_iff.1 hdd).2
    have hcr := ctx_raise hK c hc i.val hi d nm args provides callees hterm hreach
    obtain ⟨-, -, hrp⟩ := hK.raise.applies i.val hi d nm args provides callees hterm
    refine .apply ?_ hd ?_ ?_ ?_
    · rw [hQh]
      exact Nat.lt_of_lt_of_le (hK.heights.applies i.val hi d nm args provides callees hterm) hα
    · intro p hp dd' pd hdd' hpd
      rcases List.mem_append.1 hp with hp | hp
      swap
      · simp only [List.mem_map] at hp
        obtain ⟨cl, hcm, rfl⟩ := hp
        obtain ⟨fam, pd0, sz, ⟨hfam, hu⟩, hk, ho, hpd0, hpt⟩ := hcal cl hcm
        rw [abs_def_get P hdd] at hdd'
        cases hdd'
        simp only [absCallee] at hpd ⊢
        rw [abs_param_get P hpd0] at hpd
        cases hpd
        have hcp : cl.param.val < P.defs.val[d.val].params.val.length := by
          rw [hdde]; exact (List.getElem?_eq_some_iff.1 hpd0).1
        have hpe : P.defs.val[d.val].params.val[cl.param.val] = pd0 := by
          have := (List.getElem?_eq_some_iff.1 hpd0).2
          simp only [hdde]; exact this
        refine .measLit (ds := []) (fun fam' t hfam' ht => ?_) (fun t ht => by cases ht)
        rw [abs_family_get P hfam] at hfam'
        cases hfam'
        obtain ⟨a, ha, -⟩ := absFamily_term P fam _ t ht
        obtain ⟨f', hf', hf'v⟩ := measOfP_of_abs hpt
        have hfe : f' = cl.family := (usize_eq_iff _ _).2 hf'v
        subst hfe
        have hraised := (hK.raise.params d hdl cl.param hcp).2.2 cl.family sz (by rw [hpe]; exact hf') cl.unit a fam
          hfam ha
        rw [hQr, rankOf_scale, rankOf_param]
        exact hraised
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨pd0, hpd0, hs⟩ := hargs a ha
      rw [abs_def_get P hdd] at hdd'
      cases hdd'
      rw [abs_param_get P hpd0] at hpd
      cases hpd
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply d nm args provides callees : program.Term S) := by
        simp [kidsOf]; exact Or.inl ⟨a.1, ha⟩
      have hc' := hso.lt _ hk
      simp only at hc'
      rw [take_get! _ _ _ hc'] at hs
      have hra : (cReach F c)[a.2.val]! = true := hkids a.2 (by
        rw [reachKids_apply]; exact List.mem_map.2 ⟨a, ha, rfl⟩)
      exact IH a.2 hc' hra Γ _ α (ctxR_child hso hΓ _ hk rfl)
        (Or.inl (by rw [hQr, rankOf_param]; exact hcr a ha)) (hahk _ hk) _ hs
    · intro p hp ty' hty''
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨ig, hig, hs⟩ := hprov a ha
      rw [abs_implTy_get P hig] at hty''
      cases hty''
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply d nm args provides callees : program.Term S) := by
        simp [kidsOf]; exact Or.inr ⟨a.1, ha⟩
      have hc' := hso.lt _ hk
      simp only at hc'
      rw [take_get! _ _ _ hc'] at hs
      have hg : a.1.val < P.implicits.val.length := (List.getElem?_eq_some_iff.1 hig).1
      have hpt := ptOf_abs P F.passes.val a.1 hg (fun x hx => hpre.globals a.1.val hg x hx) (hK.passes a.1 hg)
      rw [hpt]
      have hcv := ctxOf_valid (P := P) F.passes.val a.1 hg
      have hra : (cReach F (ctxOf F.passes.val a.1))[a.2.val]! = true :=
        (ctx_reach_ok hK _ hcv).roots.provides i.val hi d nm args provides callees hterm a ha rfl
      exact ih a.2.val hc' a.2 rfl (by omega) m' (by omega) _ hcv hra Γ _ α (ctxR_child hso hΓ _ hk rfl)
        (Or.inl (by rw [hQr, rankOf_implicit]; exact hrp a ha)) (hahk _ hk) _ hs
    · intro p hp Rd hRd
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨ig, hig, -⟩ := hprov a ha
      have hg : a.1.val < P.implicits.val.length := (List.getElem?_eq_some_iff.1 hig).1
      have hpo := passOf_abs P a.1 hg (fun x hx => hpre.globals a.1.val hg x hx)
      rw [hpo] at hRd
      obtain ⟨Rd', hRd', rfl⟩ := Option.map_eq_some_iff.1 hRd
      have hsh := hK.shapes.provides i.val hi d nm args provides callees hterm a ha Rd'
        (by rw [hK.passes a.1 hg]; exact hRd')
      obtain ⟨nm', args', provides', callees', hte⟩ := hsh
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply d nm args provides callees : program.Term S) := by
        simp [kidsOf]; exact Or.inr ⟨a.1, ha⟩
      have hc' := hso.lt _ hk
      simp only at hc'
      have hal : a.2.val < P.terms.val.length := by omega
      obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
      rw [List.getElem?_eq_getElem hal] at hte
      simp only [Option.some.injEq] at hte
      show ∃ n0 as0 ps0, absT P (m'' + 1) a.2 = .apply Rd'.val n0 as0 ps0
      rw [absT_succ P m'' a.2 hal, hte]
      exact ⟨_, _, _, rfl⟩
  | Select key cands =>
    have hne : ∀ d nm args provides callees, (program.Term.Select key cands : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨⟨k, hk⟩, hc'⟩ := htl
    obtain ⟨hnk, hnc⟩ := hloc
    refine .select (child hne key _ ρ (by simp [kidsOf]) hk (by omega)) ?_
    intro c' hcm
    simp only [List.mem_map] at hcm
    obtain ⟨c'', hc'', rfl⟩ := hcm
    exact child hne c''.2 _ ρ (by simp [kidsOf]; exact Or.inr ⟨c''.1, hc''⟩) (hc' ty hty c'' hc'') (by
      have := hnc c'' hc''; omega)
  | Op o ts =>
    have hne : ∀ d nm args provides callees, (program.Term.Op o ts : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨tys, htys⟩ := exists_tys (ts.val.map (absT P m'))
      (fun x ty' => LemmaCore.Bnd (absProgram P) Q α (c.map (·.val)) Γ ρ x ty') (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨c', hc', rfl⟩ := hx
        exact ⟨_, child hne c' _ ρ (by simp [kidsOf]; exact hc') (sem_pick _) (by have := hloc c' hc'; omega)⟩)
    exact .op (tys := tys) htys
  | And ts =>
    have hne : ∀ d nm args provides callees, (program.Term.And ts : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨hb, hbt⟩ := htl
    rw [hbt ty hty]
    refine .and (fun c' hc' => ?_)
    simp only [List.mem_map] at hc'
    obtain ⟨c'', hc'', rfl⟩ := hc'
    exact child hne c'' _ ρ (by simp [kidsOf]; exact hc'') (hb c'' hc'') (by have := hloc c'' hc''; omega)
  | Or ts =>
    have hne : ∀ d nm args provides callees, (program.Term.Or ts : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨hb, hbt⟩ := htl
    rw [hbt ty hty]
    refine .or (fun c' hc' => ?_)
    simp only [List.mem_map] at hc'
    obtain ⟨c'', hc'', rfl⟩ := hc'
    exact child hne c'' _ ρ (by simp [kidsOf]; exact hc'') (hb c'' hc'') (by have := hloc c'' hc''; omega)
  | Choose d bs =>
    have hne : ∀ d' nm args provides callees, (program.Term.Choose d bs : program.Term S) ≠ .Apply d' nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨hcond, hbr⟩ := htl
    obtain ⟨hd, hb⟩ := hbr ty hty
    obtain ⟨hnd, hnb⟩ := hloc
    refine .choose (tys := fun _ => .bool) (child hne d _ ρ (by simp [kidsOf]) hd (by omega)) ?_ ?_
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨b, hb', rfl⟩ := hp
      exact child hne b.1 _ ρ (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩) (hcond b hb')
        (by have := (hnb b hb').1; omega)
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨b, hb', rfl⟩ := hp
      exact child hne b.2 _ ρ (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩) (hb b hb')
        (by have := (hnb b hb').2; omega)
  | IsVeto c' =>
    have hne : ∀ d nm args provides callees, (program.Term.IsVeto c' : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    exact .isVeto (child hne c' _ ρ (by simp [kidsOf]) (sem_pick _) (Nat.le_trans hloc hρ0))
  | ListLit ts =>
    have hne : ∀ d nm args provides callees, (program.Term.ListLit ts : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨te, rfl, hts⟩ := htl ty hty
    refine .listLit (fun c' hc' => ?_)
    simp only [List.mem_map] at hc'
    obtain ⟨c'', hc'', rfl⟩ := hc'
    exact child hne c'' _ ρ (by simp [kidsOf]; exact hc'') (hts c'' hc'') (by have := hloc c'' hc''; omega)
  | EmptyList => exact .emptyList
  | Map l b bd =>
    have hne : ∀ d nm args provides callees, (program.Term.Map l b bd : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨te, hop, hbt⟩ := htl
    obtain ⟨u, rfl, hu⟩ := hbt ty hty
    obtain ⟨h1, h2⟩ := hloc
    obtain ⟨hlρ, hl, hbd⟩ := listop hne l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    exact .map hlρ hl (hbd u hu)
  | Fold k l b bd z =>
    have hne : ∀ d nm args provides callees, (program.Term.Fold k l b bd z : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨te, hop, hfl⟩ := htl
    obtain ⟨h1, h2⟩ := hloc
    obtain ⟨hlρ, hl, hbd⟩ := listop hne l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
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
    have hne : ∀ d nm args provides callees, (program.Term.Filter l b bd : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨te, hop, hbb, hft⟩ := htl
    obtain ⟨h1, h2⟩ := hloc
    obtain ⟨hlρ, hl, hbd⟩ := listop hne l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    rw [hft ty hty]
    exact .filter hlρ hl (hbd _ hbb)
  | «Sort» l b bd desc =>
    have hne : ∀ d nm args provides callees, (program.Term.Sort l b bd desc : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨te, hop, hft⟩ := htl
    obtain ⟨h1, h2⟩ := hloc
    obtain ⟨hlρ, hl, hbd⟩ := listop hne l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    rw [hft ty hty]
    exact .sort hlρ hl (hbd _ (sem_pick _))
  | Find l b bd =>
    have hne : ∀ d nm args provides callees, (program.Term.Find l b bd : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨te, hop, hbb, hft⟩ := htl
    obtain ⟨h1, h2⟩ := hloc
    obtain ⟨hlρ, hl, hbd⟩ := listop hne l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    rw [hft ty hty]
    exact .find hlρ hl (hbd _ hbb)
  | First c' =>
    have hne : ∀ d nm args provides callees, (program.Term.First c' : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    exact .first (child hne c' _ ρ (by simp [kidsOf]) (htl ty hty) (Nat.le_trans hloc hρ0))
  | Last c' =>
    have hne : ∀ d nm args provides callees, (program.Term.Last c' : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    exact .last (child hne c' _ ρ (by simp [kidsOf]) (htl ty hty) (Nat.le_trans hloc hρ0))
  | Top l c' =>
    have hne : ∀ d nm args provides callees, (program.Term.Top l c' : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨hc', hl⟩ := htl
    obtain ⟨hls, te, rfl⟩ := hl ty hty
    obtain ⟨h1, h2⟩ := hloc
    exact .top (child hne l _ ρ (by simp [kidsOf]) hls (by omega)) (child hne c' _ ρ (by simp [kidsOf]) hc' (by omega))
  | Append l r =>
    have hne : ∀ d nm args provides callees, (program.Term.Append l r : program.Term S) ≠ .Apply d nm args provides callees :=
      fun _ _ _ _ _ h => by cases h
    obtain ⟨hl, hr, te, rfl⟩ := htl ty hty
    obtain ⟨h1, h2⟩ := hloc
    exact .append (child hne l _ ρ (by simp [kidsOf]) hl (by omega)) (child hne r _ ρ (by simp [kidsOf]) hr (by omega))
  | MeasLit n f u o w =>
    have hne : ∀ d nm args provides callees, (program.Term.MeasLit n f u o w : program.Term S) ≠
        .Apply d nm args provides callees := fun _ _ _ _ _ h => by cases h
    obtain ⟨fam, ⟨hfam, hu⟩, -, hown, -⟩ := htl
    obtain ⟨hsc, hw⟩ := hloc
    have hscale : ∀ fam' t, (absProgram P).families[f.val]? = some fam' → fam'.units[u.val]? = some (.term t) →
        Q.rank (.scale f.val u.val) < ρ := by
      intro fam' t hfam' ht
      rw [abs_family_get P hfam] at hfam'
      cases hfam'
      obtain ⟨a, ha, -⟩ := absFamily_term P fam _ t ht
      rw [hQr, rankOf_scale]
      have := hsc fam a hfam ha
      omega
    cases o with
    | Static =>
      obtain ⟨rfl, -⟩ := hown
      exact .measLit (ds := []) hscale (fun t ht => by cases ht)
    | Frame =>
      obtain rfl := hown
      exact .measLit (ds := []) hscale (fun t ht => by cases ht)
    | Term =>
      obtain ⟨c', rfl, hc'⟩ := hown
      refine .measLit (ds := [fam.owner.val]) hscale (fun t ht => ?_)
      cases ht
      exact child hne c' _ ρ (by simp [kidsOf, optKid]) hc' (by have := hw c' rfl; omega)
  | Conv e f u b =>
    have hne : ∀ d nm args provides callees, (program.Term.Conv e f u b : program.Term S) ≠
        .Apply d nm args provides callees := fun _ _ _ _ _ h => by cases h
    obtain ⟨fam, sz, ⟨hfam, hu⟩, hse, -, -⟩ := htl
    obtain ⟨he, hsc⟩ := hloc
    refine .conv (child hne e _ ρ (by simp [kidsOf]) hse (by omega)) (fun fam' t hfam' ht => ?_)
    rw [abs_family_get P hfam] at hfam'
    cases hfam'
    obtain ⟨a, ha, -⟩ := absFamily_term P fam _ t ht
    rw [hQr, rankOf_scale]
    have := hsc fam a hfam ha
    omega
  | Mop o ts r w =>
    have hne : ∀ d nm args provides callees, (program.Term.Mop o ts r w : program.Term S) ≠
        .Apply d nm args provides callees := fun _ _ _ _ _ h => by cases h
    obtain ⟨args, bases, rt, -, -, -, -, -, hmop⟩ := htl
    obtain ⟨hts, hw⟩ := hloc
    obtain ⟨tys, htys⟩ := exists_tys (ts.val.map (absT P m'))
      (fun x ty' => LemmaCore.Bnd (absProgram P) Q α (c.map (·.val)) Γ ρ x ty') (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨c', hc', rfl⟩ := hx
        exact ⟨_, child hne c' _ ρ (by simp [kidsOf]; exact Or.inl hc') (sem_pick _) (by have := hts c' hc'; omega)⟩)
    have hnone : w = none → LemmaCore.Bnd (absProgram P) Q α (c.map (·.val)) Γ ρ
        (absNode P (absT P m') (program.Term.Mop o ts r w)) ty := by
      intro hw0
      subst hw0
      exact .mop (tys := tys) (ds := []) htys (fun t ht => by cases ht)
    cases r with
    | Plain => exact hnone hmop.1
    | Keep k => exact hnone hmop.1
    | Loose u => exact hnone hmop.1
    | Fresh g u own =>
      obtain ⟨-, fam, -, hown, -⟩ := hmop
      cases own with
      | Static => exact hnone hown.1
      | Frame => exact hnone hown
      | Term =>
        obtain ⟨c', rfl, hc'⟩ := hown
        refine .mop (tys := tys) (ds := [fam.owner.val]) htys (fun t ht => ?_)
        cases ht
        exact child hne c' _ ρ (by simp [kidsOf, optKid]) hc' (by have := hw c' rfl; omega)
  | Mfold k l b bd r z =>
    have hne : ∀ d nm args provides callees, (program.Term.Mfold k l b bd r z : program.Term S) ≠
        .Apply d nm args provides callees := fun _ _ _ _ _ h => by cases h
    obtain ⟨te, f, sz, hop, hbs, hml⟩ := htl
    obtain ⟨h1, h2, h3⟩ := hloc
    obtain ⟨hlρ, hl, hbd⟩ := listop hne l b bd te (by simp [kidsOf]) (by simp [kidsOf]) hop h1 h2
    have hty' : ty = .measure f.val sz := by
      cases k <;> simp only [MfoldLocal] at hml
      · obtain ⟨-, hsum⟩ := hml
        cases r <;> simp only [SumLocal] at hsum
        · exact hsum ty hty
        · obtain ⟨rfl, -, h⟩ := hsum; exact h ty hty
      · obtain ⟨-, hsum⟩ := hml
        cases r <;> simp only [SumLocal] at hsum
        · exact hsum ty hty
        · obtain ⟨rfl, -, h⟩ := hsum; exact h ty hty
      · exact hml.2 ty hty
      · exact hml.2 ty hty
    subst hty'
    refine .mfold hlρ hl (hbd _ hbs) (fun zt hz => ?_)
    have hzc : ∃ zc, z = some zc ∧ (∃ zt', P.terms.val[zc.val]? = some zt' ∧ isMeasLitP zt' = true) ∧
        Sem (syns.take i.val)[zc.val]! (.measure f.val true) := by
      cases k <;> simp only [MfoldLocal] at hml
      · exact hml.1
      · rw [hml.1] at hz; cases hz
      · rw [hml.1] at hz; cases hz
      · rw [hml.1] at hz; cases hz
    obtain ⟨zc, rfl, ⟨zt', hzt, hml'⟩, hzs⟩ := hzc
    cases hz
    have hzb := child hne zc _ ρ (by simp [kidsOf, optKid]) hzs (Nat.le_trans (h3 zc rfl) hρ0)
    have hzl : zc.val < P.terms.val.length := (List.getElem?_eq_some_iff.1 hzt).1
    have hzi : zc.val < i.val := hso.lt (zc, none) (by simp [kidsOf, optKid])
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    rw [absT_succ P m'' zc hzl] at hzb ⊢
    rw [(List.getElem?_eq_some_iff.1 hzt).2] at hzb ⊢
    cases zt' <;> simp [isMeasLitP] at hml'
    exact bnd_measLit_any hzb

end LemmaVerified
