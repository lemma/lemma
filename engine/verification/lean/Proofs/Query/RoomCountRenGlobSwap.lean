module
public import Proofs.Query.RoomCountRenRegion
public import Proofs.Query.RustWorldGlobalWay

/-! The shape of a reached row root and the two subobjects a general swap would visit. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.OutcomeChain
  Lemma.Link.RoomLedger Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- The global walk reaches a row root with no arguments. -/
theorem walk_root_instance (E : Demand.Env w A L) {I : Instance} {rs : List Place}
    (hi : AInstanceAt w I.path I rs) (hs : Sited w I.path)
    {d l : Nat} {T : List Key} (hR : GlobalRootAt w d l T I.path) :
    ∃ dd, I = .mk dd I.path [] ∧ w.ctx.evidence.site (zeroToOne I.path) = some dd := by
  obtain ⟨-, κ, j, rs', n, -, hj, hjS, hn, -, -, he⟩ := hR
  obtain ⟨⟨dd, hd⟩, -, -⟩ := globalRoot_good E hj hjS hn
  have hd' : IsRoot w I.path dd := he ▸ hd
  have hsite := isRoot_site E hd'
  have hgood := (chain_good E hi hs).2.2.2
  obtain ⟨hm, -⟩ := (hold_aInst (worldCheck_kb E) E.ranked hi
    (fun ρ hρ => (hgood ρ hρ).1)).1.holds
  obtain ⟨q, lab, hkey⟩ := hd'.shape
  have hargs : I = .mk I.definition I.path [] := by
    cases hm with
    | root => simp [Instance.path] at hkey
    | row => rfl
    | rootRow => rfl
    | app =>
      rw [appInstW_path] at hkey
      exact (row_ne_app _ _ _ _ _ _ hkey.symm).elim
  have heq : I.definition = dd :=
    (region_inst (aInst_region E hi hs).1).1 _ (matches_zeroToOne _) dd hsite |>.symm
  exact ⟨dd, by simpa only [heq] using hargs, hsite⟩

/-- All objects of a row-root swap are its path and its argument-free instance. -/
noncomputable def globSwapObjs (w : World) (R : Key) : Finset SObj :=
  match w.ctx.evidence.site (zeroToOne R) with
  | none => ∅
  | some dd => {.inst (.mk dd R []), .key R}

theorem globSwapObjs_card (R : Key) : (globSwapObjs w R).card ≤ 2 := by
  unfold globSwapObjs
  split
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- A root with an expression in its definition has room for both swap objects. -/
theorem two_le_regC_of_root {P : Program} {A : Annotations} {N dd : Nat}
    {D : Definition} (hD : P.definitions[dd]? = some D) {r : Expr × Ann}
    (hr : r ∈ D.roots A dd) : 2 ≤ regC P A N dd := by
  have hdepth : 0 < depthFuel P N := by unfold depthFuel; positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdepth)
  have hF : 1 ≤ regionFrames P A N dd dd := by
    rw [regionFrames, hk, regionF]
    unfold regionStep
    simp
  let o : Occ := ⟨dd, rootEnv P A N dd, rootEnv P A N dd, r.1, r.2,
    regionFrames P A N dd dd, [], false⟩
  have ho : o ∈ occW P A N true (regionFrames P A N dd) := by
    refine List.mem_flatMap.mpr ⟨dd, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hD).1, ?_⟩
    rw [occD, hD]
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self⟩
  have hcell := List.le_sum_of_mem (List.mem_map_of_mem (f := Occ.cells P A N true) ho)
  have hcost : 2 ≤ o.cells P A N true := by
    have hmul := Nat.mul_le_mul (show 2 ≤ 16 + o.W.ops.length by omega) hF
    change 2 ≤ (16 + o.W.ops.length) * o.F at hmul
    unfold Occ.cells
    omega
  unfold regC
  omega

private theorem rootExpr_of_site_prefix (E : Demand.Env w A L) {k : Key} {d : Nat}
    (hk : Site w.ctx.prog w.ctx.evidence k d)
    (hend : ∃ D r, w.ctx.prog.definitions[d]? = some D ∧ r ∈ D.roots A d)
    {q : Key} {dd : Nat} (hq : q <+: k) (hb : Boundary q)
    (hs : w.ctx.evidence.site q = some dd) :
    ∃ D r, w.ctx.prog.definitions[dd]? = some D ∧ r ∈ D.roots A dd := by
  have hit {q : Key} {df dd : Nat} (h : Site w.ctx.prog w.ctx.evidence q df)
      (hs : w.ctx.evidence.site q = some dd) : df = dd :=
    Option.some.inj (((Ctx.sitesRight w.ctx _ _).mpr h).symm.trans hs)
  have shorter {p q : Key} (hp : p <+: q) (hne : p ≠ q) : p.length < q.length := by
    obtain ⟨suffix, rfl⟩ := hp
    cases suffix with
    | nil => exact (hne (by simp)).elim
    | cons => simp
  induction hk generalizing q dd with
  | root =>
    have hq0 : q = [] := by simpa using hq
    subst q
    exact hit Site.root hs ▸ hend
  | @app p d n f args hp ha ih =>
    by_cases he : q = p ++ [.application n]
    · subst q
      exact hit (Site.app hp ha) hs ▸ hend
    · have hlt := shorter hq he
      obtain ⟨l, hl⟩ := ha
      change w.ctx.prog.application w.ctx.ann d n = some (l, .apply f n args) at hl
      rw [E.ann] at hl
      obtain ⟨D, hD, ro, hro, -⟩ := Program.application_at E.shaped hl
      exact ih ⟨D, ro.2, hD, List.mem_map_of_mem hro⟩
        (List.prefix_of_prefix_length_le hq (List.prefix_append _ _) (by simpa using hlt)) hb hs
  | @row p d l f j D m hp hD hm hg ht hj ih =>
    by_cases he : q = p ++ [.label l, .position j]
    · subst q
      exact hit (Site.row hp hD hm hg ht hj) hs ▸ hend
    · have hlt := shorter hq he
      have hprefix : p ++ [.label l] <+: p ++ [.label l, .position j] := by
        simp
      have hq' : q <+: p ++ [.label l] :=
        List.prefix_of_prefix_length_le hq hprefix (by simp at hlt ⊢; omega)
      have hne : q ≠ p ++ [.label l] := by
        rintro rfl
        simp [Boundary] at hb
      have hq'' : q <+: p := by
        refine List.prefix_of_prefix_length_le hq' (List.prefix_append _ _) ?_
        have hlt' := shorter hq' hne
        simpa using hlt'
      have hr : (m.expr, A.member d m.label) ∈ D.roots A d := by
        apply List.mem_map.mpr
        exact ⟨_, BoundProof.mem_rootsOf.mpr (Or.inl ⟨m, List.mem_of_find?_eq_some hm, rfl⟩), rfl⟩
      exact ih ⟨D, _, hD, hr⟩ hq'' hb hs

/-- Every row root reached on the way to a nameable unit has a root expression to pay for its
swap. At the unit's own site this is its size. At a proper prefix it is the next application or
the member that declares the next row. -/
theorem two_le_regC_of_globalRoot (E : Demand.Env w A L) {d l : Nat} {T : List Key} {R : Key}
    (hR : GlobalRootAt w d l T R) {dd : Nat}
    (hsite : w.ctx.evidence.site (zeroToOne R) = some dd) : 2 ≤ regC w.ctx.prog A L.rows dd := by
  obtain ⟨f, κ, i, rs, n, hnamed, -, -, hn, hto, -, rfl⟩ := hR
  have hto' : ToUnit f.1 (κ.take n ++ κ.drop n) := by simpa only [List.take_append_drop] using hto
  obtain ⟨q, hq, hmq⟩ := toUnit_prefix hto'
  obtain ⟨D, m, rv, -, -, hShape, hNames⟩ := hnamed
  obtain ⟨dst, e, hf, he⟩ := shape_names_site hShape hNames
  obtain ⟨D, hD, hSize⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨t, ht, r, hr, -⟩ := QueryDepthW.TS.size_mem hSize
  have hend : ∃ D r, w.ctx.prog.definitions[dst]? = some D ∧ r ∈ D.roots A dst :=
    ⟨D, _, hD, List.mem_map_of_mem (BoundProof.mem_rootsOf.mpr
      (Or.inr ⟨t, ht, r, hr, rfl⟩))⟩
  have hb : Boundary q := matches_boundary hmq (boundary_root hn)
  obtain ⟨d', hqSite⟩ := site_boundary ((Ctx.sitesRight w.ctx _ _).mp hf)
    q (f.1.drop q.length) (List.prefix_append_drop hq) hb
  have hqSite' := (Ctx.sitesRight w.ctx _ _).mpr hqSite
  have hEq := site_matches_eq hmq hqSite' hsite
  obtain ⟨D', r', hD', hr'⟩ := rootExpr_of_site_prefix E
    ((Ctx.sitesRight w.ctx _ _).mp hf) hend hq hb (hEq ▸ hqSite')
  exact two_le_regC_of_root hD' hr'

theorem subStar_root_swapObjs {R : Key} {dd : Nat}
    (hsite : w.ctx.evidence.site (zeroToOne R) = some dd)
    {o : SObj} (ho : SubStar (.inst (.mk dd R [])) o) : o ∈ globSwapObjs w R := by
  unfold globSwapObjs
  rw [hsite]
  induction ho with
  | refl => exact Finset.mem_insert_self _ _
  | tail _ h ih =>
    rcases Finset.mem_insert.mp ih with rfl | hk
    · simp [SObj.kids] at h
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton] at hk
      subst hk
      simp [SObj.kids] at h

/-- Adding the global walk's root objects uses the available third region allowance when both
regular allocations use at most one region allowance and the allowance is at least two cells. -/
theorem renOb_union_globSwapObjs_card (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    (R : Key) (g : Nat) (hg : 2 ≤ g)
    (hFr : (subClo ((Fr R).image fun π => SObj.frame π.frame)).card ≤ g)
    (hRs : (subClo ((Rs R).biUnion fun a => (recObjs a).toFinset)).card ≤ g) :
    (renOb Fr Rs R ∪ globSwapObjs w R).card ≤ 3 * g := by
  have h := Finset.card_union_le (renOb Fr Rs R) (globSwapObjs w R)
  have h' := Finset.card_union_le (subClo ((Fr R).image fun π => SObj.frame π.frame))
    (subClo ((Rs R).biUnion fun a => (recObjs a).toFinset))
  have hs := globSwapObjs_card (w := w) R
  change (renOb Fr Rs R).card ≤ _ at h'
  omega

/-- Charge the row-root objects only at roots that a global walk can swap. -/
noncomputable def renObWithGlobals (w : World) (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    (R : Key) : Finset SObj :=
  renOb Fr Rs R ∪ if ∃ d l T, GlobalRootAt w d l T R then globSwapObjs w R else ∅

theorem memoU_renOb_subset_withGlobals (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    {X : Finset Key} {ch : Key → Key} :
    memoU X ch (renOb Fr Rs) ⊆ memoU X ch (renObWithGlobals w Fr Rs) := by
  intro p hp
  obtain ⟨R, hR, hmem⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hmem
  exact mem_memoU hR (Finset.mem_union_left _ ho)

theorem globSwapObjs_subset_renObWithGlobals (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    {d l : Nat} {T : List Key} {R : Key} (hR : GlobalRootAt w d l T R) :
    globSwapObjs w R ⊆ renObWithGlobals w Fr Rs R := by
  intro o ho
  unfold renObWithGlobals
  simp only [show ∃ d l T, GlobalRootAt w d l T R from ⟨d, l, T, hR⟩, ↓reduceIte]
  exact Finset.mem_union_right _ ho

/-- The regional memo bound includes both objects of each global swap. -/
theorem memoU_card_le_Hren_withGlobals (E : Demand.Env w A L) {ch : Key → Key}
    (hch : ClassChoice w ch) {r : Key → Option ReqVal} (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    (hFr : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      RegionCount w.ctx.prog A L.rows dd (subClo ((Fr R).image fun π => SObj.frame π.frame)))
    (hRec : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      RegionCount w.ctx.prog A L.rows dd (subClo ((Rs R).biUnion fun a => (recObjs a).toFinset))) :
    (memoU X ch (renObWithGlobals w Fr Rs)).card ≤ Hren w.ctx.prog A L.rows := by
  refine memoU_card_le_Hren E hch hreq hX hs (renObWithGlobals w Fr Rs) fun R hRX dd hsite => ?_
  have hF := card_le_regC (hFr R hRX dd hsite)
  have hA := card_le_regC (hRec R hRX dd hsite)
  unfold renObWithGlobals
  split
  · rename_i h
    obtain ⟨d, l, T, hR⟩ := h
    exact renOb_union_globSwapObjs_card Fr Rs R _ (two_le_regC_of_globalRoot E hR hsite) hF hA
  · simpa only [Finset.union_empty] using renOb_card_le hF hA

end Lemma.Link.RoomCount
