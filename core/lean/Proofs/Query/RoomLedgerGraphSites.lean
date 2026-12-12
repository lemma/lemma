module
public import Proofs.Query.RoomLedgerGraphMembers
public import Proofs.Query.RustGraphKnownTW

/-! Charges for the distinct open members of a terminal closure. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Closure
  Lemma.Link.RoomLedger Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.QueryClose
  Lemma.Link.QueryGraphKnown Lemma.Link.QueryMust Lemma.Link.RoomUnit

/-- Each named application has an occurrence outside a body. Each member has
a root occurrence. Both catalogues fit the planner's program occurrence check. -/
theorem site_edge_catalogues {P : Program} {A : Annotations} {L : Limits} (plan : Planned P A L) :
    appCount P A ≤ largest ∧ memBefore P P.definitions.length ≤ largest := by
  let occ (d : Nat) (D : Definition) := (D.occs A d 0).length
  have cap : (P.definitions.zipIdx.map fun p => occ p.2 p.1).sum ≤ largest :=
    Nat.le_of_not_gt fun h => plan.hsmall (.inr (.inr (.inl h)))
  have split (D : Definition) (d : Nat) : occ d D =
      ((D.rootsOf A d).map fun r => (Expr.occ 0 r.2.2 r.2.1).length).sum := by
    simp [occ, Definition.occs, Definition.roots, List.length_flatMap, List.map_map, Function.comp_def]
  have byIndex := Room.sum_range_zipIdx P.definitions (fun d => (QueryGraphKnown.appNames P A d).length)
    (fun D d => (((D.rootsOf A d).flatMap fun r => r.2.1.outside.filterMap appName?).dedup).length)
    (by intro i hi; simp [QueryGraphKnown.appNames, List.getElem?_eq_getElem hi])
  constructor
  · unfold appCount
    rw [byIndex]
    apply LE.le.trans ?_ cap
    apply List.sum_le_sum
    intro p hp
    have hd := List.mem_zipIdx_iff_getElem?.mp hp
    rw [split]
    apply LE.le.trans (List.Sublist.length_le (List.dedup_sublist _))
    rw [List.length_flatMap]
    apply List.sum_le_sum
    intro r hr
    have fit := plan.haccepted.hshaped p.2 p.1 hd r.2 (List.mem_map_of_mem hr)
    rw [← Expr.occ_outside fit]
    exact (List.length_filterMap_le ..).trans (by rw [List.length_map]; exact List.length_filter_le ..)
  · unfold memBefore
    rw [List.take_length]
    conv_lhs => rw [← List.zipIdx_map_fst 0 P.definitions, List.map_map]
    apply LE.le.trans ?_ cap
    apply List.sum_le_sum
    intro p _
    change p.1.members.length ≤ occ p.2 p.1
    rw [split]
    have roots : p.1.members.length ≤ (p.1.rootsOf A p.2).length := by simp [Definition.rootsOf]
    apply roots.trans
    induction p.1.rootsOf A p.2 with
    | nil => simp
    | cons r rs ih =>
      have pos : 0 < (Expr.occ 0 r.2.2 r.2.1).length := by rw [Expr.occ, Expr.occFuel_succ]; simp
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- A walk's member key must occur in the program, even when many contexts
visit that member. -/
theorem walkSites_count (c : Ctx) (gs : List AGiven) :
    (walkSites c gs).card ≤ memBefore c.prog c.prog.definitions.length := by
  let sites := c.prog.definitions.zipIdx.flatMap fun p => p.1.members.map fun m => (p.2, m.label)
  have incl : walkSites c gs ⊆ sites.toFinset := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨-, ok⟩ := List.mem_filter.mp hg
    obtain ⟨D, m, dim, hd, hm, -⟩ := (of_decide_eq_true ok).2.1
    have listed : (D, g.definition) ∈ c.prog.definitions.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr hd
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, listed, List.mem_map.mpr
      ⟨m, List.mem_of_find?_eq_some hm, ?_⟩⟩)
    have label : m.label = g.label := by simpa using List.find?_some hm
    simp [label]
  apply (Finset.card_le_card incl).trans (sites.toFinset_card_le.trans_eq ?_)
  simp only [sites, memBefore, List.take_length, List.length_flatMap, List.length_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 c.prog.definitions, List.map_map]
  rfl

theorem terminal_given_decl {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind)
    {g : AGiven} (mem : g ∈ a.givens) {D m} (hd : c.prog.definitions[g.definition]? = some D)
    (hm : D.member g.label = some m) : m.expr.IsGiven := by
  obtain ⟨t, et, core⟩ := sem
  obtain ⟨Φ, l, fb, pg, met, -, lab, -, defeq, -⟩ := (core.givens g).mp mem
  have current := (closeMet_canon hS hT he inv
    (closeMet_mem.mpr ⟨g.node, core.graph.2.2 g mem, met⟩)).1
  have choice := (run_query hS hT he inv.world.run).2.1
  have good := (ids_cw_widening hS hT he choice (fun _ _ h => h) current).1
  rw [pg] at good
  obtain ⟨d,Γ, ns, an, ty⟩ := QueryDepthW.Family.good_placeTyW good
  obtain ⟨-, -, -, rfl, D', m', hd', hm', ex, -⟩ := QueryDepthW.TS.GivenP.given_ctx
    (QueryDepthW.TS.hyp_widening hS _) ty
  rw [defeq] at hd
  rw [lab] at hm
  change c.prog.definitions[_]? = some D' at hd'
  rw [hd] at hd'
  cases hd'
  rw [hm] at hm'
  cases hm'
  rw [ex]
  trivial

/-- Every nonempty charged site walk comes from an amount given and reaches
an actual unit row. This switches on the planner's supplied-factor charge. -/
theorem terminal_walk_amount {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind)
    (active : (walkSites c a.givens).Nonempty) : AmountGiven c.prog := by
  obtain ⟨p, hp⟩ := active
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨mem, gate⟩ := List.mem_filter.mp hg
  obtain ⟨⟨D, m, dim, hd, hm, shape, -⟩, leads⟩ := (of_decide_eq_true gate).2
  obtain ⟨rest, dd, -, path, me, u,⟨sd, sz, -, unit, -⟩, -⟩ := leads_site leads Site.root
  obtain ⟨Du, defn, size⟩ := Option.bind_eq_some_iff.mp unit
  have rows := RoomCount.size_tables size
  have total : (Du.tables.map (·.rows.length)).sum ≤ U c.prog :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? defn))
  refine ⟨by omega, D, List.mem_of_getElem? hd, m, List.mem_of_find?_eq_some hm, ?_, by simp [shape]⟩
  exact terminal_given_decl hS hT he inv sem mem hd hm

/-- The factor charge includes the product of depth and path length.
Even a program with one definition pays at least twice the squared depth. -/
theorem graphUnitLimits {P : Program} {A : Annotations} {L : Limits} (plan : Planned P A L)
    (ag : AmountGiven P) :
    rhoU P A L.rows + 1 ≤ 512 ∧ Kd P (rhoU P A L.rows) + 1 ≤ 2 ^ 19 := by
  let r := rhoU P A L.rows
  have paid := (RoomCount.queryRoom_terms P A L.rows).1.trans plan.hroom
  have req : Hureq P A L.rows ≤ Hcells P A L.rows := by unfold Hcells; omega
  simp only [Hureq, ag, ↓reduceIte] at req
  change factors * ((r + 1) * (Kd P r + 4) + 4 * (Kd P r + 1)) ≤ _ at req
  norm_num [factors, reqCap] at req
  simp only [bCell, roomCap] at paid
  change r + 1 ≤ 512 ∧ Kd P r + 1 ≤ 2 ^ 19
  constructor
  · by_contra! h
    have low : 1028 ≤ Kd P r + 4 := by unfold Kd; omega
    have := Nat.mul_le_mul (show 513 ≤ r + 1 by omega) low
    omega
  · omega

/-- Three insertions per edge, per depth, per distinct open member. -/
theorem walkSites_bound {c : Ctx} {L : Limits} {gs : List AGiven} (plan : Planned c.prog c.ann L)
    (ag : (walkSites c gs).Nonempty → AmountGiven c.prog) :
    (walkSites c gs).card * (3 * TWL c.prog c.ann L.rows) ≤ 3 * 2 ^ 50 := by
  by_cases some : (walkSites c gs).Nonempty
  · have depth := (Nat.add_le_add_right (Nat.min_le_right L.rows _) 1).trans
      (graphUnitLimits plan (ag some)).1
    obtain ⟨apps, mem⟩ := site_edge_catalogues plan
    have sites := (walkSites_count c gs).trans mem
    unfold TWL
    exact (Nat.mul_le_mul sites (Nat.mul_le_mul_left 3 (Nat.mul_le_mul depth (Nat.add_le_add apps mem)))).trans (by decide)
  · simp [Finset.not_nonempty_iff_eq_empty.mp some]

theorem walkSites_room {c : Ctx} {L : Limits} {gs : List AGiven} (plan : Planned c.prog c.ann L)
    (ag : (walkSites c gs).Nonempty → AmountGiven c.prog) :
    (walkSites c gs).card * (3 * TWL c.prog c.ann L.rows) ≤ 2 ^ 60 :=
  (walkSites_bound plan ag).trans (by decide)

end Lemma.Link.QueryTop
