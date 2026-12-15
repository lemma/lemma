module
public import Proofs.Query.RoomLedgerGraphSuffixes
public import Proofs.Plan.RankingCore

/-! The length of a met member key after its last zero row. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Closure Lemma.Ir.FrameHold
  Lemma.Ir.OutcomeChain Lemma.Ir.QueryDepthW.Rank Lemma.Link.QueryWorld Lemma.Link.RoomCount
  Lemma.Link.RoomLedger Lemma.Link.QueryClose Lemma.Link.QueryGraph Lemma.Link.QueryMust

/-- All annotation nodes in one definition and one slot for a synthetic size. -/
def definitionSpots (A : Annotations) (d : Nat) (D : Definition) : Nat :=
  1 + ((D.members.map fun m => (A.member d m.label).size).sum +
    (D.tables.map fun t => (t.rows.map fun r => (A.size d t.measure r.name).size).sum).sum)

def spotsAt (P : Program) (A : Annotations) (d : Nat) : Nat :=
  ((P.definitions[d]?).map (definitionSpots A d)).getD 0

/-- Binders on one occurrence use distinct nodes of its containing annotation. -/
theorem occurrence_spots {P : Program} {A : Annotations} {d Γ ns ops oe ow e a}
    (h : OccR P A d Γ ns ops oe ow e a) : oe.length + a.size ≤ spotsAt P A d := by
  induction h with
  | @member D m hd hm =>
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun m : MemberDecl => (A.member d m.label).size) hm)
    simp only [spotsAt, hd, Option.map_some, Option.getD_some, definitionSpots, List.length_nil]
    omega
  | @size D t r hd ht hr =>
    have row := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : UnitRow => (A.size d t.measure r.name).size) hr)
    have table := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun t : Table => (t.rows.map fun r => (A.size d t.measure r.name).size).sum) ht)
    simp only [spotsAt, hd, Option.map_some, Option.getD_some, definitionSpots, List.length_nil]
    omega
  | sizeOf hd ht hr => simp [spotsAt, hd, definitionSpots, Ann.size]
  | part _ hp _ _ ih =>
    have := rk_child_size_le (List.of_mem_zip hp).2
    omega
  | operand _ _ hp ih =>
    have := rk_child_size_le (hp ▸ List.mem_cons_self ..)
    omega
  | body _ _ hp _ _ _ ih =>
    have := rk_child_size_le (hp ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp only [List.length_cons]; omega
  | fallback _ hp ih =>
    have := rk_child_size_le (List.of_mem_zip hp).2
    omega

/-- A rank decrease allows the charge of the maker's entire definition once. -/
noncomputable def earlierSpots (P : Program) (A : Annotations) (d : Nat) : Nat :=
  ∑ p ∈ (Finset.range P.definitions.length).filter (P.dnum A d < P.dnum A ·), spotsAt P A p

theorem earlierSpots_step {P : Program} {A : Annotations} {p d : Nat} (valid : p < P.definitions.length)
    (lt : P.dnum A d < P.dnum A p) :
    earlierSpots P A p + spotsAt P A p ≤ earlierSpots P A d := by
  let S := (Finset.range P.definitions.length).filter (P.dnum A p < P.dnum A ·)
  have no : p ∉ S := by simp [S]
  have sub : insert p S ⊆ (Finset.range P.definitions.length).filter (P.dnum A d < P.dnum A ·) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | rest
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr valid, lt⟩
    · obtain ⟨mem, larger⟩ := Finset.mem_filter.mp rest
      exact Finset.mem_filter.mpr ⟨mem, lt.trans larger⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := spotsAt P A) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert no, Nat.add_comm] at bound
  exact bound

theorem earlierSpots_total (P : Program) (A : Annotations) (d : Nat) :
    earlierSpots P A d ≤ P.definitions.length + Annotations.spotNodes P A := by
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := spotsAt P A)
    (Finset.filter_subset (P.dnum A d < P.dnum A ·) (Finset.range P.definitions.length))
    (fun _ _ _ => Nat.zero_le _)
  apply sub.trans_eq
  rw [← show (List.range P.definitions.length).toFinset = Finset.range P.definitions.length by ext; simp,
    List.sum_toFinset _ List.nodup_range]
  rw [Room.sum_range_zipIdx P.definitions _ (fun D i => definitionSpots A i D)
    (by intro i hi; simp [spotsAt, List.getElem?_eq_getElem hi])]
  simp [definitionSpots, Annotations.spotNodes, List.sum_map_add]

/-- An application keeps the previous innermost row and appends its occurrence
and its binders. A positive row starts at a supplied request key. -/
theorem made_member_length_of {w : World} {A : Annotations} {L : Limits}
    (env : Demand.Env w A L) {B : Nat}
    (req : ∀ k rv, w.ctx.req k = some rv → k.length < B) {i : Instance} (made : MadeL w A i) :
    i.path.length - innerOf i.path ≤ B + earlierSpots w.ctx.prog A i.definition := by
  induction made with
  | root => simp [Instance.path]
  | @row d q l k _ hk =>
    rcases hk with ⟨rfl, root, -⟩ | ⟨n, supplied, -, -⟩
    · let R := q ++ [Segment.label l, .position 0]
      have hR : RootAt R R.length := RoomCount.rootAt_of_prefix ⟨q, l, rfl⟩ (List.prefix_refl R)
      have eq := innermost_unique (innermost_innerOf R) (.inr ⟨hR, fun _ h => h.le_length⟩)
      change R.length - innerOf R ≤ _
      rw [eq]; omega
    · have h := req _ _ supplied
      simp only [List.length_append, List.length_singleton] at h
      simp only [Instance.path, List.length_append, List.length_cons, List.length_nil]
      omega
  | @app Φ f n args hg _ _ ih =>
    obtain ⟨Γ, ns, ops, a, occ⟩ := tied_apply hg
    obtain ⟨D, valid, -⟩ := occR_root occ (by simp [Expr.IsSizeOf])
    have cost := occurrence_spots occ
    simp only [Frame.operators, List.length_map] at cost
    have nonempty := rk_ann_size_pos a
    have step := earlierSpots_step (List.getElem?_eq_some_iff.mp valid).1
      (Program.dnum_lt env.scope (good_applies L.rows hg).1)
    let p := Φ.instance.path
    let j := appInstW Φ f n args
    have pre : p <+: j.path := by
      dsimp only [j]; rw [appInstW_path, List.append_assoc]; exact List.prefix_append ..
    have same : innerOf j.path = innerOf p := by
      apply innermost_unique (innermost_innerOf _)
      rcases innermost_innerOf p with ⟨eq, no⟩ | ⟨atRoot, last⟩
      · exact .inl ⟨eq, fun m hm => no m (rootAt_app (appInstW_path .. ▸ hm)).2⟩
      · refine .inr ⟨QueryWorld.rootAt_of_prefix atRoot pre, fun m hm => ?_⟩
        exact last m (rootAt_app (appInstW_path .. ▸ hm)).2
    have len : j.path.length = p.length + 1 + Φ.bound.length := by
      dsimp only [j, p]
      rw [appInstW_path]
      simp [Frame.positions]
      omega
    change j.path.length - innerOf j.path ≤ B + earlierSpots w.ctx.prog A f
    rw [same, len]
    change p.length - innerOf p ≤ _ at ih
    omega

theorem made_member_length {w : World} {A : Annotations} {L : Limits}
    (env : Demand.Env w A L) (req : w.ctx.RequestRepresentable) {i : Instance} (made : MadeL w A i) :
    i.path.length - innerOf i.path ≤ nameLimit + earlierSpots w.ctx.prog A i.definition :=
  made_member_length_of env (fun k rv h => (req.2.1 k rv h).2.1) made

/-- Intake bounds the selected member catalogue without multiplying a projected
path maximum by the number of source contexts. -/
theorem terminal_member_paths {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {B : Nat}
    (req : ∀ k rv, c.req k = some rv → k.length < B)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool) :
    (memberSuffixes (a.givens.filter select)).card ≤ Room.Dc c.prog A L.rows *
      (B + c.prog.definitions.length + Annotations.spotNodes c.prog A) := by
  refine (member_suffixes_of_length inv sem select ?_).trans
    (Nat.mul_le_mul_right _ (terminal_member_places hS hT he inv sem select))
  intro g hg
  have mem := (List.mem_filter.mp hg).1
  obtain ⟨tm, et, core⟩ := sem
  obtain ⟨Φ, l, fb, pg, met, -, -, -, -, path, -⟩ := (core.givens g).mp mem
  obtain ⟨-, -, inner, -⟩ := inv.met g.node g.place (core.graph.2.2 g mem) met
  have current := (closeMet_canon hS hT he inv
    (closeMet_mem.mpr ⟨g.node, core.graph.2.2 g mem, met⟩)).1
  have choice := (run_query hS hT he inv.world.run).2.1
  have cw := (ids_cw_widening hS hT he choice (fun _ _ h => h) current).2
  rw [pg] at cw inner
  have len := made_member_length_of (env_widening hS) req (madeL_of_cw cw)
  have spent := earlierSpots_total c.prog A Φ.instance.definition
  change Φ.instance.path.length - innerOf Φ.instance.path ≤ B + earlierSpots c.prog A Φ.instance.definition at len
  change Innermost Φ.instance.path _ at inner
  rw [innermost_unique (innermost_innerOf _) inner, path, List.length_append] at len
  omega

theorem terminal_member_intake {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (rep : c.Representable)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool) :
    (memberSuffixes (a.givens.filter select)).card ≤ 3 * longest * (3 * nameLimit) := by
  have paths := terminal_member_paths hS hT he (fun k rv h => (rep.2.2.2.1 k rv h).2.1)
    inv sem select
  have defs := rep.1.2.2.1.1
  have spec : Annotations.spotNodes c.prog A < nameLimit := hS.ann ▸ rep.2.1.2.1
  exact paths.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hS.planned.hlimit) (by omega))

end Lemma.Link.QueryTop
