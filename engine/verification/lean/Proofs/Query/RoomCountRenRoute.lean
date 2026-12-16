module
public import Proofs.Query.RoomCountRenOwn
public import Proofs.Room.SuppliedRoutes
public import Proofs.Query.RoomLedgerWalkRaw

/-! The relative site paths below a positive route base. Their row labels and
application names are those of the raw path, including below noncanonical roots. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Room.SuppliedSites Lemma.Ir.Demand

/-- The region traversal visits the same expressions as the program occurrence list. -/
theorem occAl_exprs (fuel : Nat) (F : Nat) (als : List Ann) (e : Expr) (a : Ann)
    (frames : Nat) (body : Bool) :
    (occAl fuel F als e a).map Prod.fst = (e.occFuel fuel frames body a).map Prod.fst := by
  induction fuel generalizing F als e a frames body with
  | zero => rfl
  | succ k ih =>
    simp only [occAl, Expr.occFuel, List.map_cons]
    congr 1
    unfold Expr.children
    generalize e.bodyOp? = op
    generalize e.parts = ps
    generalize a.parts = anns
    rcases op with _ | v <;> rcases ps with _ | ⟨l, _ | ⟨b, _ | ⟨p, ps⟩⟩⟩ <;>
      rcases anns with _ | ⟨al, _ | ⟨ab, _ | ⟨ai, anns⟩⟩⟩ <;>
      simp [List.map_flatMap, List.flatMap_map, ih _ _ _ _ frames body]
    exact (ih F als b ab frames body).symm.trans (ih F als b ab (al.total + frames) true)

theorem occAlD_exprs {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (hd : P.definitions[d]? = some D) (F : Nat) :
    (occAlD P A d F).map Prod.fst = (D.occs A d 0).map Prod.fst := by
  simp only [occAlD, hd, Definition.occs, List.map_flatMap]
  exact List.flatMap_congr fun p _ => occAl_exprs ..

/-- One application name per matching expression. Each of its regional occurrences
has at least the number of frames of its root. -/
theorem route_app_count (P : Program) (A : Annotations) (d F g : Nat) :
    siteApps P A d g * F ≤
      ((occAlD P A d F).map fun x => appW g x.1 x.2.1).sum := by
  cases hd : P.definitions[d]? with
  | none => simp [siteApps, occAlD, hd]
  | some D =>
    let target : Expr → Option Nat := fun e => match e with
      | .apply f _ _ => some f
      | _ => none
    have eq : siteApps P A d g = (((occAlD P A d F).map Prod.fst).filterMap target).count g := by
      rw [occAlD_exprs hd F]
      simp only [siteApps, hd, List.filterMap_map]
      rfl
    rw [eq]
    have bound (x) (hx : x ∈ occAlD P A d F) : F ≤ x.2.1 := by
      obtain ⟨als, -, hf⟩ := occAlD_F _ _ _ _ x hx
      rw [hf]
      apply Nat.le_mul_of_pos_right
      exact List.prod_pos (fun y hy => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy; omega)
    clear eq
    generalize occAlD P A d F = os at *
    induction os with
    | nil => simp
    | cons x os ih =>
      have hF := bound x (by simp)
      have hrest := ih (fun y hy => bound y (by simp [hy]))
      rcases x with ⟨e, Fx, al⟩
      change F ≤ Fx at hF
      cases e <;> simp [target, appW] at hrest ⊢
      all_goals try exact hrest
      split <;> rename_i h
      · subst g
        simp [List.count_cons_self, Nat.add_mul]
        omega
      · simpa [List.count_cons_of_ne h] using hrest

/-- All relative sites within the regional recurrence, starting at definition `dd`. -/
noncomputable def regionSites (P : Program) (A : Annotations) (dd : Nat) :
    Nat → Nat → List Key
  | 0 => fun _ => []
  | k + 1 => fun g => (if g = dd then [[]] else []) ++
      children P A false (regionSites P A dd k) g ++ children P A true (regionSites P A dd k) g

theorem regionSites_length (P : Program) (A : Annotations) (N dd k g : Nat) :
    (regionSites P A dd k g).length ≤ regionF P A N dd k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have app := children_length (P := P) (A := A) (row := false) ih g
    have row := children_length (P := P) (A := A) (row := true) ih g
    simp only [Bool.false_eq_true, ↓reduceIte] at app row
    let V := regionF P A N dd k
    have all :
        siteChildren P.definitions.length (siteApps P A) V g +
          siteChildren P.definitions.length (rowMembers P) V g ≤
        ((List.range P.definitions.length).map fun p =>
          ((occD P A N true p (V p)).map fun o => match o.e with
            | .apply f _ _ => if f = g then o.F else 0
            | _ => 0).sum + V p * rowMembers P p g).sum := by
      unfold siteChildren
      rw [← List.sum_map_add]
      apply List.sum_le_sum
      intro p _
      rw [Nat.mul_comm (rowMembers P p g)]
      apply Nat.add_le_add_right
      have h := route_app_count P A p (V p) g
      have eq := congrArg (List.map fun x : Expr × Nat => appW g x.1 x.2) (occD_occAlD P A N p (V p))
      simp only [List.map_map, Function.comp_def] at eq
      exact h.trans_eq (congrArg List.sum eq.symm)
    have seed : ((if g = dd then [[]] else [] : List Key).length) = if g = dd then 1 else 0 := by
      split <;> rfl
    simp only [regionSites, List.length_append, seed, regionF, regionStep]
    dsimp only [V] at all
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((Nat.add_le_add app row).trans all) _

open Lemma.Link Lemma.Link.RoomLedger Ren FramesSitedProof QueryDepthW.Rank

/-- A relative edge ends with the unknown row of a member of its final parent site. -/
noncomputable def regionEnds (P : Program) (A : Annotations) (N dd : Nat) : List Key :=
  (List.range P.definitions.length).flatMap fun p =>
    (regionSites P A dd (depthFuel P N) p).flatMap fun k =>
      ((P.definitions[p]?).toList.flatMap Definition.members).map fun m =>
        k ++ [.label m.label, .position 0]

theorem regionEnds_length (P : Program) (A : Annotations) (N dd : Nat) :
    (regionEnds P A N dd).length ≤ regB P A N dd := by
  unfold regionEnds regB
  apply le_trans _ (Nat.le_add_right _ _)
  simp only [occW, List.length_flatMap, List.map_flatMap, Room.sum_flatMap_nat]
  apply List.sum_le_sum
  intro p _
  let F := regionFrames P A N dd p
  have hc : (regionSites P A dd (depthFuel P N) p).length ≤ F := regionSites_length ..
  cases hd : P.definitions[p]? with
  | none => simp [hd, occD]
  | some D =>
    simp only [hd, Option.toList_some, List.length_map, List.map_const', List.sum_replicate_nat, occD, List.map_flatMap, Room.sum_flatMap_nat]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    have hlen : D.members.length ≤ (D.roots A p).length := by simp [Definition.roots, Definition.rootsOf]
    refine (Nat.mul_le_mul_left F hlen).trans ?_
    rw [Nat.mul_comm F, ← List.sum_replicate_nat, ← List.map_const']
    apply List.sum_le_sum
    intro x _
    simp only [occWF, List.map_cons, List.sum_cons]
    exact Nat.le_add_right _ _

/-- The suffix catalogue retains the original labels of the row members. The planner's
key length cuts off unreachable long paths in the regional overapproximation. -/
noncomputable def regionalRouteObjs (P : Program) (A : Annotations) (N : Nat) : Finset SObj :=
  listUnion (List.range P.definitions.length) fun dd =>
    if 0 < rootsMet P A N dd then listUnion (regionEnds P A N dd) fun k =>
      relObjs (fun _ => 0) (k.take (Kq P A N))
    else ∅

theorem regionalRouteObjs_card_at (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) :
    (regionalRouteObjs P A N).card ≤ Hren P A N * Kq P A N := by
  unfold regionalRouteObjs Hren
  rw [← List.sum_map_mul_right]
  refine (card_listUnion ..).trans (List.sum_le_sum fun dd _ => ?_)
  split
  · rename_i h
    have hc := regionEnds_length P A N dd
    have budget : (regionEnds P A N dd).length ≤ 3 * rootsMet P A N dd * regC P A N dd := by
      refine hc.trans (le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega)))
      unfold regC
      omega
    refine (card_listUnion ..).trans (le_trans ?_ (Nat.mul_le_mul_right _ budget))
    rw [← List.sum_replicate_nat, ← List.map_const']
    apply List.sum_le_sum
    intro k _
    exact (relObjs_card ..).trans (by simp)
  · simp

theorem regionalRouteObjs_card (P : Program) (A : Annotations) (N : Nat) :
    (regionalRouteObjs P A N).card ≤ routeRoom P A N :=
  regionalRouteObjs_card_at P A N

/-- Follow a sited path back to a specified root. Below that root every row position
is zero. A row consumes a row of the budget and an application decreases the
definition rank, giving the existing regional recurrence enough levels. -/
theorem regionSites_mem (E : Demand.Env w A L) {r : Key → Option ReqVal}
    (hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k) {dd b : Nat} :
    ∀ fuel k g, KeyOK w A r id k → w.ctx.evidence.site (zeroToOne k) = some g →
      RootAt k b → w.ctx.evidence.site (zeroToOne (k.take b)) = some dd →
      Key.rows k * (w.ctx.prog.definitions.length + 1) + w.ctx.prog.definitions.length <
        fuel + w.ctx.prog.dnum A g →
      k.drop b ∈ regionSites w.ctx.prog A dd fuel g := by
  intro fuel
  induction fuel with
  | zero =>
    intro k g _ _ _ _ hf
    have := finC_dnum_le w.ctx.prog A g
    omega
  | succ fuel ih =>
    intro k g hk site root base hf
    by_cases h : b = k.length
    · subst b
      simp only [List.take_length, site, Option.some.injEq] at base
      simp [regionSites, base]
    obtain ⟨-, casesK⟩ := ck_cases E hk site
    rcases casesK with ⟨rfl, -⟩ | ⟨p, n, dp, o, args, rfl, hs, ha⟩ |
      ⟨hroot, -, -, -⟩ | ⟨p, l, j, cnt, rfl, hr, -, -⟩
    · have := root.le_length
      simp at this h
      omega
    · obtain ⟨hp, rp⟩ := rootAt_app (ps := []) (by simpa using root)
      have pred := hk.prefix (List.prefix_append p _)
      obtain ⟨D, hD, -, rank⟩ := mem_appN E ha
      rw [List.take_append_of_le_length hp] at base
      have prior := ih p dp pred hs rp base (by rw [finC_rows_app] at hf; omega)
      rw [regionSites, List.drop_append_of_le_length hp]
      exact List.mem_append_left _ (List.mem_append_right _
        (mem_children (List.getElem?_eq_some_iff.mp hD).1 prior (app_edge E ha)))
    · obtain ⟨p, l, rfl⟩ := hroot.shape
      obtain ⟨hp, rp⟩ := (rootAt_row root).resolve_right (by simp_all)
      obtain ⟨dp, D, m, hs, hD, hm, hg, ht⟩ := site_root site
      rw [List.take_append_of_le_length hp] at base
      have hgd := finC_dnum_le w.ctx.prog A g
      have prior := ih p dp (hk.prefix (List.prefix_append p _)) hs rp base (by
        rw [finC_rows_row, Nat.add_mul, Nat.one_mul] at hf
        omega)
      have edge : [.label l, .position 0] ∈ steps w.ctx.prog A true dp g := by
        simp only [steps, hD, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨m, ⟨List.mem_of_find?_eq_some hm, hg, ht⟩, by simp [show m.label = l by simpa using List.find?_some hm]⟩
      rw [regionSites, List.drop_append_of_le_length hp]
      exact List.mem_append_right _ (mem_children (List.getElem?_eq_some_iff.mp hD).1 prior edge)
    · obtain ⟨-, rp⟩ := (rootAt_row root).resolve_right (by simp)
      obtain ⟨-, l', -, h0⟩ := rp
      have := List.mem_of_getElem? h0
      exact False.elim (hz _ (by rw [hr]; simp) (List.mem_append_left _ this))

/-- The suffix of a proper row root is charged at its parent even
when no expression of the row definition is evaluated. -/
theorem regionEnds_mem (E : Demand.Env w A L) {r : Key → Option ReqVal}
    (hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k) {R : Key} {dd g b : Nat}
    (ok : KeyOK w A r id R) (site : w.ctx.evidence.site (zeroToOne R) = some g)
    (lastRow : ∃ p l, R = p ++ [.label l, .position 0]) (rows : Key.rows R ≤ L.rows)
    (base : RootAt R b) (baseSite : w.ctx.evidence.site (zeroToOne (R.take b)) = some dd)
    (lt : b < R.length) : R.drop b ∈ regionEnds w.ctx.prog A L.rows dd := by
  obtain ⟨p, l, rfl⟩ := lastRow
  obtain ⟨le, root⟩ := (rootAt_row base).resolve_right (by simp at lt; omega)
  obtain ⟨dp, D, m, hs, hD, hm, -, -⟩ := site_root site
  have prior := ok.prefix (List.prefix_append p _)
  have hl := (List.getElem?_eq_some_iff.mp hD).1
  have hp := regionSites_mem E hz (dd := dd) (depthFuel w.ctx.prog L.rows) p dp prior hs root
    (by rwa [List.take_append_of_le_length le] at baseSite) (by
      rw [finC_rows_row] at rows
      have := Nat.mul_le_mul_right (w.ctx.prog.definitions.length + 1) rows
      unfold depthFuel
      rw [Nat.add_mul, Nat.one_mul] at this ⊢
      omega)
  let endKey := (p ++ [Segment.label l, .position 0]).drop b
  have hem : endKey ∈ regionEnds w.ctx.prog A L.rows dd := by
    refine List.mem_flatMap.mpr ⟨dp, List.mem_range.mpr hl, List.mem_flatMap.mpr ⟨_, hp, ?_⟩⟩
    simp only [hD, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.mem_map.mpr ⟨m, List.mem_of_find?_eq_some hm, ?_⟩
    simp [endKey, List.drop_append_of_le_length le, show m.label = l by simpa using List.find?_some hm]
  exact hem

/-- A nonempty prefix after the specified base and up to an actual raw row endpoint.
The last member is counted at its parent, including when its row definition has no members. -/
theorem regionalRouteObjs_mem (E : Demand.Env w A L) {r : Key → Option ReqVal}
    (hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k) {R : Key} {dd g b : Nat}
    (ok : KeyOK w A r id R) (site : w.ctx.evidence.site (zeroToOne R) = some g)
    (lastRow : ∃ p l, R = p ++ [.label l, .position 0]) (rows : Key.rows R ≤ L.rows)
    (base : RootAt R b) (baseSite : w.ctx.evidence.site (zeroToOne (R.take b)) = some dd)
    (counted : 0 < rootsMet w.ctx.prog A L.rows dd) (valid : dd < w.ctx.prog.definitions.length)
    {k : Key} (pre : k <+: R.drop b) (ne : k ≠ []) :
    SObj.key k ∈ regionalRouteObjs w.ctx.prog A L.rows := by
  obtain ⟨p, l, rfl⟩ := lastRow
  have lt : b < (p ++ [Segment.label l, .position 0]).length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h] at pre
    exact ne (List.prefix_nil.mp pre)
  let endKey := (p ++ [Segment.label l, .position 0]).drop b
  have hem : endKey ∈ regionEnds w.ctx.prog A L.rows dd := regionEnds_mem E hz ok site ⟨p,l,rfl⟩ rows base baseSite lt
  have len := (sited_root_len E (sited_iff.mpr ⟨g, site⟩) ⟨p, l, rfl⟩ rows).choose_spec
  have bound : endKey.length ≤ Kq w.ctx.prog A L.rows :=
    (by simpa only [endKey, List.length_drop] using (Nat.sub_le _ b).trans len.2.2.2.2)
  apply mem_listUnion (List.mem_range.mpr valid)
  rw [ite_eq_left counted]
  apply mem_listUnion hem
  simp only [List.take_of_length_le bound, relObjs, List.drop_zero]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, mem_inits_tail pre ne, rfl⟩)

end Lemma.Link.RoomCount
