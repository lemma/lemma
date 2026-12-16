module
public import Proofs.Query.RoomLedgerGraphSuffixes
public import Proofs.Room.Q45Ent

/-! The first zero row of an original record read and the own regions below it. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir.QueryDepthW.Rank
open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Closure
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomCount Lemma.Link.RoomLedger Lemma.Link.QueryWorld
  Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.RoomQ

private theorem range_map_sum {n : Nat} (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ p ∈ Finset.range n, f p := by
  rw [← show (List.range n).toFinset = Finset.range n by ext; simp]
  exact (List.sum_toFinset f List.nodup_range).symm

/-- Count the own-region frames of several row roots together. Each round charges
their applications at the previous round and their row roots at their parent sites. -/
theorem row_roots_own_frames (P : Program) (A : Annotations) (N dd start : Nat)
    {α : Type} (roots : Finset α) (site : α → Nat)
    (seed : ∀ k g, (roots.filter (site · = g)).card ≤ (if g = dd then 1 else 0) +
      ∑ p ∈ Finset.range P.definitions.length, regionF P A N dd (start+k) p * rowMembers P p g) :
    ∀ k g, ∑ r ∈ roots, ownF P A N (site r) k g ≤ regionF P A N dd (start+k) g := by
  intro k
  induction k with
  | zero => intro g; simp [ownF]
  | succ k ih =>
    intro g
    rw [show start + (k+1) = (start+k)+1 by omega, regionF_succ]
    simp only [ownF_succ, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero]
    let F := regionF P A N dd (start+k)
    let W := W1 P A N
    have split (p : Nat) :
        (∑ r ∈ roots, ownF P A N (site r) k p * W p g) ≤ F p * W p g := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (ih p)
    have apps : ∑ r ∈ roots, ∑ p ∈ Finset.range P.definitions.length, ownF P A N (site r) k p * W p g ≤
        ∑ p ∈ Finset.range P.definitions.length, F p * W p g := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun p _ => split p
    have count : (∑ r ∈ roots, if g = site r then 1 else 0) = (roots.filter (site · = g)).card := by
      rw [Finset.card_filter]
      simp only [eq_comm]
    simp only [range_map_sum, Finset.sum_add_distrib, count]
    have s := seed k g
    change _ ≤ (if g = dd then 1 else 0) + _ at s
    dsimp only [W, F] at apps
    omega

/-- The least zero row on a raw key is among the roots counted against any
terminal table. It has no earlier representative requirement. -/
theorem first_raw_root {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}
    (env : Env w A L) (req : ReqRowsIn r L.rows) {k : Key} (ok : KeyOK w A r id k)
    (rows : Key.rows k ≤ L.rows) (T : List Key) (existsRoot : ∃ n, RootAt k n) :
    ∃ b, RootAt k b ∧ k.take b ∈ walkXr w A r L.rows T ∧ ∀ n, RootAt k n → b ≤ n := by
  let b := Nat.find existsRoot
  have hr : RootAt k b := Nat.find_spec existsRoot
  obtain ⟨⟨d, isRoot⟩, -, -⟩ := ok.roots b hr
  obtain ⟨q, l, shape⟩ := isRoot.shape
  have pre : q ++ [.label l, .position 0] <+: k := shape ▸ List.take_prefix b k
  have qp := (List.prefix_append q [.label l, .position 0]).trans pre
  refine ⟨b, hr, (mem_walkXr env req).mpr ⟨sited_iff.mpr ⟨d, isRoot_site env isRoot⟩,
    (rows_le_prefix (List.take_prefix b k)).trans rows, q, l, shape,
    (PathOK.prefix ⟨ok.req, ok.opn⟩ qp), ?_⟩, fun n hn => Nat.find_min' existsRoot hn⟩
  intro n hn
  have later := Nat.find_min' existsRoot (QueryWorld.rootAt_of_prefix hn qp)
  have size := congrArg List.length shape
  rw [List.length_take_of_le hr.le_length] at size
  simp at size
  have le := hn.le_length
  omega

/-- Every last zero row below the fixed first row comes from the label of a
counted parent site. The bound holds at every round used for its own applications. -/
theorem row_roots_seed {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}
    (env : Demand.Env w A L) (hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k)
    (roots : Finset Key) (site : Key → Nat) (B : Key) (dd : Nat)
    (base : w.ctx.evidence.site (zeroToOne B) = some dd)
    (valid : ∀ R ∈ roots, B <+: R ∧ RootAt R B.length ∧ KeyOK w A r id R ∧
      w.ctx.evidence.site (zeroToOne R) = some (site R) ∧ Key.rows R ≤ L.rows ∧
      ∃ p l, R = p ++ [.label l, .position 0]) (k g : Nat) :
    (roots.filter (site · = g)).card ≤ (if g = dd then 1 else 0) +
      ∑ p ∈ Finset.range w.ctx.prog.definitions.length,
        regionF w.ctx.prog A L.rows dd (L.rows*(w.ctx.prog.definitions.length+1)+k) p *
          rowMembers w.ctx.prog p g := by
  let P := w.ctx.prog
  let fuel := L.rows * (P.definitions.length + 1) + k
  let row := SuppliedSites.children P A true (regionSites P A dd fuel) g
  let root : Finset Key := if g = dd then {[]} else ∅
  have incl (R : Key) (hm : R ∈ roots.filter (site · = g)) : R.drop B.length ∈ root ∪ row.toFinset := by
    obtain ⟨mem, hg⟩ := Finset.mem_filter.mp hm
    obtain ⟨pre, atB, ok, siteR, rows, p, l, shape⟩ := valid R mem
    rw [hg] at siteR
    by_cases same : R = B
    · rw [same] at siteR ⊢
      have eq := Option.some.inj (siteR.symm.trans base)
      exact Finset.mem_union_left _ (by simp [root, eq])
    · subst R
      have lt : B.length < (p ++ [Segment.label l, .position 0]).length := by
        exact lt_of_le_of_ne pre.length_le (fun e => same (pre.eq_of_length e).symm)
      obtain ⟨le, atP⟩ := (rootAt_row atB).resolve_right (by simp at lt; omega)
      obtain ⟨dp, D, m, hs, hD, hm, given, ty⟩ := site_root siteR
      have key := ok.prefix (List.prefix_append p _)
      have bp : (p ++ [Segment.label l, .position 0]).take B.length = B :=
        (List.prefix_iff_eq_take.mp pre).symm
      rw [List.take_append_of_le_length le] at bp
      have parent := regionSites_mem env hz (dd := dd) fuel p dp key hs atP (by rwa [bp]) (by
        rw [finC_rows_row] at rows
        have h := Nat.mul_le_mul_right (P.definitions.length+1) rows
        rw [Nat.add_mul, Nat.one_mul] at h
        change _ * (P.definitions.length + 1) + P.definitions.length < fuel + _
        dsimp only [fuel]
        omega)
      have edge : [.label l, .position 0] ∈ SuppliedSites.steps P A true dp g := by
        simp only [SuppliedSites.steps, P, hD, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨m, ⟨List.mem_of_find?_eq_some hm, given, ty⟩, by simp [show m.label = l by simpa using List.find?_some hm]⟩
      apply Finset.mem_union_right
      rw [List.drop_append_of_le_length le]
      exact List.mem_toFinset.mpr (SuppliedSites.mem_children (List.getElem?_eq_some_iff.mp hD).1 parent edge)
  have size := Finset.card_le_card_of_injOn (fun (R : Key) => R.drop B.length) incl (by
    intro x hx y hy eq
    change x.drop B.length = y.drop B.length at eq
    have px := (List.prefix_iff_eq_take.mp (valid x (Finset.mem_filter.mp hx).1).1).symm
    have py := (List.prefix_iff_eq_take.mp (valid y (Finset.mem_filter.mp hy).1).1).symm
    exact (List.take_append_drop B.length x).symm.trans (((congrArg₂ List.append (px.trans py.symm) eq).trans (List.take_append_drop _ _))))
  have hroot : root.card = if g = dd then 1 else 0 := by split <;> simp_all [root]
  have count := SuppliedSites.children_length (P := P) (A := A) (row := true)
    (fun p => regionSites_length P A L.rows dd fuel p) g
  simp only [↓reduceIte, siteChildren] at count
  rw [range_map_sum] at count
  have hrow : row.toFinset.card ≤ _ := List.toFinset_card_le row
  refine size.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (le_of_eq hroot) (hrow.trans ?_)))
  simpa only [Nat.mul_comm] using count

/-- Full regional occurrence weights count every root member and application,
even those inside list bodies, whose regional frame multiplier is positive. -/
theorem region_entry_weight (P : Program) (A : Annotations) (N d F : Nat) :
    F * rootPlaces P A d + F * ((occ1 P A N d).map prodW).sum ≤
      3 * ((occD P A N true d F).map (·.F)).sum +
        F * (((P.definitions[d]?).map fun D => (D.tables.map (·.rows.length)).sum).getD 0) := by
  let os := occD P A N true d F
  have prod := occD_scale P A N prodW prodW_lin d F
  have pr : (os.map prodW).sum ≤ (os.map (·.F)).sum :=
    List.sum_le_sum fun o _ => by simp [prodW]; split <;> omega
  rw [← prod]
  cases hd : P.definitions[d]? with
  | none => simp [rootPlaces, Room.appsOf, hd, occD]
  | some D =>
    let al := occAlD P A d F
    have eq := congrArg (List.map Prod.snd) (occD_occAlD P A N d F)
    change (os.map _).map Prod.snd = (al.map _).map Prod.snd at eq
    simp only [List.map_map, Function.comp_def] at eq
    have fl : al.length * F ≤ (os.map (·.F)).sum := by
      rw [eq, ← List.sum_replicate_nat, ← List.map_const']
      apply List.sum_le_sum
      intro x hx
      obtain ⟨als, -, h⟩ := occAlD_F P A d F x hx
      rw [h]
      exact Nat.le_mul_of_pos_right _ (List.prod_pos (fun y hy => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy; omega))
    have apps : Room.appsOf P A d ≤ al.length := by
      have h := congrArg List.length (occAlD_exprs (A := A) hd F)
      simp only [List.length_map] at h
      unfold Room.appsOf
      rw [hd]
      exact (List.length_filter_le ..).trans h.symm.le
    have mems : D.members.length ≤ al.length := by
      have steps : ∀ r ∈ D.roots A d, 1 ≤ (occAl (sizeOf r.1 + 1) F [] r.1 r.2).length :=
        fun r _ => by rw [occAl]; simp
      have roots := List.sum_le_sum steps
      simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one] at roots
      have len : D.members.length ≤ (D.roots A d).length := by simp [Definition.roots, Definition.rootsOf]
      simpa only [al, occAlD, hd, List.length_flatMap] using len.trans roots
    have appBound := (Nat.mul_le_mul_right F apps).trans fl
    have memBound := (Nat.mul_le_mul_right F mems).trans fl
    change (List.map prodW os).sum ≤ _ at pr
    simp only [rootPlaces, hd, Option.map_some, Option.getD_some, Nat.mul_add]
    rw [Nat.mul_comm F (Room.appsOf P A d), Nat.mul_comm F D.members.length]
    dsimp only [os] at fl pr appBound memBound
    omega

/-- The entry budget at all last roots below one first root, counted using the
planner recurrence, including applications under binders. -/
theorem region_entries_joint (P : Program) (A : Annotations) (N dd : Nat)
    {α : Type} (roots : Finset α) (site : α → Nat)
    (frames : ∀ g, ∑ r ∈ roots, ownFrames P A N (site r) g ≤ regionFrames P A N dd g) :
    ∑ r ∈ roots, entR P A N (site r) ≤ 9 * regC P A N dd := by
  let F := regionFrames P A N dd
  let weight (d : Nat) := rootPlaces P A d + ((occ1 P A N d).map prodW).sum
  let rows (d : Nat) := (((P.definitions[d]?).map fun D => (D.tables.map (·.rows.length)).sum).getD 0)
  have ent (r : α) : entR P A N (site r) = 3 *
      ∑ d ∈ Finset.range P.definitions.length, ownFrames P A N (site r) d * weight d := by
    rw [entR_eq, entIn, range_map_sum]
    simp only [Cm, weight, Nat.mul_add]
  have byDef := Finset.sum_le_sum (s := Finset.range P.definitions.length) fun d _ =>
    Nat.mul_le_mul_right (weight d) (frames d)
  have locality := Finset.sum_le_sum (s := Finset.range P.definitions.length) fun d _ =>
    region_entry_weight P A N d (F d)
  simp only [← Nat.mul_add] at locality
  have sz : (∑ d ∈ Finset.range P.definitions.length, F d * rows d) = sized P F := by
    rw [← range_map_sum]
    unfold sized
    apply sum_range_zipIdx P.definitions _ (fun D d => F d * (D.tables.map (·.rows.length)).sum)
    intro d hd
    simp [rows, List.getElem?_eq_getElem hd]
  have occ : (∑ d ∈ Finset.range P.definitions.length, ((occD P A N true d (F d)).map (·.F)).sum) =
      ((occW P A N true F).map (·.F)).sum := by
    rw [← range_map_sum]; simp [occW, List.map_flatMap, Room.sum_flatMap_nat]
  change (∑ d ∈ Finset.range P.definitions.length, F d * weight d) ≤ ∑ d ∈ Finset.range P.definitions.length,
    (3 * ((occD P A N true d (F d)).map (·.F)).sum + F d * rows d) at locality
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, occ, sz] at locality
  simp only [ent, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  change _ ≤ 9 * (_ + _ + (((occW P A N true F).map (·.F)).sum + 2 * sized P F))
  dsimp only [F] at locality ⊢
  omega

open Lemma.Ir.FrameHold Lemma.Ir.OutcomeChain Lemma.Link.RoomCount.ThunkProv

/-- The original reads which make entry routes are counted before renaming.
The first zero row identifies the planner region. Its later zero rows and their
own entry frames use the same regional recurrence. -/
theorem terminal_entry_ids_region {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    (entryReadIds nodes W heap ps (c.widening A L) T a).card ≤ 3 * Hren c.prog A L.rows := by
  let w := c.widening A L
  let s := entryReadIds nodes W heap ps w T a
  let last (ρ : Place) := (Place.path ρ).take (innerOf (Place.path ρ))
  let ends := s.image last
  let X := walkXr w A c.req L.rows T
  let children (B : Key) := ends.filter (fun R => B <+: R)
  let fiber (B : Key) := (children B).biUnion (Ent w A s)
  let env := env_widening hS
  have met := (run_query hS hT he inv.world.run).1
  have good (ρ : Place) (mem : ρ ∈ s) : GoodP w A ρ ∧ HoldF (CW w A) ρ.frame := by
    obtain ⟨_, z, -, n, hn, σ, src, read, -⟩ := Finset.mem_filter.mp mem
    rcases recOf_cases inv.world.rep σ with no | record
    · simp [no, noRec] at read
    obtain ⟨raw, origin⟩ := inv.sources n σ hn src
    obtain ⟨ens, can⟩ := visitOrigin_ens_canon env met
      (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he) origin
    exact ids_cw_widening hS hT he (run_query hS hT he inv.world.run).2.1
      (fun _ _ h => h) (ids_of_ens (ens_of_read ens can (record.readsOwn ρ read)))
  have raw (ρ : Place) (mem : ρ ∈ s) :
      EntKind w A ρ ∧ RootAt (Place.path ρ) (innerOf (Place.path ρ)) ∧
      KeyOK w A c.req id (Place.path ρ) ∧ Key.rows (Place.path ρ) ≤ L.rows := by
    obtain ⟨_, z, -, n, hn, σ, src, read, τ, -, len, t, deeper, inner, -⟩ := Finset.mem_filter.mp mem
    obtain ⟨⟨pre, ha, hd⟩, -, atSrc, -⟩ := inv.met n σ hn src
    rcases recOf_cases inv.world.rep σ with no | record
    · simp [no, noRec] at read
    have own := record.readsOwn ρ read
    have source := ids_cw_widening hS hT he (run_query hS hT he inv.world.run).2.1
      (fun _ _ h => h) (closeMet_canon hS hT he inv (closeMet_mem.mpr ⟨n,hn,src⟩)).1
    have kind := (readOwn_kind env.ranked source.1 (kind_of_cw env.ranked source.2) own).resolve_right
      (not_near_of_deeper atSrc inner deeper)
    have asked := read_asked ha hd (Record.mayReadOwn_mayRead own)
    have hg := (asked_query hS hT he).1 T met
    obtain ⟨gr, fr⟩ := hg ρ asked
    have kc := asked_kc env (r := c.req) hS.intake.2.1 (fun _ _ h => h) met
      (firstMet_choice env (goodMet_roots met)) (fun x hx => (qRun_paths hS hT he inv.world.run x hx).1)
      (fun p hp => (hg p hp).1) (entry_kc_widening hS hT he) asked
    have eq := innermost_unique (innermost_innerOf (Place.path ρ)) inner
    refine ⟨kind, ?_, ⟨fun i hi => ⟨(region_inst fr.instance').2.1 i hi, rfl,
      (rows_le_prefix (List.take_prefix i _)).trans (goodP_rows gr)⟩,
      (kc_inst kc).2.2.req, (kc_inst kc).2.2.opn⟩, goodP_rows gr⟩
    rw [eq]
    rcases inner with ⟨h, -⟩ | ⟨root, -⟩
    · omega
    · exact root
  let site (R : Key) := (w.ctx.evidence.site (zeroToOne R)).getD 0
  have endFacts (R : Key) (hm : R ∈ ends) :
      w.ctx.evidence.site (zeroToOne R) = some (site R) ∧ KeyOK w A c.req id R ∧
      Key.rows R ≤ L.rows ∧ ∃ q l, R = q ++ [.label l, .position 0] := by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨-, hr, ok, rows⟩ := raw ρ hρ
    obtain ⟨⟨dd, root⟩, -⟩ := ok.roots _ hr
    have sr : w.ctx.evidence.site (zeroToOne (last ρ)) = some dd := isRoot_site env root
    exact ⟨by simp [site, sr], ok.prefix (List.take_prefix ..),
      (rows_le_prefix (List.take_prefix ..)).trans rows, root.shape⟩
  have cover : s ⊆ X.biUnion fiber := by
    intro ρ hρ
    obtain ⟨kind, hr, ok, rows⟩ := raw ρ hρ
    obtain ⟨b, hb, inX, least⟩ := first_raw_root env hS.intake.2.2 ok rows T ⟨_, hr⟩
    have bp : (Place.path ρ).take b <+: last ρ := by
      have h := List.take_prefix b (last ρ)
      simpa only [last, List.take_take, Nat.min_eq_left (least _ hr)] using h
    refine Finset.mem_biUnion.mpr ⟨_, inX, Finset.mem_biUnion.mpr ⟨last ρ,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρ, bp⟩, Finset.mem_filter.mpr ⟨hρ,
        ⟨List.take_prefix .., ?_⟩, kind⟩⟩⟩
    simp only [last, List.length_take_of_le hr.le_length]
    exact innermost_innerOf _
  have roots := walkChoice_rootsQ env hS.intake.2.2 T
  have bound := card_biUnion_roots env (run_query hS hT he inv.world.run).2.1 hS.intake.2.2 roots.1
    fiber (fun dd => 9 * regC c.prog A L.rows dd) (by
      intro B hm
      obtain ⟨q, l, shape, -⟩ := roots.1 B hm
      obtain ⟨dd, sd, valid, -⟩ := sited_root_len env (roots.2.1 B hm) ⟨q, l, shape⟩ (roots.2.2.1 B hm)
      refine ⟨dd, sd, valid, Finset.card_biUnion_le.trans ?_⟩
      have seed := row_roots_seed env (req_noZero hS) (children B) site B dd sd (by
        intro R hm
        obtain ⟨inEnds, bp⟩ := Finset.mem_filter.mp hm
        obtain ⟨siteR, ok, row, endRow⟩ := endFacts R inEnds
        exact ⟨bp, RoomCount.rootAt_of_prefix ⟨q, l, shape⟩ bp, ok, siteR, row, endRow⟩)
      have frames := row_roots_own_frames c.prog A L.rows dd _ (children B) site seed
        (c.prog.definitions.length + 1)
      have total := region_entries_joint c.prog A L.rows dd (children B) site (by
        intro g
        simpa [ownFrames, regionFrames, depthFuel, Nat.add_mul, Ctx.widening, Ctx.wideningCh] using frames g)
      refine (Finset.sum_le_sum (fun R hr => ?_)).trans total
      obtain ⟨siteR, -, -, endRow⟩ := endFacts R (Finset.mem_filter.mp hr).1
      exact ent_card_le env (chWorld_widening hS) (pin_widening hS) (req_noZero hS)
        good endRow siteR)
  refine (Finset.card_le_card cover).trans (bound.trans_eq ?_)
  unfold Hren
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dd _
  change rootsMet c.prog A L.rows dd * (9 * regC c.prog A L.rows dd) = 3 * (3 * rootsMet c.prog A L.rows dd * regC c.prog A L.rows dd)
  ring

end Lemma.Link.QueryTop
