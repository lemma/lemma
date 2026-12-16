module
public import Proofs.Query.RoomLedgerCloseFrames
public import Proofs.Query.RoomLedgerCloseEdges
public import Proofs.Query.RoomCountCntVisitReadsAll
public import Proofs.Query.RoomCountCntWeights

/-! Charge the reads that can enter another region to their source occurrence. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
  Lemma.Link.RoomCount.MustSplit Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- The distinct other-path reads of a record inject into any cover of such reads. -/
theorem routeReads_le {nodes : List ir.program.Node} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {wid : Bool} (rep : WorldRep nodes heap W w wid ps T)
    {σ : Place} {n : Nat}
    (cap : AtMost {ρ | MayReadOwn w σ ρ ∧ Place.path ρ ≠ Place.path σ} n) :
    (routeReads nodes W heap ps σ).length ≤ n := by
  by_cases h : ∃ ar, FinRec nodes W heap ps σ ar
  · obtain ⟨ar, fin⟩ := h
    obtain ⟨i, r, hi, done, record, exactR⟩ := fin
    have fin' : FinRec nodes W heap ps σ ar := ⟨i, r, hi, done, record, exactR⟩
    rw [routeReads, QueryWorld.recOf_eq rep.table.2.1 fin']
    rw [← List.toFinset_card_of_nodup ((recordRep_reads_length rep.table.2.1 exactR).1.filter _)]
    obtain ⟨cover, inside, card⟩ := cap
    apply LE.le.trans (Finset.card_le_card ?_) card
    intro ρ hm
    obtain ⟨mem, ne⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    exact inside ρ ⟨(finRec_exact rep fin').readsOwn ρ mem, decide_eq_true_eq.mp ne⟩
  · simp [routeReads, QueryWorld.recOf, h, noRec]

/-- The nonlocal reads of non-givens. Child instance counts can use the concrete
environment while selected elements and key reads use the widening environment. -/
theorem otherPath_reads {Φ : Frame} {e : Expr} {K Kw : Nat → Cnt} {B : Nat → Nat}
    (ng : ∀ l fb, e ≠ .given l fb)
    (kids : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i))
    (wide : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (Kw i))
    (binder : ∀ k l Ψ op, e = .binder k → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
      AtMost (ElemPl w ⟨Ψ, l⟩) (B k)) :
    AtMost {ρ | MayReadOwn w ⟨Φ, e⟩ ρ ∧ Place.path ρ ≠ Place.path ⟨Φ, e⟩}
      (cBind e + cMember K e + cUsize K e + cElem0 B e + cPick Kw e + cKey w.ctx.prog Kw e) := by
  refine (((((bind_atMost (Φ := Φ) (e := e)).union (member_atMost kids)).union
    (usize_atMost kids)).union (elem0_atMost binder)).union (pick_atMost wide)).union
    (key_atMost wide) |>.mono ?_ le_rfl
  rintro ρ ⟨hr, ne⟩
  cases read_class ng hr with
  | part | size | «name» | cond | body0 => exact (ne rfl).elim
  | binder he ht mem => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, he, ht, mem⟩))))
  | member he hj hd hm => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, _, _, _, he, hj, hd, hm, rfl⟩))))
  | usize he hf hj => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, he, hf, hj, rfl⟩)))
  | elem0 he hk ht mem => exact Or.inl (Or.inl (Or.inr ⟨_, _, _, _, _, he, hk, ht, mem⟩))
  | pick hx ht mem => exact Or.inl (Or.inr ⟨_, _, hx, ht, mem⟩)
  | key hx ht hj hk mem => exact Or.inr ⟨_, _, _, _, hx, ht, hj, hk, mem⟩

theorem routeKidsOK {Φ : Frame} {ops : List (Nat × Nat)} {x : Expr} {a : Ann} {env : Room.Env} {conc : Bool}
    (F : FamWorld w A L) (N : Nat) (hn : ∀ key n, w.ctx.req key = some (.rows n) → n ≤ N)
    (site : Site w A Φ ops x a) (ng : ∀ l fb, x ≠ .given l fb)
    (hok : EnvOK w A env Φ ops a True) (con : conc = true → Concrete Φ)
    (i : Nat) (p : Expr) (hi : x.parts[i]? = some p) (index : x.bodyOp? = none ∨ i = 0) :
    CntOK w ⟨Φ, p⟩ (kidCnt w.ctx.prog A N conc env x a i) := by
  obtain ⟨Γ, rank⟩ := site.ranked F.hyp
  have hp := part_mem F.hyp site hi
  have ps : Site w A Φ ops p (a.parts.getD i default) := by
    cases hb : x.bodyOp? with
    | none => exact site_part site hb (notGiven_of ng) hp
    | some pair =>
      obtain ⟨l, b⟩ := pair
      obtain rfl := index.resolve_left (by simp [hb])
      obtain ⟨al, ab, ha⟩ := two_parts (by rw [rank.length_eq, CntS.bodyOp_parts hb]; rfl)
      rw [bodyOp_part hb] at hi
      cases hi
      rw [ha]
      exact site_operand site hb ha
  simp only [kidCnt, hi]
  exact (cnt_structC F N hn _ conc p _ env Φ ops a True (Nat.lt_succ_self _) ps
    (Ranked.part_notAbove rank hp (notAbove_refl _)) hok (Or.inl trivial) con)

theorem routeKids {Φ : Frame} {ops : List (Nat × Nat)} {x : Expr} {a : Ann} {env : Room.Env} {conc : Bool}
    (F : FamWorld w A L) (N : Nat) (hn : ∀ key n, w.ctx.req key = some (.rows n) → n ≤ N)
    (site : Site w A Φ ops x a) (ng : ∀ l fb, x ≠ .given l fb)
    (hok : EnvOK w A env Φ ops a True) (con : conc = true → Concrete Φ)
    (i : Nat) (p : Expr) (hi : x.parts[i]? = some p) (index : x.bodyOp? = none ∨ i = 0) :
    CntB w ⟨Φ, p⟩ (kidCnt w.ctx.prog A N conc env x a i) :=
  (routeKidsOK F N hn site ng hok con i p hi index).toCntB

/-- Only the indexed zero binder spends its enclosing operand's element budget. -/
noncomputable def slotRead (o : Occ) (Φ : Frame) (j : Nat) : Nat :=
  if FirstSlot j Φ then (o.W.ops.getD j Cnt.zero).el else 0

theorem routeBinder {Φ : Frame} {o : Occ} {ops : List (Nat × Nat)}
    (F : FamWorld w A L) (S : Site w A Φ ops o.e o.a) (hE : EnvOK w A o.W Φ ops o.a True)
    (k : Nat) (l : Expr) (Ψ : Frame) (op : Expr) (he : o.e = .binder k)
    (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) :
    AtMost (ElemPl w ⟨Ψ, l⟩) (slotRead o (liftF Φ) k) := by
  rw [slotRead, ite_eq_left (firstSlot_lift hk)]
  obtain ⟨Γ, ns, occ, hF⟩ := S.occ
  have rank := occ.ranked F.hyp.setup.planned.haccepted.hranked
  rw [he] at rank
  obtain ⟨i, bs, ow⟩ := Φ
  have legit : LegitBind w (outside i bs ow k) op (.pending l Ψ) 0 := by
    cases S.lg with | mk _ _ hb => exact hb k _ hk
  obtain ⟨src, b, body, eq | pos⟩ := legit
  · obtain ⟨_, ht, _⟩ := eq
    obtain ⟨rfl, rfl⟩ := Thunk.pending.inj ht
    exact (hE.ops k _ _ op l b hk body fun r hr => by
      have := Ranked.binder_inv rank hr
      unfold NotAboveP
      omega).el
  · obtain ⟨j, hj, _⟩ := pos
    omega

/-- The per-frame part of the read budget uses only the step's fixed reads. -/
theorem route_base_le (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (b : Bool) (env : Room.Env)
    (x : Expr) (a : Ann) :
    cBind x + cMember (kidCnt P A N b env x a) x + cUsize (kidCnt P A N b env x a) x ≤
      rd0 P A N b env x a := by
  cases x <;> simp [cBind, cMember, cUsize, rd0, rd]

noncomputable def routeWeight (P : Program) (A : Annotations) (N : Nat) (o : Occ) (Φ : Frame) :=
  rd0 P A N true o.C o.e o.a + (if HasFirst Φ then rd0 P A N false o.W o.e o.a else 0) +
    cElem0 (slotRead o Φ) o.e + cPick (o.kidW P A N) o.e + cKey P (o.kidW P A N) o.e


theorem routeWeight_at_site {c : Ctx} {o : Occ} {Φ : Frame}
    (hS : Setup c A L) (pos : PosOK (c.widening A L) A o Φ)
    (good : GoodF (c.widening A L) A Φ) (legit : HoldF (LegitA (c.widening A L) A) Φ) :
    AtMost {ρ | MayReadOwn (c.widening A L) ⟨Φ, o.e⟩ ρ ∧ Place.path ρ ≠ Place.path ⟨Φ, o.e⟩}
      (routeWeight c.prog A L.rows o (liftF Φ)) := by
  let w := c.widening A L
  let F := famW_widening hS
  have hn := hN_of_reqRowsIn hS.intake.2.2
  obtain ⟨hd, Γ, ns, os, occ, hF, wide, con⟩ := pos
  have site : Site w A Φ os o.e o.a := ⟨⟨Γ, ns, hd ▸ occ, hF⟩, good, legit⟩
  let marked := HasFirst (liftF Φ)
  let b := decide (¬ marked)
  let env := if marked then o.W else o.C
  have concrete (h : ¬ marked) : Concrete Φ := Classical.byContradiction fun z => h (hasFirst_query z)
  have hc : b = true → Concrete Φ := fun hb => concrete (of_decide_eq_true hb)
  have hok : EnvOK w A env Φ os o.a True := by
    by_cases h : marked
    · simpa [env, h] using wide o.a
    · simpa [env, h] using con (concrete h) o.a
  have base : rd0 c.prog A L.rows b env o.e o.a ≤ rd0 c.prog A L.rows true o.C o.e o.a +
      (if HasFirst (liftF Φ) then rd0 c.prog A L.rows false o.W o.e o.a else 0) := by
    change _ ≤ _ + (if marked then _ else _)
    by_cases h : marked <;> simp [env, b, h]
  unfold routeWeight
  by_cases given : ∃ l fb, o.e = .given l fb
  · obtain ⟨l, fb, hg⟩ := given
    have cap := given_reads_at_occurrence (o := o) (env_widening hS) (N := L.rows) le_rfl
      hS.intake.2.2 hg (wide o.a).d
    refine cap.mono (fun _ hm => hm.1) (LE.le.trans ?_ (LE.le.trans base (by omega)))
    change o.rrOne c.prog A L.rows ≤ _
    rw [rrOne_given c.prog A L.rows o hg, hg]
    simp only [rd0, rd]
    rw [(wide o.a).d, hok.d]
    exact le_rfl
  · have ng := fun l fb h => given ⟨l, fb, h⟩
    have raw := otherPath_reads ng (routeKids F L.rows hn site ng hok hc)
      (routeKids (conc := false) F L.rows hn site ng (wide o.a) (fun h => by cases h))
      (routeBinder F site (wide o.a))
    have cap := route_base_le c.prog A L.rows b env o.e o.a
    apply raw.mono (fun _ h => h) ?_
    change _ + _ + _ + cElem0 _ _ + cPick (o.kidW c.prog A L.rows) _ +
      cKey c.prog (o.kidW c.prog A L.rows) _ ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cap.trans base) _) _) _

/-- The selected element and key-member terms in the planner's occurrence budget. -/
theorem routeWeight_sum (P : Program) (A : Annotations) (N : Nat) (o : Occ) (S : Finset Frame)
    (frames : S.card ≤ o.F) (marked : (S.filter HasFirst).card ≤ o.sa)
    (slots : SlotBudget S o.W o.abs) :
    (S.toList.map (routeWeight P A N o)).sum ≤ o.rr P A N := by
  classical
  have toSum (f : Frame → Nat) : (S.toList.map f).sum = ∑ Φ ∈ S, f Φ := by
    rw [← List.sum_toFinset _ S.nodup_toList, S.toList_toFinset]
  have weights (test : Frame → Prop) [DecidablePred test] (k : Nat) :
      (∑ Φ ∈ S, if test Φ then k else 0) = (S.filter test).card * k := by
    simp [← Finset.sum_filter]
  have b := Nat.mul_le_mul_right (rd0 P A N true o.C o.e o.a) frames
  have w := (Nat.mul_le_mul_right (rd0 P A N false o.W o.e o.a) marked).trans
    (Nat.mul_le_mul_left o.sa (Nat.le_add_right _ (rd1 P o.e * len o.al)))
  have extra : (∑ Φ ∈ S, cElem0 (slotRead o Φ) o.e) +
      S.card * cPick (o.kidW P A N) o.e + S.card * cKey P (o.kidW P A N) o.e ≤
      (match o.e with
      | .binder j => o.absT j
      | .first _ | .last _ | .find _ _ | .lookup _ _ => o.elS P A N
      | .unique _ | .index _ => o.elS P A N + o.F * ((o.kidW P A N 0).ei * κ P)
      | _ => 0) := by
    have el := Nat.mul_le_mul_right (o.kidW P A N 0).el frames
    have key := Nat.mul_le_mul_right ((o.kidW P A N 0).ei * κ P) frames
    cases hx : o.e <;> simp [cPick, cKey, Expr.picksFrom?, cElem0, slotRead, weights, Occ.elS]
    all_goals first | exact slots _ | exact el | exact Nat.add_le_add el key
  have bound := Nat.add_le_add (Nat.add_le_add (b.trans (Nat.le_add_right _
    (rd1 P o.e * o.L false))) w) extra
  apply LE.le.trans _ (show _ ≤ o.rr P A N from
    bound.trans (Nat.le_add_right _ (if o.e.bodyOp?.isSome then 2 * o.F else 0)))
  rw [toSum]
  simp [routeWeight, Finset.sum_add_distrib, weights, Nat.mul_add, Nat.add_assoc]

open Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.RoomLedger

/-- At every state of either production closure, routed records fit the planner's edge count. -/
theorem close_edges_query {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {kind : ClosureKind}
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    M.out.edges.val.length ≤ edgesC c.prog A L.rows := by
  let w := c.widening A L
  have choice := (run_query hS hT he inv.world.run).2.1
  have canon := fun σ (hm : σ ∈ closeMet a) => closeMet_canon hS hT he inv hm
  apply close_edges_of_occurrence_reads hS hT he inv
  intro d D hd ro hr x hx
  obtain ⟨frames, marked, slots⟩ := close_frame_budgets hS hT he choice (fun _ _ h => h) canon hd hr hx
  apply LE.le.trans (query_node_weight hS hT he choice (fun _ _ h => h) canon hd hr hx
    (routeWeight c.prog A L.rows x.2) ?_)
  · exact (routeWeight_sum _ _ _ _ _ frames marked slots).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < Cm))
  · intro pos Φ hΦ π hm hl good legit
    apply routeReads_le inv.world.rep
    obtain ⟨Ψ, y⟩ := π
    obtain ⟨fl, ex⟩ := Place.mk.inj hl
    have same := ex.trans pos.1
    change y = x.2.e at same
    subst y
    change liftF Ψ = Φ at fl
    subst Φ
    exact routeWeight_at_site hS (pos.2.2 _ hΦ Ψ rfl good.inv.2 legit (goodP_instTyW good))
      good.inv.2 legit

/-- Both passes take their counts from the current run. The start of Reaches can
therefore contain the finished records and root table left by Pending. -/
theorem closeCountsL_query {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {nodes : List ir.program.Node} {U : Univ} {base : eval.heap.Heap} {dr : Place → Nat}
    {ctx : eval.context.Ctx} {N : Nat} (rows : N = L.rows)
    {kind W heap ps T} :
    CloseCountsL nodes (lΛ (c.widening A L) A N U base dr) ctx (c.widening A L) e.place kind W heap ps T := by
  subst N
  intro W' heap' ps' T' M a step inv
  exact ⟨visitOrigin_card hS hT he inv.world.run,
    close_edges_query hS hT he inv⟩

end Lemma.Link.QueryTop
