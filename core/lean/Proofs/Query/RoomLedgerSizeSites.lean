module
public import Proofs.Query.RoomLedgerSizeStep
public import Proofs.Query.RoomLedgerOrdinary
public import Proofs.Query.RoomCountCntNodes
public import Proofs.Query.RoomCountMustCount

/-! Size sites at every prefix of every history of either entry. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.RoomCount Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}

/-- A size site is literally the place in the planner's row list.
No lifting or multiplicity of binder positions is needed here. -/
theorem size_sites_le (E : Demand.Env w A L) (s : Finset Place) (I : Nat → Finset Instance)
    (sites : ∀ p ∈ s, GoodP w A p ∧ p.expr.IsSizeOf ∧ p.frame.instance ∈ I p.frame.instance.definition)
    (frames : ∀ d D, w.ctx.prog.definitions[d]? = some D → (I d).card ≤ w.ctx.prog.framesOf A L.rows d) :
    s.card ≤ sized w.ctx.prog (w.ctx.prog.framesOf A L.rows) := by
  refine LE.le.trans (Finset.card_le_card ?_) ((List.toFinset_card_le _).trans
    (length_sizeOfPlaces_le w.ctx.prog A L.rows I frames))
  rintro ⟨Φ,x⟩ mem
  obtain ⟨good,size,inst⟩ := sites _ mem
  obtain ⟨m,u,rfl⟩ := RKA.sizeOf_of size
  obtain ⟨frame,D,t,r,defn,tab,row,rfl,rfl⟩ := size_producer E good
  exact List.mem_toFinset.mpr (mem_sizeOfPlaces.mpr
    ⟨_,D,Φ.instance,t,r,defn,inst,tab,row,congrArg (fun f => Place.mk f _) frame⟩)

/-- A run opened under a shorter prefix keeps its canonical ID at the
longest admissible prefix. This also covers arbitrary extensions of a run. -/
theorem size_history_le {kind : RunKind} {entry : Place} {G : List Key → Prop}
    {rec : Place → ARec → Prop} {n : Nat}
    (cap : ∀ t, G t → ∀ s : Finset Place,
      (∀ p ∈ s, p ∈ KCanon kind w (firstMet w t) entry rec ∧ p.expr.IsSizeOf) → s.card ≤ n)
    (T : List Key) (all : Finset Place) :
    ((all.filter (RunReserved kind w entry G rec T)).filter fun p => p.expr.IsSizeOf).card ≤ n := by
  obtain ⟨s,sub,bound⟩ := prefix_charge (G := G)
    (cost := fun t p => p ∈ KCanon kind w (firstMet w t) entry rec ∧ p.expr.IsSizeOf)
    (budget := n) (fun t run => finLe_of_subsets
      (S := {p | p ∈ KCanon kind w (firstMet w t) entry rec ∧ p.expr.IsSizeOf}) (cap t run)) T
  apply LE.le.trans (Finset.card_le_card ?_) bound
  intro p h
  obtain ⟨active,size⟩ := Finset.mem_filter.mp h
  obtain ⟨_,t,pre,run,pay⟩ := Finset.mem_filter.mp active
  exact sub p ⟨t,pre,run,fun u ext ok => ⟨pay u ext ok,size⟩⟩

theorem query_size_sites (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (T : List Key) (all : Finset Place) :
    let w := c.widening A L
    ((all.filter (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T)).filter
      fun p => p.expr.IsSizeOf).card ≤ sized c.prog (c.prog.framesOf A L.rows) := by
  let w := c.widening A L
  apply size_history_le
  intro t run s sites
  have choice := (run_query hS hT he run).2.1
  have rep := fun p a (h : ChargeableRecord w A p a) => h.1
  have canon := fun p mem => (sites p mem).1
  exact size_sites_le (env_widening hS) s (instS w A s) (fun p mem =>
    ⟨(ids_cw_widening hS hT he choice rep (canon p mem).1).1,(sites p mem).2,instS_self mem⟩)
    (lift_widening hS hT he choice rep s canon).2.1

theorem must_size_sites (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (T : List Key) (all : Finset Place) :
    let w := c.accepting A L
    ((all.filter (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T)).filter
      fun p => p.expr.IsSizeOf).card ≤ 2 * sized c.prog (c.prog.framesOf A L.rows) := by
  let w := c.accepting A L
  let u := c.widening A L
  apply size_history_le
  intro t run s sites
  have choice := (run_must hS hT he run).2.1
  have rep := fun p a (h : ChargeableRecord w A p a) => h.1
  have canon := fun p mem => (sites p mem).1
  have held := fun p mem => ids_cwm_accepting hS hT he choice rep (canon p mem).1
  let family := fun p : Place => decide (Fam0 w u A p.frame.instance)
  have bound (b : Bool) : (s.filter fun p => family p = b).card ≤
      sized c.prog (c.prog.framesOf A L.rows) := by
    refine size_sites_le (env_accepting hS) _ (instSMb w u A b s) ?_
      (instSMb_count hS held b fun d => rowsSMb_card hS rfl choice (fun p h => (held p h).2)
        b d (rowsSM_rep0 choice s canon d)).1
    intro p h
    obtain ⟨mem,rfl⟩ := Finset.mem_filter.mp h
    exact ⟨(held p mem).1,(sites p mem).2,instSMb_self mem⟩
  have split := Finset.card_filter_add_card_filter_not (s := s) (fun p => family p = true)
  simp only [Bool.not_eq_true] at split
  have := bound true
  have := bound false
  omega

end Lemma.Link.QueryTop
