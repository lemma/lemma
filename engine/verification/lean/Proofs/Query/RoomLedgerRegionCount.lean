module
public import Proofs.Query.RoomLedgerRegionRanges

/-! Charges per root of a nonidentity turn. Both sides use the same definition
and therefore the same occurrence weights. No term here measures heap growth. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Ir.OutcomeChain Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount.CntS Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}
  {r : Key → Option ReqVal} {π : Place} {x y : SObj}
  {Ask : List Key → Place → Prop} {T : List Key}

theorem RegionData.frameParts (D : RegionData w A L r B dd) (site : RegionalPlace w A r B π) :
    AtMost {x | FramePart w A r B x} (18 * regionalWeight w.ctx.prog A L.rows dd) := by
  let W := regionalWeight w.ctx.prog A L.rows dd
  let frames (p : Place) : Set SObj :=
    {o | o = .frame p.frame ∨ o = .thunk (.pending p.expr p.frame)}
  let inst (i : Instance) : Set SObj :=
    {o | o = .key i.path ∨ o = .inst i ∨ o = .val (.inst i) ∨ o = .thunk (.ready (.inst i))}
  have fr := AtMost.biUnion (f := frames) (n := 2) D.producers (by
    intro p _
    exact (AtMost.singleton (.frame p.frame : SObj)).union
      (AtMost.singleton (.thunk (.pending p.expr p.frame))))
  have ii := AtMost.biUnion (f := inst) (n := 4) D.instances (by
    intro i _
    exact (AtMost.singleton (.key i.path : SObj)).union ((AtMost.singleton (.inst i)).union
      ((AtMost.singleton (.val (.inst i))).union (AtMost.singleton (.thunk (.ready (.inst i)))))))
  apply (fr.union ii).mono
  · intro o ho
    cases ho with
    | frame h => exact .inl ⟨_,h.producer D.root.shape,.inl rfl⟩
    | pend h => exact .inl ⟨_,h.producer D.root.shape,.inr rfl⟩
    | key h => exact .inr ⟨_,h,.inl rfl⟩
    | inst h => exact .inr ⟨_,h,.inr (.inl rfl)⟩
    | val h => exact .inr ⟨_,h,.inr (.inr (.inl rfl))⟩
    | ready h => exact .inr ⟨_,h,.inr (.inr (.inr rfl))⟩
  · have one : 1 ≤ W := by
      obtain ⟨s,sub,sz⟩ := D.producers
      exact (Finset.card_pos.mpr ⟨π,sub π (site.producer D.root.shape)⟩).trans_le sz
    have := (regional_weight_cells w.ctx.prog A L.rows dd).2
    unfold W at one
    omega

theorem RegionData.values (D : RegionData w A L r B dd) :
    AtMost {x | ∃ v, PinnedValue w A r B v ∧ x = SObj.val v}
      (regionalWeight w.ctx.prog A L.rows dd) := by
  let vals (p : Place) : Set SObj :=
    {o | ∃ v, ¬ MayBePresent w p ∧ MayOut w p (.val v) ∧ o = .val v}
  have bound := AtMost.biUnion (f := vals) (n := 1) D.producers (by
    intro p hp
    apply AtMost.sub_one
    rintro x ⟨v,np,hv,rfl⟩ y ⟨u,_,hu,rfl⟩
    exact congrArg SObj.val (Outcome.val.inj (pinned D.world.fam hp.good np hv hu)))
  rw [Nat.mul_one] at bound
  apply bound.mono _ le_rfl
  rintro x ⟨v,⟨p,hp,np,hv⟩,eq⟩
  exact ⟨p,hp.producer D.root.shape,v,np,hv,eq⟩

def RecordPart (w : World) (A : Annotations) (r : Key → Option ReqVal) (B : Key) (x : SObj) : Prop :=
  FramePart w A r B x ∨ ∃ v, PinnedValue w A r B v ∧ x = .val v

theorem RecordPart.child (D : RegionData w A L r B dd)
    (h : RecordPart w A r B x) (edge : y ∈ SObj.kids x) : RecordPart w A r B y := by
  rcases h with frame | ⟨v,⟨π,p,fixed,out⟩,rfl⟩
  · exact .inl (frame.child D edge)
  cases v with
  | bool | num | amt | radical | text => cases edge
  | inst i =>
    obtain rfl := List.mem_singleton.mp edge
    exact .inl (.inst (p.outInst D out))
  | list ts =>
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp edge
    exact .inl (p.elem D (.list out rfl mt))
  | range a b =>
    have trace := pinned_ranges D p fixed out
    rw [RangeTrace] at trace
    simp only [SObj.kids,List.mem_cons,List.not_mem_nil,or_false] at edge
    rcases edge with rfl | rfl
    · exact .inr ⟨_,trace.1.1,rfl⟩
    · exact .inr ⟨_,trace.2.1,rfl⟩
  | keyed rows =>
    simp only [SObj.kids,List.mem_flatMap,List.mem_cons,List.mem_map] at edge
    obtain ⟨q,mq,hz⟩ := edge
    have elem : ElemFrom w π (.ready (.inst q.1)) :=
      .list out (ts := rows.map fun row => .ready (.inst row.1)) rfl (List.mem_map_of_mem mq)
    have inst : RegionalInstance w A r B q.1 := by cases p.elem D elem with | ready j => exact j
    rcases hz with rfl | rfl | ⟨a,ma,rfl⟩
    · exact .inl (.inst inst)
    · exact .inl (.val inst)
    · exact .inr ⟨_,regional_key D p fixed out mq ma,rfl⟩

theorem regional_record_sub (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    {a : ARec} (rep : ARec.Rep w π a) (source : InverseSource w π a)
    (mem : x ∈ recObjs a) (sub : SubStar x y) : RecordPart w A r B y := by
  induction sub with
  | refl =>
    rcases regional_record D p rep source mem with fr | ⟨ρ,v,hρ,np,out,_,eq⟩
    · exact .inl fr
    · exact .inr ⟨_,⟨ρ,hρ,np,out⟩,eq⟩
  | tail _ edge ih => exact ih.child D edge

/-- At one root and table, the forward pass pays at most eighteen objects per
unit of regional weight. The inverse adds one pinned value per producer. -/
theorem turn_object_count (D : RegionData w A L r B dd)
    (sites : TurnSites w A r Ask T) (turn : TurnAt w Ask T B π) :
    AtMost {x | TurnObject w Ask T B x} (37 * regionalWeight w.ctx.prog A L.rows dd) := by
  obtain ⟨⟨d,same⟩,forward,inverse⟩ := sites _ _ turn
  have eq := isRoot_site D.env same.root1
  rw [isRoot_site D.env D.root] at eq
  cases eq
  have other : RegionData w A L r (firstMet w T B) dd := { D with root := same.root2 }
  apply ((D.frameParts forward).union ((other.frameParts inverse).union other.values)).mono
  · rintro x (⟨p,h,sub⟩ | ⟨a,⟨p,h,ha,src⟩,z,hz,sub⟩)
    · exact .inl ((FramePart.frame (sites _ _ h).2.1).sub D sub)
    · exact .inr (regional_record_sub other (sites _ _ h).2.2 ha src hz sub)
  · omega

theorem swap_region_bound [policy : ReadPolicy w.ctx.prog] (E : Demand.Env w A L) (V : ChWorld w A L)
    (pin : OutcomeChain.PinW w A) (hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k)
    (req : ∀ k v, w.ctx.req k = some v → r k = some v)
    (sites : ∀ t, Demand.Run w Ask t → TurnSites w A r Ask t) :
    SwapRegionBound w A r L.rows Ask := by
  intro t run R mem d site xs sample
  rcases xs.eq_empty_or_nonempty with rfl | ⟨o,mo⟩
  · simp
  have existsTurn : ∃ π, TurnAt w Ask t R π := by
    rcases sample o mo with ⟨π,turn,_⟩ | ⟨_,⟨π,turn,_⟩,_⟩ <;> exact ⟨π,turn⟩
  obtain ⟨π,turn⟩ := existsTurn
  obtain ⟨⟨g,same⟩,_⟩ := sites t run _ _ turn
  rw [isRoot_site E same.root1] at site
  cases site
  obtain ⟨s,sub,sz⟩ := turn_object_count ⟨E,V,pin,hz,req,same.root1⟩ (sites t run) turn
  refine (Finset.card_le_card (show xs ⊆ s from fun x h => sub x (sample x h))).trans (sz.trans ?_)
  have := (regional_weight_cells w.ctx.prog A L.rows d).1
  omega

variable {c : Ctx} {es : List Entry} {e : Entry}

theorem swap_region_query [policy : ReadPolicy c.prog] (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    @SwapRegionBound (c.widening A L) policy A c.req L.rows (QAsk c A L e) :=
  swap_region_bound (w := c.widening A L) (Ask := QAsk c A L e) (policy := policy)
    (env_widening hS) (chWorld_widening hS) (pin_widening hS)
    (req_noZero hS) (fun _ _ h => h) (fun _ run => turn_sites_query hS hT he run)

theorem swap_region_must [policy : ReadPolicy c.prog] (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    @SwapRegionBound (c.accepting A L) policy A c.req L.rows (MAsk c A L e) :=
  swap_region_bound (w := c.accepting A L) (Ask := MAsk c A L e) (policy := policy)
    (env_accepting hS) (chWorld_accepting hS) (pin_accepting hS)
    (req_noZero hS) (fun _ _ h => nomatch h) (fun _ run => turn_sites_must hS hT he run)

end Lemma.Link.QueryTop
