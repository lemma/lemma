module
public import Proofs.Room.SuppliedSteps
public import Proofs.Query.RoomLedgerUnitObjects

/-! A supplied amount pays for each of its concrete path prefixes and its size.
At a row the request and the widening world cannot both choose its position. -/

@[expose] public section

namespace Lemma.Ir.Room.SuppliedSites

open Classical Demand Ren FramesSitedProof QueryDepthW QueryDepthW.Rank QueryDepthW.Family
open Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits}

private theorem matched_step {q k : Key} {σ : Place}
    (matchKey : Key.Matches k q) (step : KeyPlace w k σ) :
    ∃ (p : Key) (s : Segment) (i : Instance), q = p ++ [s] ∧
      WAt w true p i ∧ KeyPlace w (i.path ++ [s]) σ := by
  rcases step with ⟨κ,i,rs,n,l,e,rfl,hi,hs,he,rfl⟩ | ⟨κ,i,rs,l,D,m,rfl,hi,hs,hD,hm,rfl⟩
  · obtain ⟨p,rfl,hp⟩ := RKP.matches_app matchKey
    exact ⟨p,_,i,rfl,⟨κ,rs,hp,hi⟩,.inl ⟨κ,i,rs,n,l,e,by rw [aInst_path hi],hi,hs,he,rfl⟩⟩
  · obtain ⟨p,s,rfl,hp,hs'⟩ := RKP.matches_snoc matchKey
    have eq : Segment.label l = s := by simpa [Segment.Matches] using hs'
    subst s
    exact ⟨p,_,i,rfl,⟨κ,rs,hp,hi⟩,.inr ⟨κ,i,rs,l,D,m,by rw [aInst_path hi],hi,hs,hD,hm,rfl⟩⟩

private def factorReads (w : World) (f : Key × Nat × Nat × Int) : Set Place :=
  {σ | GoodFactor w f ∧ SupPlace w f σ}

private theorem factor_bound (E : Demand.Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    (f : Key × Nat × Nat × Int) : CntS.AtMost (factorReads w f) (f.1.length + 3) := by
  by_cases good : GoodFactor w f
  swap
  · exact CntS.AtMost.none (S := factorReads w f) (fun _ h => good h.1) _
  obtain ⟨d,D,e,site,defn,member⟩ := good
  let step := fun (q : Key) (σ : Place) => q <+: f.1 ∧ ∃ k, Key.Matches k q ∧ KeyPlace w k σ
  obtain ⟨S,cover,count⟩ := card_functional f.1.inits.toFinset step (by
    rintro q σ τ ⟨pre,k,hk,hs⟩ ⟨-,j,hj,ht⟩
    obtain ⟨p,s,i,rfl,ha,hs'⟩ := matched_step hk hs
    obtain ⟨p',s',i',eq,hb,ht'⟩ := matched_step hj ht
    obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
    cases List.singleton_inj.mp same
    have eqI := unit_instance_unique E absent site ((List.prefix_append p _).trans pre) ha hb
    rw [eqI] at hs'
    exact keyPlace_unique E hs' ht')
  have size : CntS.AtMost {σ | ∃ κ, Key.Matches κ f.1 ∧ SizeAt w f κ σ} 1 := by
    apply CntS.AtMost.sub_one
    rintro σ ⟨k,hk,i,rs,hi,-,rfl⟩ τ ⟨j,hj,i',rs',hi',-,rfl⟩
    have eq := unit_instance_unique E absent site (List.prefix_refl _)
      (I := i) (J := i') ⟨k,rs,hk,hi⟩ ⟨j,rs',hj,hi'⟩
    rw [eq]
  obtain ⟨T,sz,one⟩ := size
  refine ⟨S ∪ T, fun σ h => ?_, (Finset.card_union_le _ _).trans ?_⟩
  · rcases h.2 with ⟨k,q,pre,hm,hs⟩ | hsize
    · exact Finset.mem_union_left _ (cover σ ⟨q,by simpa only [List.mem_toFinset, List.mem_inits] using pre,
        pre,k,hm,hs⟩)
    · exact Finset.mem_union_right _ (sz σ hsize)
  · have := count.trans (List.toFinset_card_le _)
    rw [List.length_inits] at this
    omega

private def namedReads (w : World) (v : ReqVal) : Set Place :=
  {σ | ∃ f, v.Names f ∧ σ ∈ factorReads w f}

private theorem list_budget (xs : List ReqVal) :
    8 * (xs.map fun x => x.cost / 8).sum ≤ ReqVal.costs xs := by
  induction xs with
  | nil => simp [ReqVal.costs]
  | cons x xs ih =>
    simp only [ReqVal.costs, List.map_cons, List.sum_cons]
    omega

private theorem named_bound (E : Demand.Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none) :
    ∀ v : ReqVal, CntS.AtMost (namedReads w v) (v.cost / 8)
  | .amount n fs => by
    have parts := CntS.AtMost.list fs (factorReads w) (fun f => f.1.length + 3) fun f _ =>
      factor_bound E absent f
    refine parts.mono ?_ ?_
    · rintro σ ⟨f,named,h⟩
      cases named with
      | amount mem => exact ⟨f,mem,h⟩
    · simp only [ReqVal.cost]
      have split : 8 * (fs.map fun f => f.1.length + 3).sum =
          (fs.map fun f => 8 * (f.1.length + 3)).sum := by
        clear parts
        induction fs with
        | nil => simp
        | cons f fs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add 8 (f.1.length + 3), ih]
      omega
  | .range a b => by
    refine ((named_bound E absent a).union (named_bound E absent b)).mono ?_ ?_
    · rintro σ ⟨f,hf,h⟩
      cases hf with
      | rangeLo hf => exact Or.inl ⟨f,hf,h⟩
      | rangeHi hf => exact Or.inr ⟨f,hf,h⟩
    · simp only [ReqVal.cost]
      omega
  | .list xs => by
    have parts := CntS.AtMost.list xs (namedReads w) (fun x => x.cost / 8) fun x _ =>
      named_bound E absent x
    refine parts.mono ?_ ?_
    · rintro σ ⟨f,named,h⟩
      cases named with
      | item mem hf => exact ⟨_,mem,f,hf,h⟩
    · have := list_budget xs
      simp only [ReqVal.cost]
      omega
  | .bool _ | .num _ | .text _ | .rows _ | .ratio _ _ => by
    apply CntS.AtMost.none
    rintro σ ⟨f,hf,-⟩
    cases hf

variable {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal} {N cells : Nat}

private theorem demanded_factor (E : Demand.Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv)
    {ρ : Place} (h : Demands w ⟨Φ, .given l fb⟩ ρ) : ρ ∈ namedReads w rv := by
  have closed : ¬ w.Supplies Φ l := by
    rintro ⟨k,matchKey,op⟩
    have nz := req_noZero E.hyp.setup _ (by rw [hr]; simp)
    have no := absent k op
    rw [Key.eq_of_matches nz matchKey,hr] at no
    cases no
  have hread {T v f rs} (found : w.ctx.req (Φ.keyOf l) = some v)
      (hshape : Shape w.ctx Φ.instance.definition l T v) (hnamed : v.Names f)
      (unit : UnitReads w f rs) (mem : ρ ∈ rs) : ρ ∈ namedReads w rv := by
    cases hr.symm.trans found
    have good := Lemma.Link.RoomCount.shape_names_site hshape hnamed
    obtain ⟨d,D,e,site,defn,member⟩ := good
    exact ⟨f,hnamed,⟨d,D,e,site,defn,member⟩,unitReads_supPlace E site unit mem⟩
  cases h with
  | @unit f hf hw =>
    obtain ⟨F,k,fb',D,m,v,he,_,_,_,hshape,hnamed,source⟩ := hf
    cases he
    cases hr.symm.trans (source.resolve_right closed)
    have good := Lemma.Link.RoomCount.shape_names_site hshape hnamed
    obtain ⟨d,D,e,site,defn,member⟩ := good
    exact ⟨f,hnamed,⟨d,D,e,site,defn,member⟩,walk_supPlace site (fun _ hx => hx) E hw⟩
  | read h =>
    cases h with
    | step h hv mem =>
      cases h with
      | step h _ _ _ =>
        cases h with
        | givenBound ha _ => cases hb.symm.trans ha
        | givenSupplied _ _ _ found read =>
          obtain ⟨f,hshape,hnamed,rs,unit,mem⟩ := readsSup_unit E read hv ρ mem
          exact hread found hshape hnamed unit mem
        | givenFallback _ miss _ => cases hr.symm.trans miss
        | givenPresent => simp at mem
      | openReads _ _ _ op _ _ _ => exact (closed op).elim
      | supplied => simp at mem
      | keys hx => rcases hx with ⟨he,-⟩ | ⟨he,-⟩ <;> cases he
    | listOf h _ | body h _ _ => simp [Expr.bodyOp?] at h
    | pick h _ _ _ => simp [Expr.picksFrom?] at h
    | keyElem h _ _ _ | keyPlace h _ _ _ _ _ _ => rcases h with h | h <;> cases h
    | supplied _ _ _ found hshape hnamed unit mem => exact hread found hshape hnamed unit mem

/-- Distinct demands fit both the set of sites and the cost of the actual
supplied value, including units nested in ranges and lists. -/
theorem supplied_demands_of_cost (E : Demand.Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    (hN : w.rowLimit ≤ N) (hreq : ReqRowsIn w.ctx.req N) (cost : w.ctx.RequestCostWithin cells)
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv) :
    CntS.AtMost {ρ | Demands w ⟨Φ, .given l fb⟩ ρ}
      (min (supRd w.ctx.prog A N Φ.instance.definition l) (cells / 8)) := by
  rcases le_total (supRd w.ctx.prog A N Φ.instance.definition l) (cells / 8) with h | h
  · rw [min_eq_left h]
    exact supplied_demands_atMost E hN hreq hb hr
  rw [min_eq_right h]
  obtain ⟨ks,keys,sum⟩ := cost
  have entry := keys (Φ.keyOf l) (by rw [hr]; simp)
  have bound : ((w.ctx.req (Φ.keyOf l)).map ReqVal.cost).getD 0 ≤ cells :=
    (List.le_sum_of_mem (List.mem_map_of_mem entry)).trans sum
  simp only [hr,Option.map_some,Option.getD_some] at bound
  exact (named_bound E absent rv).mono (fun _ h => demanded_factor E absent hb hr h)
    (Nat.div_le_div_right bound)

/-- Every own read is one of the demands charged to the supplied value. -/
theorem supplied_reads_of_cost (E : Demand.Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    (hN : w.rowLimit ≤ N) (hreq : ReqRowsIn w.ctx.req N) (cost : w.ctx.RequestCostWithin cells)
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv) :
    CntS.AtMost {ρ | MayReadOwn w ⟨Φ, .given l fb⟩ ρ}
      (min (supRd w.ctx.prog A N Φ.instance.definition l) (cells / 8)) :=
  (supplied_demands_of_cost E absent hN hreq cost hb hr (fb := fb)).mono
    (fun _ h => Demands.read (Record.mayReadOwn_mayRead h)) le_rfl

end Lemma.Ir.Room.SuppliedSites
