module
public import Proofs.Query.RoomLedgerEntryPairOutputs
public import Proofs.Query.RoomLedgerGhost

/-! The places that can cause a retry at one occurrence, including the list
recalled by a binder at position zero and the walks of actual supplied units. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {π σ : Place} {o : Occ}
  {Φ : Frame} {c : Ctx} {es : List Entry}

theorem retryMult_le {n : Nat} (bound : AtMost {σ | RetryStop w π σ} n) :
    retryMult w π ≤ 1 + n := by
  obtain ⟨s,sub,card⟩ := bound
  have count := Set.ncard_le_ncard (t := (s : Set Place)) sub s.finite_toSet
  rw [Set.ncard_coe_finset] at count
  rw [retryMult, Nat.add_comm]
  exact Nat.add_le_add_left (count.trans card) _

/-- At a missing unbound given the only possible stop is the fallback.
The open unit walks belong to the separate global pass. -/
theorem retry_missing {l : Nat} {fb : Option Expr} (free : Φ.instance.argument l = none)
    (missing : w.ctx.req (Φ.keyOf l) = none) (stop : RetryStop w ⟨Φ,.given l fb⟩ σ) :
    ∃ e, fb = some e ∧ σ = ⟨Φ,e⟩ := by
  rcases stop.2 with (⟨own⟩ | ⟨key,walk⟩) | src
  · rcases given_read_cases missing own with ⟨t,ht,-⟩ | ⟨-,fallback⟩
    · cases free.symm.trans ht
    · exact fallback
  · obtain ⟨_,_,_,_,_,_,eq,_,_,_,_,_,_,req⟩ := key
    cases eq
    cases missing.symm.trans req
  · cases src with
    | fallback => exact ⟨_,rfl,rfl⟩
    | pickList h | picked h => cases h
    | bodyList h => cases h
    | keyList h => rcases h with h | h <;> cases h

theorem retry_given {l : Nat} {fb : Option Expr} (E : Demand.Env w A L)
    (rows : w.rowLimit ≤ L.rows) (req : ReqRowsIn w.ctx.req L.rows)
    (form : o.e = .given l fb) (defn : o.W.d = Φ.instance.definition) :
    retryMult w ⟨Φ,o.e⟩ ≤ o.runs w.ctx.prog A L.rows := by
  unfold Occ.runs
  rw [rrOne_given _ _ _ o form, form, defn]
  have dem : ∀ σ, RetryStop w ⟨Φ,.given l fb⟩ σ → Demands w ⟨Φ,.given l fb⟩ σ :=
    fun _ h => h.1.resolve_right (by simp [RecordJoin.elemList?])
  apply retryMult_le
  cases bound : Φ.instance.argument l with
  | some t => exact (SuppliedSites.bound_demands_atMost bound).mono dem (le_max_left ..)
  | none =>
    cases supplied : w.ctx.req (Φ.keyOf l) with
    | some v =>
      exact (SuppliedSites.supplied_demands_atMost E rows req bound supplied).mono dem (le_max_right ..)
    | none =>
      refine (AtMost.sub_one ?_).mono (fun _ h => h) (le_max_left ..)
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := retry_missing bound supplied hx
      obtain ⟨b,hb,rfl⟩ := retry_missing bound supplied hy
      cases ha.symm.trans hb
      rfl

/-- The extra recall of an unknown element uses the existing binder slot.
The pending elements of that list use the separate element allowance. -/
theorem retry_class {x : Expr} (ng : ∀ l fb, x ≠ .given l fb)
    (stop : RetryStop w ⟨Φ,x⟩ σ) : RC w Φ x σ := by
  rcases demE_non_given stop.1 (fun ⟨_,l,fb,h⟩ => ng l fb (Place.mk.inj h).2) with read | elem
  · exact read_class ng read
  obtain ⟨k,l,Ψ,op,eq,slot,rfl⟩ := RecordJoin.elemList?_spec elem
  exact .binder (t := .pending l Ψ) eq (by simp [Frame.binders,List.getElem?_map,slot]) (List.mem_singleton_self _)

theorem retry_size (w : World) (A : Annotations) (N : Nat) {m u : Nat} :
    retryMult w ⟨Φ,.sizeOf m u⟩ ≤ runsSize w.ctx.prog A N := by
  rw [runsSize_eq]
  apply retryMult_le (n := 1)
  refine (size_reads_atMost (w := w) (Φ := Φ) (m := m) (u := u)).mono ?_ le_rfl
  intro σ h
  exact (demE_non_given h.1 (by simp)).resolve_right (by simp [RecordJoin.elemList?])

theorem retry_site {C : Check} {os : List (Nat × Nat)} (F : FamWorld w A L)
    (E : Demand.Env w A L) (rows : w.rowLimit ≤ L.rows) (req : ReqRowsIn w.ctx.req L.rows)
    (site : Site w A Φ os o.e o.a C) (defn : o.W.d = Φ.instance.definition)
    (kids : (∀ l fb, o.e ≠ .given l fb) → ∀ i x, o.e.parts[i]? = some x →
      (o.e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ,x⟩ (o.kidW w.ctx.prog A L.rows i))
    (binder : ∀ k l Ψ op, o.e = .binder k → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
      AtMost (ElemPl w ⟨Ψ,l⟩) (o.W.ops.getD k Cnt.zero).el) :
    retryMult w ⟨Φ,o.e⟩ ≤ o.runs w.ctx.prog A L.rows := by
  by_cases given : ∃ l fb, o.e = .given l fb
  · obtain ⟨_,_,eq⟩ := given
    exact retry_given E rows req eq defn
  have ng := fun l fb h => given ⟨l,fb,h⟩
  exact retryMult_le ((classified_site F L.rows site ng (kids ng) binder).mono
    (fun _ h => retry_class ng h) le_rfl)

theorem retry_query_occ (setup : Setup c A L) (pos : PosOK (c.widening A L) A o Φ)
    (good : GoodF (c.widening A L) A Φ) (held : HoldF (CW (c.widening A L) A) Φ) :
    retryMult (c.widening A L) ⟨Φ,o.e⟩ ≤ o.runs c.prog A L.rows := by
  obtain ⟨d,Γ,ns,os,occ,ty,wide,-⟩ := pos
  have F := famW_widening setup
  have site : Site (c.widening A L) A Φ os o.e o.a :=
    ⟨⟨Γ,ns,d ▸ occ,ty⟩,good,legitA_of_cw held⟩
  refine retry_site F (env_widening setup) le_rfl setup.intake.2.2 site (wide o.a).d
    (fun ng => routeKids (conc := false) F L.rows (hN_of_reqRowsIn setup.intake.2.2) site ng
      (wide o.a) (fun h => by cases h)) ?_
  intro k l Ψ op eq slot
  simpa only [slotRead, ite_eq_left (firstSlot_lift slot)] using
    routeBinder F site (wide o.a) k l Ψ op eq slot

theorem retry_must_occ (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es)
    {fs : Finset Frame} (pos : ReceiverSite c A L es false fs o)
    (frame : liftFM (c.accepting A L) Φ ∈ fs) (good : GoodF (c.accepting A L) A Φ)
    (held : ForceFrame c A L es Φ) :
    retryMult (c.accepting A L) ⟨Φ,o.e⟩ ≤ o.runs c.prog A L.rows := by
  obtain ⟨Γ,ns,os,site,occ,ty,env,kids⟩ := entry_mixed_kids setup total pos frame good held
    (fun h => by cases h)
  refine retry_site (famW_accepting setup) (env_accepting setup) le_rfl
    (accepting_request_rows c A L) site (env o.a).d (fun _ => kids) ?_
  intro k l Ψ op form slot
  rcases held.selected.binds k _ slot with ⟨src,b,body,choice⟩ | selected
  · rcases choice with ⟨_,eq,-⟩ | ⟨n,bad,-⟩
    · obtain ⟨rfl,rfl⟩ := Thunk.pending.inj eq
      have rank := occ.ranked setup.planned.haccepted.hranked
      rw [form] at rank
      exact ((env o.a).ops k _ _ op _ b slot body (fun r hr => by
        have := Ranked.binder_inv rank hr
        unfold NotAboveP
        omega)).accepting.el
    · cases bad
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bad⟩ := selected
    cases bad

end Lemma.Link.QueryTop

