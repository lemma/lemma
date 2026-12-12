module
public import Proofs.Query.RoomLedgerNameBinder
public import Proofs.Query.QueryAStepCover4
public import Proofs.Room.SuppliedSteps
public import Proofs.RankReads

/-! The places retained from one supplied step are on concrete paths.
The larger demand set used for search room includes abstract unit walks. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {c : Ctx} {π : Place}
  {Φ : Ir.Frame} {l : Nat} {fb : Option Expr} {Cr Cost : Place → Nat}

noncomputable def givenCr (w : World) (f : Place → Nat) (p : Place) : Nat :=
  if p.expr.IsGiven then asDem w p else f p

noncomputable def givenCost (f : Place → Nat) (p : Place) : Nat :=
  if p.expr.IsGiven then 7 else f p

/-- An application, a row member and a size all use the instance's empty
binder stack. The lift fixes each of these frames. -/
theorem supplied_frame (E : Demand.Env w A L)
    (openKey : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {f : Key × Nat × Nat × Int} (place : SupPlace w f π) :
    HoldF (CW w A) π.frame ∧ liftP π = π := by
  have held {k i rs} (walk : AInstanceAt w k i rs) (site : Sited w k) : HoldI (CW w A) i :=
    (hold_aInst (worldCheck_cw E openKey) E.ranked walk
      (fun r mem => ((chain_good E walk site).2.2.2 r mem).1)).1
  rcases place with ⟨_,_,_,_,p⟩ | ⟨_,_,_,_,walk,site,rfl⟩
  · rcases p with ⟨_,_,_,_,_,_,_,walk,site,_,rfl⟩ | ⟨_,_,_,_,_,_,_,walk,site,_,_,rfl⟩
    · exact ⟨(held walk site).frameOf _,rfl⟩
    · exact ⟨(held walk site).frame _,rfl⟩
  · exact ⟨(held walk site).sizeFrame,rfl⟩

/-- Count only the distinct reads of this step against the ordinary program
bound. No ancestor of a concrete factor can be a zero row. -/
theorem supplied_distinct (setup : Setup c A L) (rs : List Place)
    (good : ∀ q ∈ rs, GoodP (c.widening A L) A q)
    (places : ∀ q ∈ rs, (∃ f, SupPlace (c.widening A L) f q) ∧
      Segment.position 0 ∉ q.frame.instance.path) :
    rs.dedup.length ≤ longest := by
  let w := c.widening A L
  let s := rs.toFinset
  have E := env_widening setup
  have W := chWorld_widening setup
  have sg : ∀ q ∈ s, GoodP w A q := fun q h => good q (List.mem_toFinset.mp h)
  have both : ∀ q ∈ s, HoldF (CW w A) q.frame ∧ liftP q = q := by
    intro q h
    obtain ⟨f,place⟩ := (places q (List.mem_toFinset.mp h)).1
    exact supplied_frame E OutcomeChain.open_widening place
  have held := fun q h => (both q h).1
  have rows : ∀ d, (rowsS w A s d).card ≤ if c.prog.RequestRows A d then 2 * L.rows else 0 := by
    intro d
    apply rowsS_card setup rfl (firstMet_choice E (met := []) (by simp)) held
    intro j hj k lab eq
    obtain ⟨⟨q,hq,anc⟩,-⟩ := mem_instS.mp (Finset.mem_filter.mp hj).1
    obtain ⟨rest,path,-⟩ := ancL_prefix _ _ rfl j anc
    exact ((places q (List.mem_toFinset.mp hq)).2 (by rw [path,eq]; simp)).elim
  obtain ⟨instances,nodes⟩ := instS_count W setup held rows
    (within_world W E.hyp (instS w A s) (instS_defn s) (instS_instTyW sg))
  have inj : Set.InjOn liftP (s : Set Place) := by
    intro x hx y hy eq
    exact (both x hx).2.symm.trans (eq.trans (both y hy).2)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup rs),List.toFinset_dedup]
  apply LE.le.trans _ setup.planned.hlimit
  rw [← Set.ncard_coe_finset]
  apply room_le_bound _ _ _ (gMemo w A) (instS w A s) _ s.finite_toSet inj instances nodes
  intro q h
  have lp := lp_of_cw (held q h)
  have legit := legit_of_lp lp
  exact lift_cover_g setup.planned.haccepted.hshaped W L.rows (instS w A s) (sg q h) legit
    (zeroCh_of_legit (changes_widening setup) (OutcomeChain.goodP_frame (sg q h)) legit)
    (pin_of_lp lp) (instS_self h)

/-- A valid witness step reads the same places as its real step. Only
widening can have a supplied request at the original key. -/
theorem given_distinct {M : Memo} {rs : List Place} {o : Outcome}
    (reach : Reached w A ⟨Φ,.given l fb⟩) (good : ∀ q ∈ rs, GoodP w A q)
    (step : Step w.ctx M ⟨Φ,.given l fb⟩ rs o) (valid : Valid w M rs) :
    rs.dedup.length ≤ longest := by
  cases step with
  | givenBound _ force => exact rs.dedup_sublist.length_le.trans ((gvr_forces_len force).trans (by decide))
  | givenPresent | givenFallback => simp [longest]
  | givenSupplied _ _ _ req read =>
    obtain ⟨c,L,setup,world⟩ := reached_setup reach
    rcases world with rfl | rfl
    swap
    · simp [Ctx.accepting,Ctx.acceptingCh] at req
    have E := env_widening setup
    apply supplied_distinct setup rs good
    intro q mem
    obtain ⟨f,shape,named,us,unit,hq,pos⟩ := SuppliedSites.readsSup_unit_positive E read valid q mem
    obtain ⟨d,_,site,-⟩ := (RKP.shape_names shape named).1
    exact ⟨⟨f,unitReads_supPlace E site unit hq⟩,pos⟩

theorem given_search (H : TS.Hyp w A L) (reach : Reached w A ⟨Φ,.given l fb⟩) :
    SearchStatic w ⟨Φ,.given l fb⟩ (asDem w ⟨Φ,.given l fb⟩) 7 := by
  apply given_searchStatic reach
  intro R gs rep dem fs hr rs o step
  refine ⟨?_,pass_length H (reached_good reach) (by rintro ⟨_,h,_⟩; cases h)
    (by simp [Expr.IsSizeOf]) rep hr step⟩
  obtain ⟨wit,dom⟩ := node_wit hr
  have sub : rs ⊆ gs := by
    intro q mem
    obtain ⟨y,get⟩ := step_inMemo step q mem
    exact dom q y get
  obtain ⟨M,y,valid,real,-⟩ := witness_sound H R step (by trivial)
    (fun q mem => wit q (sub mem)) (fun q mem => rep q (sub mem))
  exact given_distinct reach (fun q mem => reached_good (reached_demand reach (dem q (sub mem))))
    real valid

theorem given_static (H : TS.Hyp w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr → ¬ Fam.nameBinder p.expr →
      ¬ p.expr.IsGiven → StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr)
    (nl : ¬ ListRule p.expr) (ni : ¬ Immediate p.expr) (nb : ¬ Fam.nameBinder p.expr) :
    StepStatic w A L.rows (givenCr w Cr) (givenCost Cost) (keyedCost w) p := by
  by_cases rule : p.expr.IsGiven
  · simp only [StepStatic,givenCr,givenCost,rule,↓reduceIte]
    obtain ⟨Ψ,x⟩ := p
    cases x <;> first | exact rule.elim | exact given_search H reach
  simpa only [StepStatic,givenCr,givenCost,rule,↓reduceIte] using other p reach ne ns nk nf nl ni nb rule

end Lemma.Link.QueryTop
