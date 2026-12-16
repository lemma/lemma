module
public import Proofs.Query.RoomLedgerGivenSite
public import Proofs.Query.RoomLedgerRetry
public import Proofs.Query.SearchRangeCapacity
public import Proofs.Room.RequestReads

/-! A given runs on the request at this entry. Missing inputs can expose
future unit walks in the dependency graph, but only their fallback can
suspend the local search. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.OutcomeReach Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {Φ : Ir.Frame} {l : Nat}
  {fb : Option Expr} {cells : Nat}

/-- A missing input forwards the fallback or the bound argument. At a supplied
key use the demand set, which is already restricted to that value. -/
noncomputable def requestGivenReads (w : World) (Φ : Ir.Frame) (l : Nat) (fb : Option Expr) : Nat :=
  if w.ctx.req (Φ.keyOf l) = none then 1 else asDem w ⟨Φ,.given l fb⟩

noncomputable def requestGivenStep (w : World) (Φ : Ir.Frame) (l : Nat) (fb : Option Expr) : Nat :=
  asT w ⟨Φ,.given l fb⟩ .pass * (7 + 5) + 2 * requestGivenReads w Φ l fb

noncomputable def requestGivenCap (P : Program) (A : Annotations) (N d l cells : Nat) : Nat :=
  max 1 (min (supRd P A N d l) (cells / 8))

theorem requestGivenSearch (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩) :
    SearchStatic w ⟨Φ,.given l fb⟩ (requestGivenReads w Φ l fb) 7 := by
  have full := given_search F.hyp reach
  unfold requestGivenReads
  split
  · rename_i missing
    refine { full with hCr := ?_ }
    intro R gs rep dem fs rs o path done
    obtain ⟨M,_,step,_⟩ := stepRes_done (kindOf_done done)
    rcases given_forward (w := w) (.inr missing) step with rfl | ⟨q,rfl,-⟩ <;> simp
  · exact full

theorem requestGivenStops (reach : Reached w A ⟨Φ,.given l fb⟩) :
    AtMost {σ | RetryStop w ⟨Φ,.given l fb⟩ σ} (requestGivenReads w Φ l fb) := by
  have dem : ∀ σ, RetryStop w ⟨Φ,.given l fb⟩ σ → Demands w ⟨Φ,.given l fb⟩ σ :=
    fun _ h => h.1.resolve_right (by simp [RecordJoin.elemList?])
  unfold requestGivenReads
  split
  · rename_i missing
    cases arg : Φ.instance.argument l with
    | some t => exact (SuppliedSites.bound_demands_atMost arg).mono dem le_rfl
    | none =>
      apply AtMost.sub_one
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := retry_missing arg missing hx
      obtain ⟨b,hb,rfl⟩ := retry_missing arg missing hy
      cases ha.symm.trans hb
      rfl
  · obtain ⟨_,_,E,_⟩ := QueryAStep.reached_hyp reach
    have fin := demands_finite E (reached_good reach)
    exact ⟨fin.toFinset, fun σ h => fin.mem_toFinset.mpr (dem σ h),
      (Set.ncard_eq_toFinset_card _ fin).symm.le⟩

theorem requestGivenAsked {gs : List Place} (reach : Reached w A ⟨Φ,.given l fb⟩)
    (nd : gs.Nodup) (own : ∀ σ ∈ gs, MayReadOwn w ⟨Φ,.given l fb⟩ σ) :
    gs.length ≤ requestGivenReads w Φ l fb := by
  obtain ⟨s,mem,card⟩ := requestGivenStops reach
  rw [← List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card (s := gs.toFinset) (t := s)
    (fun σ h => mem σ (retryStop_own (own σ (List.mem_toFinset.mp h))))).trans card

theorem requestGivenReads_le (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (cost : w.ctx.RequestCostWithin cells) :
    requestGivenReads w Φ l fb ≤ requestGivenCap w.ctx.prog A L.rows Φ.instance.definition l cells := by
  unfold requestGivenReads requestGivenCap
  split
  · exact le_max_left ..
  rename_i present
  obtain ⟨rv,hr⟩ := Option.ne_none_iff_exists'.mp present
  cases arg : Φ.instance.argument l with
  | some t =>
    exact (SuppliedSites.bound_demands_atMost (w := w) (fb := fb) arg).ncard.trans
      (le_max_left ..)
  | none =>
    have absent : ∀ k, w.Open k → w.ctx.req k = none := by
      obtain ⟨c,L',_,rfl | rfl⟩ := reached_setup reach
      · exact fun _ h => h.1
      · exact fun _ _ => rfl
    obtain ⟨_,_,E,_⟩ := QueryAStep.reached_hyp reach
    have rows : ReqRowsIn w.ctx.req L.rows := F.hyp.setup.intake.2.2
    exact (SuppliedSites.supplied_demands_of_cost E absent F.hyp.rows.le rows cost arg hr
      (fb := fb)).ncard.trans (le_max_right ..)

theorem requestGivenRetries (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (cost : w.ctx.RequestCostWithin cells) :
    retryMult w ⟨Φ,.given l fb⟩ ≤ 1 + requestGivenCap w.ctx.prog A L.rows Φ.instance.definition l cells :=
  (retryMult_le (requestGivenStops reach)).trans
    (Nat.add_le_add_left (requestGivenReads_le F reach cost) 1)

/-- The tree sees all possible witnesses of a forwarded argument, independently
of the request. A supplied search can add at most one node per demand. -/
theorem given_request_step_le {k : Cnt} (F : FamWorld w A L)
    (reach : Reached w A ⟨Φ,.given l fb⟩) (cost : w.ctx.RequestCostWithin cells)
    (count : CntOK w ⟨Φ,.given l fb⟩ k) :
    requestGivenStep w Φ l fb ≤ 50 + 12 * k.v +
      14 * requestGivenCap w.ctx.prog A L.rows Φ.instance.definition l cells := by
  have reads := requestGivenReads_le F reach cost
  unfold requestGivenStep
  by_cases forward : Φ.instance.argument l ≠ none ∨ w.ctx.req (Φ.keyOf l) = none
  · have := asT_given_one_read reach forward (given_leaves F reach forward count)
    omega
  push Not at forward
  obtain ⟨rv,hr⟩ := Option.ne_none_iff_exists'.mp forward.2
  have tree := asT_given_supplied reach (by rintro ⟨_,h,_⟩; cases h) forward.1 hr
  rw [requestGivenReads, ite_eq_right forward.2] at reads ⊢
  omega

open Lemma.Bytes Lemma.Proofs in
/-- The measured search fits the heap and all local counters even if a
missing input could expose additional units in a later request. -/
theorem requestGivenRoomAt {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {gs : List Place} {R : Place → ARec} {rr : eval.query.astep.ReadReps}
    {Ob : List RoomLedger.SObj} {budget : Nat}
    (reach : Reached w A ⟨Φ,.given l fb⟩)
    (cap : budget * bCell ≤ AddressWidth.w32.roomLimit)
    (wf : WfHeap ctx.program.exprs.nodes.val heap)
    (reps : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (dem : ∀ ρ ∈ gs, Demands w ⟨Φ,.given l fb⟩ ρ)
    (slots : gs.length ≤ AddressWidth.w32.roomLimit)
    (site : heap.cells.val.length + requestGivenStep w Φ l fb +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ budget) :
    let S := searchEnv ctx heap w R gs ⟨Φ,.given l fb⟩ (requestGivenReads w Φ l fb) 7 Ob
    let cap := heap.cells.val.length + S.T * (7 + 5) + unheld S.nodes heap Ob
    LoopRoom S cap rr ∧ cap ≤ budget := by
  let S := searchEnv ctx heap w R gs ⟨Φ,.given l fb⟩ (requestGivenReads w Φ l fb) 7 Ob
  obtain ⟨_,_,E,_⟩ := QueryAStep.reached_hyp reach
  have fin := demands_finite E (reached_good reach)
  have tree : S.T ≤ asT w ⟨Φ,.given l fb⟩ .pass :=
    searchEnv_T_le_asT _ _ wf reps records fin dem
  unfold requestGivenStep at site
  have limit : heap.cells.val.length + S.T * (7 + 5) +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ budget := by omega
  refine ⟨loopRoom_at (L := S) (π := ⟨Φ,.given l fb⟩)
    ((Nat.mul_le_mul_right _ limit).trans cap) rfl rfl rfl reps
    (le_refl _) ?_, limit⟩
  change gs.length + requestGivenReads w Φ l fb + 2 ≤ _
  have word : 4294967295 ≤ Aeneas.Std.Usize.max := by scalar_tac
  simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at cap slots
  omega

open Lemma.Bytes Lemma.Proofs in
theorem requestGivenRoom {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {gs : List Place} {R : Place → ARec} {rr : eval.query.astep.ReadReps}
    {Ob : List RoomLedger.SObj} {base : Nat}
    (reach : Reached w A ⟨Φ,.given l fb⟩)
    (admit : w.ctx.prog.queryRoom A L.rows cells base ≤ AddressWidth.w32.roomLimit)
    (wf : WfHeap ctx.program.exprs.nodes.val heap)
    (reps : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (own : ∀ ρ ∈ gs, MayReadOwn w ⟨Φ,.given l fb⟩ ρ)
    (site : heap.cells.val.length + requestGivenStep w Φ l fb +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ base + Hq w.ctx.prog A L.rows cells) :
    let S := searchEnv ctx heap w R gs ⟨Φ,.given l fb⟩ (requestGivenReads w Φ l fb) 7 Ob
    let cap := heap.cells.val.length + S.T * (7 + 5) + unheld S.nodes heap Ob
    LoopRoom S cap rr ∧ cap ≤ base + Hq w.ctx.prog A L.rows cells := by
  have cap := requestHeapCharge admit
  refine requestGivenRoomAt reach cap wf reps records
    (fun ρ h => Demands.read (Record.mayReadOwn_mayRead (own ρ h))) ?_ site
  have count := requestGivenAsked reach reps.1.2.1 own
  unfold requestGivenStep at site
  simp only [bCell] at cap
  omega

/-- The given branch of the site calculation. The request cap applies both
to the read term per leaf and to the charge for all retained reads. -/
noncomputable def requestGivenFrame (P : Program) (A : Annotations) (N cells : Nat)
    (o : Occ) (l : Nat) (b : Bool) (E : Room.Env) (result : Nat) : Nat :=
  let reads := requestGivenCap P A N E.d l cells
  Λ P A N b E o.e o.a * (s0 o.W o.e + 4 * reads + 4 * result) +
    3 * (5 + o.W.ops.length) * reads

noncomputable def requestGivenSite (P : Program) (A : Annotations) (N cells : Nat)
    (M : Memo) (o : Occ) (l : Nat) (original lifted : Ir.Frame) : Nat :=
  requestGivenFrame P A N cells o l true o.C (lenOf (M ⟨lifted,o.e⟩) + 1) +
    (16 + o.W.ops.length) +
    if Concrete original then 0 else requestGivenFrame P A N cells o l false o.W (len o.a)

private theorem requestGivenFrame_le (P : Program) (N : Nat) {o : Occ}
    (form : o.e = .given l fb) (b : Bool) (E : Room.Env) (result : Nat) :
    28 * (1 + (cntB P A N b E o.e o.a).v) + 4 * result +
      15 * requestGivenCap P A N E.d l cells ≤ requestGivenFrame P A N cells o l b E result := by
  let width := 1 + (cntB P A N b E o.e o.a).v
  let reads := requestGivenCap P A N E.d l cells
  have leaves : Λ P A N b E o.e o.a = width := by unfold width; rw [form]; rfl
  have base := Nat.mul_le_mul_left width (s0_ge o.W o.e)
  have length := Nat.le_mul_of_pos_left (4 * result) (show 0 < width by unfold width; omega)
  have keep := Nat.mul_le_mul_right reads (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
  dsimp only [requestGivenFrame]
  rw [leaves, Nat.mul_comm 28, Nat.mul_add width, Nat.mul_add width]
  change width * 28 + 4 * result + 15 * reads ≤
    width * s0 o.W o.e + width * (4 * reads) + width * (4 * result) + 3 * (5 + o.W.ops.length) * reads
  omega

variable {o : Occ} {M : Memo} {lifted : Ir.Frame} {families : Nat}

/-- A concrete frame uses its concrete environment. The extra abstract term
pays for a frame with a zero binder. Both charges include the helper calls. -/
theorem given_request_site (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (cost : w.ctx.RequestCostWithin cells) (count : families ≤ 2) (form : o.e = .given l fb)
    (defs : o.W.d = Φ.instance.definition ∧ (Concrete Φ → o.C.d = Φ.instance.definition))
    (counts : CntOK w ⟨Φ,.given l fb⟩ (cnt w.ctx.prog A L.rows o.W o.e o.a) ∧
      (Concrete Φ → CntOK w ⟨Φ,.given l fb⟩ (cntB w.ctx.prog A L.rows true o.C o.e o.a))) :
    families * (requestGivenStep w Φ l fb + helperAllowance w.ctx.prog A L.rows M o Φ lifted) ≤
      Cm * requestGivenSite w.ctx.prog A L.rows cells M o l Φ lifted := by
  let P := w.ctx.prog
  let N := L.rows
  have helper : helperAllowance P A N M o Φ lifted =
      6 + 2 * lenOf (M ⟨lifted,o.e⟩) + (15 + 2 * lenOf (M ⟨lifted,o.e⟩)) := by
    simp [helperAllowance,form,memberCells,cMember,findCharge,QueryWorld.findKind,Expr.IsGiven,cKey]
  have concrete := requestGivenFrame_le (A := A) (cells := cells) P N form true o.C
    (lenOf (M ⟨lifted,o.e⟩) + 1)
  have wide := requestGivenFrame_le (A := A) (cells := cells) P N form false o.W (len o.a)
  dsimp only [P,N] at concrete wide helper
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  rw [helper]
  simp only [requestGivenSite,Cm]
  split
  · rename_i h
    have step := given_request_step_le F reach cost (counts.2 h)
    rw [defs.2 h] at concrete
    omega
  · have step := given_request_step_le F reach cost counts.1
    unfold Room.cnt at step
    rw [defs.1] at wide
    omega

/-- All visits, including the successful return, at this site of one
isolated query or accepting traversal. -/
theorem given_request_runs (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (cost : w.ctx.RequestCostWithin cells) (count : families ≤ 2) (form : o.e = .given l fb)
    (defs : o.W.d = Φ.instance.definition ∧ (Concrete Φ → o.C.d = Φ.instance.definition))
    (counts : CntOK w ⟨Φ,.given l fb⟩ (cnt w.ctx.prog A L.rows o.W o.e o.a) ∧
      (Concrete Φ → CntOK w ⟨Φ,.given l fb⟩ (cntB w.ctx.prog A L.rows true o.C o.e o.a))) :
    families * (retryMult w ⟨Φ,.given l fb⟩ *
      (requestGivenStep w Φ l fb + helperAllowance w.ctx.prog A L.rows M o Φ lifted)) ≤
    Cm * ((1 + requestGivenCap w.ctx.prog A L.rows o.W.d l cells) *
      requestGivenSite w.ctx.prog A L.rows cells M o l Φ lifted) := by
  rw [Nat.mul_left_comm families, Nat.mul_left_comm Cm, defs.1]
  exact Nat.mul_le_mul (requestGivenRetries F reach cost)
    (given_request_site F reach cost count form defs counts)

/-- Over all frames, count the result length once per returned element
and the abstract term once per marked frame. The two environments can
have different definition indices. -/
theorem given_request_sum (P : Program) (A : Annotations) (N cells : Nat)
    (M : Memo) (o : Occ) (l : Nat) (S : Finset Ir.Frame) (frames : S.card ≤ o.F)
    (marked : (S.filter HasFirst).card ≤ o.sa)
    (result : ∑ Ψ ∈ S, lenOf (M ⟨Ψ,o.e⟩) ≤ o.a.total) :
    let rc := requestGivenCap P A N o.C.d l cells
    let wideReads := requestGivenCap P A N o.W.d l cells
    (∑ Ψ ∈ S, (requestGivenFrame P A N cells o l true o.C (lenOf (M ⟨Ψ,o.e⟩) + 1) +
      (16 + o.W.ops.length) +
      if HasFirst Ψ then requestGivenFrame P A N cells o l false o.W (len o.a) else 0)) ≤
    Λ P A N true o.C o.e o.a * (o.F * s0 o.W o.e + 4 * (o.F * rc) + 4 * (o.a.total + o.F)) +
    Λ P A N false o.W o.e o.a * o.sa * (s0 o.W o.e + 4 * wideReads + 4 * len o.a) +
    3 * (5 + o.W.ops.length) * (o.F * rc + o.sa * wideReads) + (16 + o.W.ops.length) * o.F := by
  intro rc wideReads
  let wide := requestGivenFrame P A N cells o l false o.W (len o.a)
  have mark : (∑ Ψ ∈ S, if HasFirst Ψ then wide else 0) =
      (S.filter HasFirst).card * wide := by simp [← Finset.sum_filter]
  rw [Finset.sum_add_distrib,mark]
  dsimp only [requestGivenFrame]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  refine LE.le.trans (b := Λ P A N true o.C o.e o.a *
    (o.F * s0 o.W o.e + 4 * (o.F * rc) + 4 * (o.a.total + o.F)) +
    3 * (5 + o.W.ops.length) * (o.F * rc) +
    (o.F * 16 + o.F * o.W.ops.length) + o.sa * wide) ?_ ?_
  · unfold rc
    gcongr
  · unfold wide requestGivenFrame rc wideReads
    exact le_of_eq (by ring)

end Lemma.Link.QueryTop
