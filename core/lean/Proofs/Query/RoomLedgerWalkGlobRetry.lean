module
public import Proofs.Query.RoomLedgerWalkGlobReads
public import Proofs.Query.RoomCountS
public import Proofs.Query.RustCloseVisitInputL
public import Proofs.Query.RoomLedgerUniv
public import Proofs.Query.RoomLedgerWalkGlobEdges

/-! The room of the walks, route B, layer 5 (rw-run-5): **`World::global_reads` in the ledger**
(`global_reads_L`), the loop that retries `global_reads_of` after `ensure` (machine.rs `visit`,
world.rs `global_reads`), and the named premise `GlobLedger` of the close files from it
(`globLedger_holds`).

A turn of the loop is `global_reads_of_L`; an `Err` names a global demand `σ` that is not finished,
`ensure` finishes it (`ensure_runL`), and every previously finished slot stays finished. The count
of finished places increases strictly and is bounded by the length of the physical place vector. The edges of every `Globals` start at the empty key or at a
root of the table: on a hit of the memo by the clause of `GlobalsMemo`, on a walk by `EdgeRoot`.

The room of the walk (`Ins + Gst + 2 S + 4`) is the planner's: `Ins * bUsize`, `Gst * bGlobalStep`
are entries of `queryRoom` and `4 S + 2 ≤ roomCap` (`four_S_le_roomCap`), so the room follows from
`queryRoom ≤ roomCap` (`walk_room_of_queryRoom`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.RoomLedger Lemma.Ir.Room
  Lemma.Link.RoomCount Lemma.Link.QueryMust

/-! ## The room of the walk from the planner -/

/-- **The room of a global walk** (`global_walk_L`, `global_reads_of_L`) from the planner's
acceptance: the instances (`Ins * bUsize`) and the steps (`Gst * bGlobalStep`) are entries of
`queryRoom`, and `4 S + 2 ≤ roomCap`. -/
theorem walk_room_of_queryRoom {P : Program} {A : Annotations} {N : Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (h : P.queryRoom A N ≤ roomCap) :
    Ins P A N + Gst P A N + 2 * S P A N + 4 ≤ Usize.max := by
  have hS := four_S_le_roomCap h
  have hI : Ins P A N * bUsize ≤ P.queryRoom A N := by
    unfold Program.queryRoom; apply le_foldr_max; simp
  have hG : Gst P A N * bGlobalStep ≤ P.queryRoom A N := by
    unfold Program.queryRoom; apply le_foldr_max; simp
  unfold bUsize bGlobalStep at *
  unfold roomCap at *
  rw [h64]
  omega

/-- The room of a global walk from a plan (`Planned`). -/
theorem walk_room_of_planned {P : Program} {A : Annotations} {L : Limits} (hp : Planned P A L)
    (h64 : Usize.max = 2 ^ 64 - 1) :
    Ins P A L.rows + Gst P A L.rows + 2 * S P A L.rows + 4 ≤ Usize.max :=
  walk_room_of_queryRoom h64 hp.hroom

/-! ## The cover of the walks over fewer tables -/

/-- **The cover of the walks holds over fewer tables**: `WalkGCover` reads its tables only as a
premise. -/
theorem walkGCover_mono {P : Program} {A : Annotations} {N : Nat}
    {U : Univ} {w : World} {d l : Nat} {G G' : List Key → Prop}
    (hGG : ∀ T, G T → G' T) {units : List (Usize × Usize × Usize)}
    {old} (h : WalkGCover P A N U w d l G' units old) : WalkGCover P A N U w d l G units old := by
  refine ⟨fun t valid => h.1 t (hGG _ valid),?_⟩
  intro T' I hG hwi hrf
  obtain ⟨h1, h2, h3⟩ := h.2 T' I (hGG _ hG) hwi hrf
  exact ⟨h1, h2, fun T'' J rs hG2 hai hs hst => h3 T'' J rs (hGG _ hG2) hai hs hst⟩

/-- **The instance part of `WalkGCover` from the universe of the run**: every canonical instance
the walk meets under a table `T'` of `G` is one of `CI T'` and the places it demands or
reads belong to the universe. Its cover follows from `UnivRun.glob` (`globObjs w A (CI T') (Xr T') pb ⊆
U.robj T'`) and `globInstCoverAt_of`. The prefixes of the key (`ZCover`) and the children
(`ChildrenCover`) are taken as given. -/
theorem walkGCover_of_univRun {A : Annotations} {L : Limits} {w : World} (E : Demand.Env w A L)
    {P : Program} {N : Nat} {U : Univ} {M : Memo}
    {atOf : Key → ReadAt} {ks : List Key} {Xr : List Key → Finset Key}
    {CI : List Key → Finset Instance} {pb : Key → Nat}
    (hU : QueryClose.UnivRun U w A M atOf ks Xr CI pb) {d l : Nat}
    {G : List Key → Prop} {units : List (Usize × Usize × Usize)}
    {old} (fund : ∀ t, G t → GlobalFunds P A N w units t old)
    (hCI : ∀ T' I, G T' → WalkInst w I → RootsFirst w T' I.path → I ∈ CI T')
    (hZ : ∀ T' I, G T' → WalkInst w I → RootsFirst w T' I.path → ZCover U T' I.path)
    (hC : ∀ T' I, G T' → WalkInst w I → RootsFirst w T' I.path →
      ChildrenCover P A N U w d l G I.path) :
    WalkGCover P A N U w d l G units old := ⟨fund,fun T' I hG hwi hrf =>
  ⟨fun s paid => globInstCoverAt_of (U := {U with places := s}) E (hU.glob T') (hCI T' I hG hwi hrf) paid,
    hZ T' I hG hwi hrf, hC T' I hG hwi hrf⟩⟩

/-! ## `World::global_reads` -/

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {wid : Bool}

/-- The loop of `global_reads` is the retry loop of `global_reads_of`. -/
theorem global_reads_loop_eq (W : eval.query.world.World) (heap : eval.heap.Heap) (d l : Usize) :
    eval.query.world.World.global_reads_loop W heap d l none =
      loop (retryBody (fun W' heap' => eval.query.world.World.global_reads_of W' heap' d l))
        (W, heap, none) := by
  unfold eval.query.world.World.global_reads_loop
  congr 1
  funext x
  obtain ⟨a, b, c⟩ := x
  unfold eval.query.world.World.global_reads_loop.body retryBody
  cases c
  · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    congr 1
    funext y
    obtain ⟨r, s1, h1⟩ := y
    cases r <;> rfl
  · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- What `global_reads` gives in the ledger (the post of `GlobLedger`) for the `Globals` `g` over
the table `ps'` and the roots met `T'`. -/
def GReadsOk (w : World) (d l : Nat) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (g : eval.query.world.Globals) : Prop :=
  ∃ P Es, GlobalsRep heap g P Es ∧ EdgesWf w Es ∧ PlacesWf w ps T P Es ∧ EdgesFirstMet w T Es ∧
    (∀ ρ, GlobalRead w d l ρ ↔ GlobalsHold ps P Es ρ) ∧ (∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T) ∧
    Es.Nodup ∧ ∀ e ∈ Es, ∃ d' l', GlobalRootAt w d' l' T (e.1 ++ e.2.1)

/-- Old slots keep their exact index. A new slot either has a direct walk origin
or was first allocated by a fixed-leaf turn while servicing an actual retry. -/
def GlobalRunSlots (nodes : List ir.program.Node) (w : World) (d l : Nat) (old out : List Place) (T : List Key) : Prop :=
  ∀ (i : Nat) π, out[i]? = some π → old[i]? = some π ∨ MemberWalkSlot w d l T π ∨
    GlobalRetrySlot nodes w d l T out i π

theorem GlobalRunSlots.walk {nodes w d l old mid out T T'}
    (prev : GlobalRunSlots nodes w d l old mid T) (pre : T <+: T') (indices : mid <+: out)
    (walk : ∀ (i : Nat) π, out[i]? = some π → mid[i]? = some π ∨
      mid.length ≤ i ∧ MemberWalkSlot w d l T' π ∧ (GlobalDem w d l π ∨ GlobalRead w d l π)) : GlobalRunSlots nodes w d l old out T' := by
  intro i π h
  rcases walk i π h with was | fresh
  · rcases prev i π was with first | ⟨units,size,slot⟩ | retry
    · exact .inl first
    · exact .inr (.inl ⟨units,size,slot.extend pre⟩)
    · exact .inr (.inr (retry.extend pre indices))
  · exact .inr (.inl fresh.2.1)

/-- Physical places already finished, including the ones inherited at entry. -/
noncomputable def finishedSlots (W : eval.query.world.World) (ps : List Place) : Finset Place :=
  ps.toFinset.filter (IsFin W ps)

theorem mem_finishedSlots {W ps π} : π ∈ finishedSlots W ps ↔ IsFin W ps π := by
  simp only [finishedSlots,Finset.mem_filter,List.mem_toFinset]
  exact ⟨And.right,fun fin => ⟨List.mem_of_getElem? fin.choose_spec.1,fin⟩⟩

theorem finishedSlots_mono {W W' ps out} (keep : ∀ i : Nat, W.finished.val[i]? = some true →
    W'.finished.val[i]? = some true) (pre : ps <+: out) :
    finishedSlots W ps ⊆ finishedSlots W' out :=
  fun _ mem => mem_finishedSlots.mpr (isFin_mono keep pre (mem_finishedSlots.mp mem))

theorem finishedSlots_bound {nodes heap W w wid ps T} (rep : WorldRep nodes heap W w wid ps T) :
    (finishedSlots W ps).card ≤ Usize.max :=
  (Finset.card_filter_le ..).trans ((List.toFinset_card_le ps).trans
    (rep.table.1.length_eq ▸ W.table.places.property))

/-- The invariant of the loop of `global_reads` in the ledger: a step of the world of the run from
the start; with no `Globals` yet, the ghost is one more than the physical capacity less the number of
finished places; with one, the ghost is `0` and the `Globals` is right. -/
def GReadsInvL (prior : List Key → List Place → Prop) (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (d l : Usize) (ni ng : Nat) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (x : eval.query.world.World × eval.heap.Heap × Option eval.query.world.Globals) (n : Nat) :
    Prop :=
  ∃ ps T, MStepL nodes Λ ctx w wid G W0 heap0 ps0 T0 x.1 x.2.1 ps T .physical ∧
    GlobalRunSlots nodes w d.val l.val ps0 ps T ∧
    Attempts w ni ng (Pid Λ.P Λ.A Λ.N) d l W0 heap0 x.1 x.2.1 x.2.2 ∧
    match x.2.2 with
    | none => prior T ps ∧ n = Usize.max - (finishedSlots x.1 ps).card + 1
    | some g => n = 0 ∧ AttemptSlots prior w d.val l.val T ps ∧ GReadsOk w d.val l.val x.2.1 ps T g

/-- The outstanding operand is a fixed leaf in each of the three suspension branches.
Ensuring it returns to the tour's table, including when a class walk retried internally. -/
theorem GlobalWalkNeed.fixedOperand {d l T σ A' L} (E : Demand.Env w A' L)
    (need : GlobalWalkNeed w d l T σ) : LeafW w σ ∧ RootsFirst w T (Place.path σ) := by
  have leaf : LeafW w σ := by
    obtain ⟨f, ⟨D, m, rv, _, _, shape, named⟩, operand⟩ := need.demand
    obtain ⟨dd, e, site, _⟩ := shape_names_site shape named
    exact (walk_props E (toUnit_keys site) operand).2.1
  cases need with
  | classRoot root operand => exact globalClassOperand E root operand
  | application caller roots operand dem =>
    obtain ⟨_, _, _, rfl⟩ := operand
    exact ⟨leaf,roots⟩
  | row caller roots operand dem =>
    obtain ⟨D, m, hD, hm, read, rfl | ⟨e, F, pending, rfl⟩⟩ := operand
    · exact ⟨leaf,roots⟩
    · obtain ⟨rs, atI⟩ := caller.1
      exact (walk_elem_ready E atI hD hm read pending).elim

/-- The suspended class uses its own next-root reservation through the actual ensure.
Both other suspensions keep their caller's table and every physical index. -/
theorem GlobalWalkNeed.retry {d l T σ A' L} (E : Demand.Env w A' L)
    (need : GlobalWalkNeed w d l T σ) {G W heap ps W' heap' ps' T' id}
    (present : σ ∈ ps)
    (ensured : EnsuredStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' id σ .physical) :
    T' = T ∧ ∀ (i : Nat) π, ps[i]? = some π → ps'[i]? = some π := by
  cases need with
  | @classRoot R root operand =>
    obtain ⟨leaf,fixed⟩ := globalClassOperand E root operand
    have reserved : PrefixSlots G (fun _ π => π ∈ ps) (ins w T R) ps := fun _ _ _ _ mem => mem
    exact ⟨ensured.globalClassRetry E root operand,
      (ensured.control.reservation E present leaf fixed reserved).2⟩
  | application caller roots operand dem =>
    obtain ⟨leaf,fixed⟩ := GlobalWalkNeed.fixedOperand E (.application caller roots operand dem)
    exact ⟨ensured.control.fixedLeaf leaf fixed,fun _ _ => getElem?_of_prefix ensured.pre⟩
  | row caller roots operand dem =>
    obtain ⟨leaf,fixed⟩ := GlobalWalkNeed.fixedOperand E (.row caller roots operand dem)
    exact ⟨ensured.control.fixedLeaf leaf fixed,fun _ _ => getElem?_of_prefix ensured.pre⟩

/-- **`World::global_reads` in the ledger** (the call of `Machine::visit`, machine.rs 356): from a
world of the run over the tables `G`, the global demands of the member asked for and right in the
ledger, a step of the world of the run with the `Globals` of the global reads of the member, its
edges from the empty key or roots of the table. The loop retries `global_reads_of_L` after
`ensure_runL`; each retry finishes a fresh place, keeping all earlier finishes. Static premises: those
of `global_reads_of_L`. -/
theorem global_reads_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    (plan : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap)
    {r : Key → Option ReqVal} (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hrr : ReqRowsIn r L.rows)
    (hc : WCtx nodes ctx w) (hpr : WfProgram ctx.program)
    (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwann : WfAnnotations ctx.annotations) (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hReach : wid = true → WorldCheck w A' (Reach w))
    (hAR : Annotations.Representable w.ctx.prog w.ctx.ann) (hH : w.ctx.prog.HnfRoom w.ctx.ann)
    (hroot : ∀ T, SObj.inst (.mk w.ctx.prog.root [] []) ∈ Λ.U.obj ∨
      SObj.inst (.mk w.ctx.prog.root [] []) ∈ Λ.U.robj T)
    (hroomG : Ins w.ctx.prog A' L.rows + Gst w.ctx.prog A' L.rows + 2 * S Λ.P Λ.A Λ.N + 4 ≤
      Usize.max)
    {G : List Key → Prop} {Ask : List Key → Place → Prop} (hGM : ∀ T', G T' → GoodMet w T')
    {d l : Usize} {Dd : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d.val]? = some Dd) (hm : Dd.member l.val = some m)
    (hGc : ∀ T' R, G T' → GlobalRootAt w d.val l.val T' R → G (ins w T' R))
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hcov : ∀ {Wx heapx slots tableAtAttempt}, MWorldL nodes Λ ctx w wid G Wx heapx slots tableAtAttempt .physical →
      T <+: tableAtAttempt → ps <+: slots → GlobalRunSlots nodes w d.val l.val ps slots tableAtAttempt →
      ∀ units : List (Usize × Usize × Usize), units.map vals3 =
      (if NUGate w.ctx.prog w.ctx.ann d.val l.val then
        nameableUnits w.ctx.prog w.ctx.ann d.val l.val else []) →
      WalkGCover Λ.P Λ.A Λ.N Λ.U w d.val l.val (fun t => G t ∧ tableAtAttempt <+: t) units slots)
    {inv : List Key → List Place → Prop} (hens : ResumeGlobal inv nodes Λ ctx w wid G Ask d.val l.val)
    (hask : ∀ T' σ, G T' → GlobalDem w d.val l.val σ → Ask T' σ)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T .physical) (initial : inv T ps) :
    eval.query.world.World.global_reads W heap d l ⦃ res => ∃ ps' T',
      MStepL nodes Λ ctx w wid G W heap ps T res.2.1 res.2.2 ps' T' .physical ∧
      AttemptSlots inv w d.val l.val T' ps' ∧ GlobalRunSlots nodes w d.val l.val ps ps' T' ∧
      Attempts w (Ins w.ctx.prog A' L.rows) (Gst w.ctx.prog A' L.rows) (Pid Λ.P Λ.A Λ.N) d l W heap
        res.2.1 res.2.2 (some res.1) ∧ GReadsOk w d.val l.val res.2.2 ps' T' res.1 ⦄ := by
  unfold eval.query.world.World.global_reads
  rw [global_reads_loop_eq]
  refine spec_bind (loop_ghost (r := (· < ·)) wellFounded_lt
    (GReadsInvL inv nodes Λ ctx w wid G d l
      (Ins w.ctx.prog A' L.rows) (Gst w.ctx.prog A' L.rows) W heap ps T)
    (fun z => ∃ W' heap' g ps' T', z = tup W' (heap', some g) ∧
      MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' .physical ∧ AttemptSlots inv w d.val l.val T' ps' ∧ GlobalRunSlots nodes w d.val l.val ps ps' T' ∧
        Attempts w (Ins w.ctx.prog A' L.rows) (Gst w.ctx.prog A' L.rows) (Pid Λ.P Λ.A Λ.N) d l W heap
          W' heap' (some g) ∧ GReadsOk w d.val l.val heap' ps' T' g)
    _ (fun x n hx => ?_) (Usize.max - (finishedSlots W ps).card + 1) _
    ⟨ps, T, MStepL.refl hM, fun _ _ h => .inl h, .start, initial, rfl⟩) ?_
  · obtain ⟨Wx, heapx, out⟩ := x
    obtain ⟨psx, Tx, hS, prior, calls, hx⟩ := hx
    unfold retryBody
    dsimp only at hx hS ⊢
    cases out with
    | some g =>
      obtain ⟨-, last, hg⟩ := hx
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨Wx, heapx, g, psx, Tx, rfl, hS, last, prior, calls, hg⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      obtain ⟨before,hx⟩ := hx
      have hMx := hS.stateL
      have input : MWorldL nodes Λ ctx w wid (fun t => G t ∧ Tx <+: t) Wx heapx psx Tx .physical :=
        {hMx with run := ⟨hMx.run,List.prefix_refl _⟩}
      obtain ⟨⟨res,W1,heap1⟩,attempt,produced,ps1,T1,atPrefix,walkSlots,hok,herr⟩ :=
        spec_imp_exists (global_reads_of_L E plan hrq hrr hc hpr hann hwann hnodes
          (fun t ok => hGM t ok.1) hReach hAR hH hroot hD hm
          (fun t R ok root => ⟨hGc t R ok.1 root,ok.2.trans (ins_prefix ..)⟩)
          (hcov hMx hS.tpre hS.pre prior) hroomG input)
      have hS1 : MStepL nodes Λ ctx w wid G Wx heapx psx Tx W1 heap1 ps1 T1 .physical :=
        {atPrefix with state := {atPrefix.state with run := atPrefix.state.run.1}}
      rw [attempt,bind_ok]
      dsimp only at hS1 hok herr
      have last : AttemptSlots inv w d.val l.val T1 ps1 := ⟨psx,hS1.pre,⟨Tx,hS1.tpre,before⟩,walkSlots⟩
      have inputMemo : MemoState w Wx heapx := ⟨psx,Tx,hMx.rep.globals⟩
      have outputMemo : MemoState w W1 heap1 := ⟨ps1,T1,hS1.stateL.rep.globals⟩
      have slots := prior.walk hS1.tpre hS1.pre walkSlots
      cases res with
      | Ok g =>
        show (ok (cont (W1, heap1, some g)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨0, ⟨ps1, T1, hS.trans hS1, slots,
          .finish calls (hMx.hctx.trans hM.hctx.symm) attempt ⟨produced,inputMemo,outputMemo⟩, rfl, last, hok g rfl⟩, by omega⟩
      | Err q =>
        obtain ⟨σ, hσ, need, hun⟩ := herr q rfl
        have hdem := need.demand
        have hM1 := hS1.stateL
        obtain ⟨⟨i,W2,heap2⟩,ensured,ps2,T2,hS2,trace,restart,hi2,hf2⟩ :=
          spec_imp_exists (hens hM1 last hσ need hun (hask T1 σ hM1.run hdem))
        simp only [Std.uncurry_apply_pair,ensured,bind_ok]
        dsimp only at hS2 hi2 hf2
        show (ok (cont (W2, heap2, none)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        obtain ⟨same,keepIndex⟩ := need.retry E hun.mem hS2
        subst T2
        have ensuredSlots : GlobalRunSlots nodes w d.val l.val ps ps2 T1 := by
          intro j π atSlot
          by_cases old : j < ps1.length
          · have atOld := List.getElem?_eq_getElem old
            have priorSlot := slots j π (atOld.trans ((keepIndex _ _ atOld).symm.trans atSlot))
            exact priorSlot.imp_right (fun origin => origin.imp_right (·.extend (List.prefix_refl _) hS2.pre))
          · obtain ⟨leaf,fixed⟩ := need.fixedOperand E
            exact .inr (.inr ⟨T1,ps2,List.prefix_refl _,List.prefix_refl _,
              d,l,Wx,heapx,W1,heap1,W2,heap2,q,i,σ,ps1,wid,rfl,rfl,attempt,ensured,
              hσ,need,hun,hM1.rep,hS2.stateL.rep,Nat.le_of_not_gt old,atSlot,
              hS2.control.fixedSlot E hun.mem leaf fixed (Nat.le_of_not_gt old) atSlot⟩)
        have hfin : IsFin W2 ps2 σ := ⟨i.val, hi2, hf2⟩
        have hnf : ¬ IsFin W1 ps1 σ := by
          rintro ⟨j, hj, hjf⟩
          rw [hun j hj] at hjf
          cases hjf
        have more : finishedSlots W1 ps1 ⊂ finishedSlots W2 ps2 :=
          ⟨finishedSlots_mono hS2.keeps.1 hS2.pre,fun sub =>
            hnf (mem_finishedSlots.mp (sub (mem_finishedSlots.mpr hfin)))⟩
        have hlt := Finset.card_lt_card more
        have hle := Finset.card_le_card (finishedSlots_mono (W' := W1) hS1.keeps.1 hS1.pre)
        have cap := finishedSlots_bound hS2.stateL.rep
        refine ⟨Usize.max - (finishedSlots W2 ps2).card + 1, ⟨ps2, _, (hS.trans hS1).trans hS2.toMStepL, ensuredSlots,
            .retry calls (hMx.hctx.trans hM.hctx.symm) attempt ⟨produced,inputMemo,outputMemo⟩ ensured hS2.trail.memo trace, restart, rfl⟩, ?_⟩
        rw [hx]
        omega
  · rintro _ ⟨W', heap', g, ps', T', rfl, hS', last, slots, calls, hg⟩
    show (ok (g, _, heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps', T', hS', last, slots, calls, hg⟩

/-! ## The named premise `GlobLedger` -/

/-- **The roots a global walk meets under a table are roots reached charged against it** (the
named premise of `globLedger_holds` for the edges, rw-run-6): every root `GlobalRootAt` names
under a table whose roots are first met is in `U.reached T`. `canonical_child` hands every such
root to `class_root`, whose `root_reached` puts it in the table `reached`, and `RootCover` already
asks `R ∈ U.reached T` of it (`ChildRootCover`). With `UnivRun.reached` (`U.reached T = Xr T`) it is
a condition on the choice of `Xr T` (rw-run-6, job 3). -/
def GlobRootsReached (Λ : Ledg) (w : World) : Prop :=
  ∀ (d l : Nat) (T : List Key) (R : Key), GoodMet w T → GlobalRootAt w d l T R →
    R ∈ Λ.U.reached T

/-- **The canonical places of the global reads of a member are at most `Dc`** (the named premise
of `globLedger_holds` for the places, rw-run-6, for LC): under a table whose roots are first met,
the places whose roots are the first of the table with their keys (`RootsFirst`) and whose
innermost root swapped for some root is a global read of the member `l` of `d` lie in a set of at
most `Dc` places. These are exactly what `PlacesWf` and `GlobalsHold` say of the places of a
`Globals` (`places_length_le`). -/
def GlobPlacesFin (Λ : Ledg) (w : World) : Prop :=
  ∀ (d l : Nat) (T : List Key), GoodMet w T → ∃ s : Finset Place, s.card ≤ Room.Dc Λ.P Λ.A Λ.N ∧
    ∀ (π : Place) (n : Nat) (C : Key), RootsFirst w T (Place.path π) →
      Innermost (Place.path π) n → GlobalRead w d l (rP (swapK ((Place.path π).take n) C) π) →
      π ∈ s

/-- **Distinct ids of distinct places of a table, each a place of `s`, are at most `s.card`.** -/
theorem ids_length_le {ps : List Place} (hn : ps.Nodup) {P : List Nat} (hP : P.Nodup)
    {s : Finset Place} (h : ∀ x ∈ P, ∃ π ∈ s, ps[x]? = some π) : P.length ≤ s.card := by
  have hmn : (P.map fun x => ps[x]?).Nodup := by
    refine hP.map_on fun x hx y hy hxy => ?_
    obtain ⟨π, -, hπ⟩ := h x hx
    obtain ⟨hxl, -⟩ := List.getElem?_eq_some_iff.mp hπ
    exact (hn.getElem?_inj hxl).mp hxy
  have hsub : (P.map fun x => ps[x]?).toFinset ⊆ s.image some := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    obtain ⟨π, hπs, hπ⟩ := h x hx
    rw [hπ]
    exact Finset.mem_image_of_mem _ hπs
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup hmn, List.length_map] at this
  exact this

/-- Count the distinct edges and place ids at the table returned by this call. -/
theorem glob_counts_at {A : Annotations} {L : Limits} (E : Demand.Env w A L) {G : List Key → Prop}
    (hGM : ∀ T', G T' → GoodMet w T') (hRR : GlobRootsReached Λ w)
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {T T' : List Key} (hS : MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' .physical) {d l : Nat}
    {g : eval.query.world.Globals} (hg : GReadsOk w d l heap' ps' T' g)
    (hcover : ∀ P Es, EdgesWf w Es → PlacesWf w ps' T' P Es →
      (∀ τ, GlobalsHold ps' P Es τ → GlobalRead w d l τ) →
      ∃ s : Finset Place, s.card ≤ Room.Dc Λ.P Λ.A Λ.N ∧ ∀ x ∈ P, ∃ π ∈ s, ps'[x]? = some π) :
    ∀ P Es, GlobalsRep heap' g P Es →
      Es.length ≤ Room.Sw Λ.P Λ.A Λ.N ∧ P.length ≤ Room.Dc Λ.P Λ.A Λ.N := by
  intro P' Es' hR'
  obtain ⟨P, Es, hR, hEw, hPw, hEF, hiff, -, hn, hgl⟩ := hg
  have hM := hS.stateL
  have hGT : GoodMet w T' := hGM _ hM.run
  obtain ⟨⟨rs, ob, eg, hl, -⟩,_⟩ := hM.led
  have eE : Es' = Es := forall₂_fun (fun _ _ _ h h' => Prod.ext (Lists.pathFun h.1 _ h'.1)
    (Prod.ext (Lists.pathFun h.2.1 _ h'.2.1) (Lists.pathFun h.2.2 _ h'.2.2))) hR'.2 hR.2
  have eP : P' = P := hR'.1.1.symm.trans hR.1.1
  subst eE eP
  refine ⟨?_, ?_⟩
  · have hle := edges_length_le E hEw hEF hn (S := Λ.U.reached T') fun e he => by
      obtain ⟨d', l', h⟩ := hgl e he
      exact hRR d' l' T' _ hGT h
    exact hle.trans (hl.ledger.reachedCard.trans hM.ok.fits.reached)
  · obtain ⟨s, hs, hmem⟩ := hcover P' Es' hEw hPw (fun τ => (hiff τ).mpr)
    exact (ids_length_le hl.ledger.psNodup hR.1.2.1 hmem).trans hs

/-- **The counts of a `Globals` that `global_reads` returns** (the last two clauses of
`GlobLedger`, rd-run-25), from what `GReadsOk` gives at the world after the call: its edges are
distinct, each fixed by the root it reaches (`edges_length_le`), a root a global walk meets, so a
root reached charged against the table (`GlobRootsReached`), at most `rmax ≤ Sw` of them
(`LedgerInv.reachedCard`, `UnivFits.reached`); its places are distinct ids of distinct places of
the table (`IdSetRep`, `LedgerInv.psNodup`), each the canonical place of a global read of the
member (`PlacesWf`, `GlobalsHold`), at most `Dc` of them (`GlobPlacesFin`). -/
theorem glob_counts {A : Annotations} {L : Limits} (E : Demand.Env w A L) {G : List Key → Prop}
    (hGM : ∀ T', G T' → GoodMet w T') (hRR : GlobRootsReached Λ w) (hPl : GlobPlacesFin Λ w)
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {T T' : List Key} (hS : MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' .physical) {d l : Nat}
    {g : eval.query.world.Globals} (hg : GReadsOk w d l heap' ps' T' g) :
    ∀ P Es, GlobalsRep heap' g P Es →
      Es.length ≤ Room.Sw Λ.P Λ.A Λ.N ∧ P.length ≤ Room.Dc Λ.P Λ.A Λ.N := by
  apply glob_counts_at E hGM hRR hS hg
  intro P Es _ hPw hreads
  obtain ⟨s, hs, hmem⟩ := hPl d l T' (hGM _ hS.stateL.run)
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨π, n, C, hπ, hrf, hin, hsp⟩ := hPw x hx
  exact ⟨π, hmem π n C hrf hin (hreads _ ⟨x, hx, π, n, C, hπ, hin, hsp, rfl⟩), hπ⟩

/-- **`GlobLedger` holds** (the premise of `visit_global_specL`, every call of `global_reads` that
`Machine::visit` makes, machine.rs 356, with its retry loop): from the static premises of
`global_reads_of_L`, the cover of the walks over every table whose roots are first met (`GoodMet`;
every table of a `GlobLedger` call is one), the ledger of the program, annotations and rows of the
walk (`hΛ`), the planner's room (`queryRoom ≤ roomCap`, `walk_room_of_queryRoom`), and for the
counts of the `Globals` returned (`glob_counts`) the roots the global walks meet charged against
the tables (`GlobRootsReached`) and the canonical places of the global reads at most `Dc`
(`GlobPlacesFin`, for LC). -/
theorem globLedger_holds {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {r : Key → Option ReqVal} (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hrr : ReqRowsIn r L.rows)
    (hc : WCtx nodes ctx w) (hpr : WfProgram ctx.program)
    (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwann : WfAnnotations ctx.annotations) (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hReach : wid = true → WorldCheck w A' (Reach w))
    (hAR : Annotations.Representable w.ctx.prog w.ctx.ann) (hH : w.ctx.prog.HnfRoom w.ctx.ann)
    (hroot : ∀ T, SObj.inst (.mk w.ctx.prog.root [] []) ∈ Λ.U.obj ∨
      SObj.inst (.mk w.ctx.prog.root [] []) ∈ Λ.U.robj T)
    (hcov : ∀ (d l : Nat) (units : List (Usize × Usize × Usize)), units.map vals3 =
      (if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else []) →
      ∀ old, old.length ≤ Pid Λ.P Λ.A Λ.N → WalkGCover Λ.P Λ.A Λ.N Λ.U w d l (GoodMet w) units old)
    (hΛ : Λ.P = w.ctx.prog ∧ Λ.A = A' ∧ Λ.N = L.rows)
    (h64 : Usize.max = 2 ^ 64 - 1) (hq : w.ctx.prog.queryRoom A' L.rows ≤ roomCap)
    (hRR : GlobRootsReached Λ w) (hPl : GlobPlacesFin Λ w) :
    QueryClose.GlobLedger nodes Λ ctx w wid := by
  intro G Ask W heap ps T d l Dd m hGM hM hD hm hGc inv initial hens hask
  have hroomG : Ins w.ctx.prog A' L.rows + Gst w.ctx.prog A' L.rows + 2 * S Λ.P Λ.A Λ.N + 4 ≤
      Usize.max := by
    obtain ⟨hP, hA, hN⟩ := hΛ
    rw [hP, hA, hN]
    exact walk_room_of_queryRoom h64 hq
  refine spec_mono (global_reads_L E (by rw [hΛ.1,hΛ.2.1,hΛ.2.2]; exact hq) hrq hrr hc hpr hann hwann hnodes hReach hAR
    hH hroot hroomG hGM hD hm hGc (fun state _ _ _ units hu => walkGCover_mono (fun t ok => hGM t ok.1) (hcov d.val l.val units hu _ state.led.2))
    hens hask hM initial) ?_
  rintro res ⟨ps', T', hS, -, -, -, hok⟩
  have hc' := glob_counts E hGM hRR hPl hS hok
  obtain ⟨P, Es, h1, h2, h3, h4, h5, h6, -⟩ := hok
  exact ⟨ps', T', hS, P, Es, h1, h2, h3, h4, h5, h6, hc' P Es h1⟩

end Lemma.Link.QueryWorld
