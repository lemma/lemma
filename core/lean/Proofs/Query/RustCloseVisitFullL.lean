module
public import Proofs.Query.RustCloseVisitFull
public import Proofs.Query.RustCloseVisitGlobalL
public import Proofs.Query.RustCloseVisitLoopL
public import Proofs.Query.RustCloseGivenL
public import Proofs.Query.RoomCountCntReadBounds

/-! Route B, layer 6 (rd-run-20): **`Machine::visit`, both branches, in the ledger**
(`visit_specL`): the record of the place visited (`record_metL`), its `given`
(`visit_given_specL`), its reads (`visit_loop_specL`) and, when it is an open `given`, its global
reads (`visit_global_specL`, `World::global_reads` by the named premise `GlobLedger`). No room
premise on the world; the keys interned covered (`KeysCover`, `RouteCover`); the rooms of the
vectors of the machine explicit. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool} {G : List Key → Prop}

/-- **`World::record` of a place met, in the ledger**: finished (`record_finL`) or asked for
(`record_specL`). -/
theorem record_metL {Ask : List Key → Place → Prop} (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {p : eval.outcome.Place} {π : Place} {i : Nat}
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π)
    (hi : ps[i]? = some π) (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    {origin : Prop} (hrec : W.finished.val[i]? = some true ∨ Ask T π ∧ origin) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' T' a,
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ PrivateKeep W heap r.2.1 r.2.2 ∧ ((ps' = ps ∧ T' = T) ∨ origin ∧ ∃ id, EnsureProduction nodes ctx w wid G ps ps' T T' id π) ∧ π ∈ ps' ∧
      RecordRep nodes r.2.2 ps' r.1 a ∧ ARec.Rep w π a ∧ FinRec nodes r.2.1 r.2.2 ps' π a ⦄ := by
  rcases hrec with hfin | ⟨hA,src⟩
  · refine spec_mono (record_finL hwe hM hp hi hfin) ?_
    rintro r ⟨ps', a, h1, memo, same, h2, h3, h4, h5⟩
    exact ⟨ps', T, a, h1,memo,.inl ⟨same,rfl⟩, h2, h3, h4, h5⟩
  · refine spec_mono (record_allocationsL hwe hens hM hp hA) ?_
    rintro r ⟨out,tf,a,id,step,slot,rep,exactRecord,fin⟩
    exact ⟨out,tf,a,step.toMStepL,step.trail,.inr ⟨src,id,hM.hctx ▸ step.allocations⟩,
      List.mem_of_getElem? slot,rep,exactRecord,fin⟩

/-- **The keys `compute` interned at a canonical place it finished are held** (rd-run-24): a
finished place is decided (`finCanon`); its canonical place is itself (`done_self`, `done_unique`),
so `FamInv` gives `GivenHeld` of its clause at a canonical place. -/
theorem givenHeld_of_fin (E : Demand.Env w A L) {π₀ : Place} (hGM : ∀ T, GR w π₀ T → GoodMet w T)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hW : MWorldL nodes Λ ctx w wid (GR w π₀) W heap ps T) {ρ π : Place} (hd : Done w T ρ π)
    {a : ARec} (hfr : FinRec nodes W heap ps π a) : GivenHeld heap π := by
  obtain ⟨i, r, hi, hf, -, -⟩ := hfr
  obtain ⟨rs, ob, eg, hl, -⟩ := hW.led
  obtain ⟨j, hj⟩ := hW.rep.finCanon i hf
  obtain ⟨π1, π', v, ks, h1, h2, -, -, -, -, -, hd'⟩ := hW.rep.canon i j hj
  rw [hi] at h1
  cases h1
  have e1 : π' = π := done_unique hd' (done_self E (hGM T hW.run) hd)
  subst e1
  have e2 : j.val = i := idx_eq hW.rep.table.2.1 h2 hi
  obtain ⟨a', -, hcl⟩ := hl.fams i π' hi hf
  exact ((hcl j hj).1 e2).2.1

/-- The outstanding planner charge at a visit counts the distinct places of its finished record. -/
def FinishedVisitReads (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (π₀ π : Place) (bound : Nat) : Prop :=
  ∀ {W heap ps T ρ ar}, MWorldL nodes Λ ctx w wid (GR w π₀) W heap ps T →
    Asked w T π₀ ρ → Done w T ρ π → FinRec nodes W heap ps π ar →
    ar.reads.toFinset.card ≤ bound

/-- The witness for a newly inserted edge of a visit, before read indices are counted. -/
def VisitInsertion (w : World) (kind : ClosureKind) (ar : ARec) (node : Nat)
    (a : AClosed) (T : List Key) (out : AClosed) (e : Nat × Key × Nat) : Prop :=
  (∃ ρ ∈ ar.reads, Follows w kind ρ ∧ a.base node <+: ρ.frame.instance.path ∧
    ∃ π, Done w T ρ π ∧ RouteEdge out node ρ π e) ∨
    ClassEdgeOK w out e ∧ ClassInsertion w T out e

theorem VisitInsertion.visitEdge {kind : ClosureKind} {ar : ARec} {node : Nat} {a out : AClosed}
    {T : List Key} {π : Place} {e : Nat × Key × Nat} (rep : ARec.Rep w π ar)
    (ins : VisitInsertion w kind ar node a T out e) : VisitEdge w kind π node a T out e := by
  rcases ins with ⟨ρ, read, follows, pre, rest⟩ | classEdge
  · exact Or.inl ⟨ρ, (rep.reads ρ).mpr (Or.inl read), follows, pre, rest⟩
  · exact Or.inr classEdge.1

/-- **`Machine::visit` in the ledger** of the place `π` of the id `c`, met in the node `node`. -/
theorem visit_specL (E : Demand.Env w A L) (hwe : WfExprs nodes) (hsite : SiteSpec nodes ctx w)
    (hN : ctx.program.exprs.nodes.val = nodes)
    (hca : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann) (ho : OpenOf w wid) {π₀ : Place}
    (hGM : ∀ T, GR w π₀ T → GoodMet w T) (hTC : ∀ T, GR w π₀ T → TabCover Λ.U w T)
    (hGL : GlobLedgerPrefix nodes Λ ctx w A wid π₀)
    (hEns : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD (GR w π₀) (QueryTop.CallerAsk w π₀) σ)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {kind : ClosureKind} {node c : Usize}
    {π ρ : Place} (hW : MWorldL nodes Λ ctx w wid (GR w π₀) W heap ps T)
    (paid : QueryTop.OrdinaryBalance ctx w wid π₀ .query (GR w π₀) T ps ∅)
    (entryGood : GoodP w A π₀) (entryRegion : HoldF (Region w) π₀.frame)
    (hk : KindRep M.out.closure kind) (h : MachRep ctx.request.values.val heap ps M a)
    (hE : EntryBase a) (hFx : NodesFixed w T a) (hCR : ClassRoots T a)
    (horig : EntryOrigins w T a) (hn : node.val < a.nodes) (hcl : Clean a)
    (hei : EntryIn a)
    (hπa : π ∈ a.places node.val) (hc : ps[c.val]? = some π)
    (src : VisitOrigin w π₀ T ρ π)
    (hrec : W.finished.val[c.val]? = some true ∨ VisitOrigin w π₀ T π π)
    (hgP : GoodP w A π) (hNZ : HoldF (NoZ w.ctx.prog A) π.frame) (hF : HoldF (Region w) π.frame)
    (hinn : Innermost (Place.path π) (a.base node.val).length)
    (hpre : a.base node.val <+: Place.path π)
    {nR : Nat} (hnR : FinishedVisitReads nodes Λ ctx w wid π₀ π nR)
    (hUK : ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l = none →
      0 < (a.base node.val).length →
      KeysCover Λ.U T (π.frame.instance.path.drop (a.base node.val).length))
    (hUR : ∀ σ, MayReadOwn w π σ ∧ (∃ t, GR w π₀ t ∧ σ ∈ Λ.U.slots t) → RouteAfter Λ.U w (GR w π₀) T (a.base node.val).length σ)
    (hroomG : M.out.givens.val.length < Usize.max)
    (hroomN : a.nodes + nR + 1 < Usize.max)
    (hroomI : M.nodes.entries.val.length + nR + 2 ≤ Usize.max)
    (hroomE : M.edge_index.entries.val.length + nR + 2 ≤ Usize.max)
    (hroomV : M.out.edges.val.length + nR < Usize.max)
    (hroomW : M.work.val.length + nR < Usize.max)
    (hroomGl : OpenGiven w π → ∀ (M' : eval.query.machine.Machine) (a' : AClosed),
      a'.nodes ≤ a.nodes + nR → M'.classes = M.classes →
      M'.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + nR →
      M'.out.edges.val.length ≤ M.out.edges.val.length + nR →
      M'.work.val.length ≤ M.work.val.length + nR →
      ∀ heap'' gl P Es, GlobalsRep heap'' gl P Es → Es.length ≤ Room.Sw Λ.P Λ.A Λ.N →
        P.length ≤ Room.Dc Λ.P Λ.A Λ.N → GRoomL M' a' gl Es) :
    eval.query.machine.Machine.visit M W heap node c ⦃ res => ∃ ps' T' a',
      MStepL nodes Λ ctx w wid (GR w π₀) W heap ps T res.2.1 res.2.2 ps' T' ∧
      (∃ calls, VisitSequence nodes ctx w wid π₀ ps T ps' T' calls ∧
        VisitTurn M W heap node c res calls) ∧
      MachRep ctx.request.values.val res.2.2 ps' res.1 a' ∧ EntryBase a' ∧ NodesFixed w T' a' ∧
      WorkMet ps' M.work.val res.1.work.val { a with givens := a.givens ++ givenAt w a node.val π }
        a' ∧
      AExt { a with givens := a.givens ++ givenAt w a node.val π } a' ∧
      a'.givens = a.givens ++ givenAt w a node.val π ∧
      res.1.out.closure = M.out.closure ∧ Clean a' ∧ EntryIn a' ∧ ClassRoots T' a' ∧ EntryOrigins w T' a' ∧
      (∀ n σ, n < a'.nodes → σ ∈ a'.places n → (n < a.nodes ∧ σ ∈ a.places n) ∨
        (∃ q, VisitOrigin w π₀ T' q σ) ∧ VisitNew w π₀ kind π node.val a T' ps' res.2.1 a' n σ) ∧
      (∀ ρ', MayRead' w π ρ' → Follows w kind ρ' → OpenRead w π ρ' ∨
        ∃ π', Done w T' ρ' π' ∧
          (∃ c' : Nat, ps'[c']? = some π' ∧ res.2.1.finished.val[c']? = some true) ∧
          a.base node.val <+: ρ'.frame.instance.path ∧ RoutedR a' node.val ρ' π') ∧
      (∃ ar, FinRec nodes res.2.1 res.2.2 ps' π ar ∧
        ∀ e ∈ a'.edges, e ∈ a.edges ∨ VisitInsertion w kind ar node.val a T' a' e) ∧
      ∀ τ, OpenRead w π τ → Follows w kind τ →
        ∃ es m C σ, CWalk a' 0 es m C ∧ σ ∈ a'.places m ∧ τ = unfoldP a' m C σ ⦄ := by
  obtain ⟨hρ, hd⟩ := src.asked_done
  have hu : Used a node.val := Or.inl (List.ne_nil_of_mem hπa)
  unfold eval.query.machine.Machine.visit
  refine spec_bind (with_call (placeTable_place_spec hW.rep.table hc)) ?_
  rintro p ⟨placeCall,hp, -⟩
  refine spec_bind (with_call (record_metL hwe hW hp hc (hEns π) (hrec.imp_right (fun origin => ⟨⟨origin.asked_done.1,fun _ => .visit origin⟩,origin⟩)))) ?_
  rintro ⟨rc, W1, heap1⟩ ⟨recordCall,ps1, T1, ar, hst1, keep1, recordOrigin, -, hrr, har, hfr⟩
  dsimp only at hst1 hrr har hfr
  simp only [Std.uncurry_apply_pair]
  have hc1 : ps1[c.val]? = some π := getElem?_of_prefix hst1.pre hc
  have hHs : GivenHeld heap1 π := givenHeld_of_fin E hGM hst1.stateL (done_prefix hst1.tpre hd) hfr
  refine spec_bind (with_call (visit_given_specL hwe hN hca ho hst1.state.rep.kind hst1.stateL
    (machRep_ps_mono hst1.pre (machRep_mono hst1.ext h)) hn hc1
    (placeRep_mono (nodesMono_refl nodes) hst1.ext hp) hpre (met_noZero E hgP hNZ hinn)
    (fun l fb hg hb h0 => (hUK l fb hg hb h0).mono (Λ.U.robjMono _ _ hst1.tpre)) hHs
    hroomG)) ?_
  rintro ⟨M2, W2, heap2⟩ ⟨givenCall,hW2, hst2, hM2, hM2e, givenWork, hgv2⟩
  dsimp only at hW2 hst2 hM2 hM2e hgv2
  subst W2
  simp only [Std.uncurry_apply_pair]
  have hst12 := hst1.trans hst2
  have ewk : M2.work = M.work := by rw [hM2e]
  have ecl : M2.out.closure = M.out.closure := by rw [hM2e]
  have ecs : M2.classes = M.classes := by rw [hM2e]
  have ene : M2.nodes = M.nodes := by rw [hM2e]
  have eei : M2.edge_index = M.edge_index := by rw [hM2e]
  have eed : M2.out.edges = M.out.edges := by rw [hM2e]
  obtain ⟨rs, hrs, hf2⟩ := hrr.2.2.2.1
  obtain ⟨hnd, hlen⟩ := recordRep_reads_length hst1.state.rep.table.2.1 hrr
  have hnr : rc.reads.items.val.length ≤ nR := by
    rw [hlen, ← List.toFinset_card_of_nodup hnd]
    exact hnR hst1.stateL (asked_prefix hst1.tpre hρ) (done_prefix hst1.tpre hd) hfr
  set a1 : AClosed := { a with givens := a.givens ++ givenAt w a node.val π } with ha1
  obtain ⟨_, _, _, ledger, _⟩ := hst1.stateL.led
  have hrd : ∀ u ∈ rc.reads.items.val, ∃ σ, ps1[u.val]? = some σ ∧
      EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD (GR w π₀) (QueryTop.CallerAsk w π₀) σ ∧
      (∀ T', T1 <+: T' → QueryTop.CallerAsk w π₀ T' σ) ∧ a1.base node.val <+: σ.frame.instance.path ∧
      RouteAfter Λ.U w (GR w π₀) T1 (a1.base node.val).length σ ∧ MayReadOwn w π σ := by
    intro u hu'
    have hur : u.val ∈ rs := by rw [← hrs.1]; exact List.mem_map_of_mem hu'
    obtain ⟨σ, hσ, hσu⟩ := f2_left hf2 hur
    refine ⟨σ, hσu, hEns σ, fun T' hT' => ?_, read_below E hF hinn hpre (har.readsOwn σ hσ),
      (hUR σ ⟨har.readsOwn σ hσ, T1, hst1.state.run, ledger.ledger.places σ (List.mem_of_getElem? hσu)⟩).prefix hst1.tpre, har.readsOwn σ hσ⟩
    have hp' := hst1.tpre.trans hT'
    refine ⟨read_asked (asked_prefix hp' hρ) (done_prefix hp' hd) ((har.reads σ).mpr (.inl hσ)),fun _ => ?_⟩
    exact .nested (.visit (src.prefix hp')) (.compute .start (done_prefix hp' hd)
      (.inl (.read (Record.mayReadOwn_mayRead (har.readsOwn σ hσ)))) (.inl (.read (har.readsOwn σ hσ))))
  refine spec_bind (with_call (visit_loop_specL E hwe hsite hGM hTC hst12.stateL
    (by rw [ecl]; exact hk) hM2 hE (nodesFixed_T_mono hst12.tpre hFx) hn hu hcl hei hπa hinn
    (entryOrigins_noNew horig hst12.tpre (aExt_given a _) (fun _ hlo hhi => by change _ < a.nodes at hhi; omega)) rc hrd
    (show a.nodes + _ + 1 < _ by omega)
    (by rw [ene]; omega)
    (by rw [eei]; omega) (by rw [eed]; omega) (by rw [ewk]; omega))) ?_
  rintro res ⟨loopCall,M3, W3, heap3, ps3, T3, a3, hres, hst3, keep3, scan, ownCalls, hM3, hE3, hFx3, hWM3, hAE3, hn3,
    hwk3, hcl3, hgv3, hcs3, hne3, hee3, hve3, hcln3, hei3, hor3, hnew3, hedg3, hrd3⟩
  subst hres
  have hst13 := hst12.trans hst3
  have hCR3 : ClassRoots T3 a3 := classRoots_same h hM3 hst13.state.wf (hcs3.trans ecs)
    ((aExt_given a _).trans hAE3) hst13.tpre hCR
  have hgv13 : a3.givens = a.givens ++ givenAt w a node.val π := by
    have hl : a3.givens.length = a1.givens.length := by
      rw [← hM3.out.givens.length_eq, ← hM2.out.givens.length_eq, hgv3]
    exact (hAE3.givens.eq_of_length hl.symm).symm
  -- what the reads loop met, in the closure `a'` that extends `a3`
  have hnewL : ∀ (T' : List Key) (ps' : List Place) (W' : eval.query.world.World) (a' : AClosed),
      T3 <+: T' → ps3 <+: ps' → KeepsW W3 W' → AExt a3 a' →
      ∀ n σ, n < a3.nodes → σ ∈ a3.places n → (n < a.nodes ∧ σ ∈ a.places n) ∨
        (∃ q, VisitOrigin w π₀ T' q σ) ∧ VisitNew w π₀ kind π node.val a T' ps' W' a' n σ := by
    intro T' ps' W' a' hT hp hkw hae n σ hn' hσ
    rcases hnew3 n σ hn' hσ with h1 | ⟨u, hu', ρ', e1, e2, e3, ⟨c', hc1', hc2'⟩, e5⟩
    · exact Or.inl h1
    · right
      have hur : u.val ∈ rs := by rw [← hrs.1]; exact List.mem_map_of_mem hu'
      obtain ⟨σ', hσ', hσu⟩ := f2_left hf2 hur
      rw [hσu] at e1
      cases e1
      have origin := (src.prefix (hst13.tpre.trans hT)).own (har.readsOwn _ hσ') (done_prefix hT e3)
      refine ⟨⟨ρ', origin⟩, Or.inl ?_⟩
      refine ⟨ρ', (har.reads ρ').mpr (Or.inl hσ'), e2, done_prefix hT e3,
        ⟨c', getElem?_of_prefix hp hc1', fin_keep hkw hc2'⟩, ?_⟩
      rcases e5 with e5 | ⟨e5, lbl, hl⟩
      · obtain ⟨σ'', h1, -, -, h5, -⟩ := hrd u hu'
        rw [hσu] at h1
        cases h1
        exact Or.inl ⟨e5.1, e5.2.1, e5.2.2, h5⟩
      · right
        rw [(hae.old n hn').2.1]
        exact ⟨e5, lbl, hae.edges.subset hl⟩
  -- the edges the reads loop made, in the closure `a'` that extends `a3`
  have hedgL : ∀ (T' : List Key) (a' : AClosed), T3 <+: T' → AExt a3 a' →
      ∀ e ∈ a3.edges, e ∈ a.edges ∨ VisitInsertion w kind ar node.val a T' a' e := by
    intro T' a' hT hae e he
    rcases hedg3 e he with h1 | ⟨u, hu', ρ', e1, e2, π', e3, e4⟩
    · exact Or.inl h1
    · right; left
      have hur : u.val ∈ rs := by rw [← hrs.1]; exact List.mem_map_of_mem hu'
      obtain ⟨σ', hσ', hσu⟩ := f2_left hf2 hur
      rw [hσu] at e1
      cases e1
      obtain ⟨σ'', h1, -, -, h5, -⟩ := hrd u hu'
      rw [hσu] at h1
      cases h1
      exact ⟨ρ', hσ', e2, h5, π', done_prefix hT e3,
        routeEdge_ext hae (lt_of_lt_of_le hn hAE3.nodes) e4⟩
  have hreadsL : ∀ ρ', MayRead' w π ρ' → Follows w kind ρ' → OpenRead w π ρ' ∨
      ∃ π', Done w T3 ρ' π' ∧ (∃ c' : Nat, ps3[c']? = some π' ∧ W3.finished.val[c']? = some true) ∧
        a.base node.val <+: ρ'.frame.instance.path ∧ RoutedR a3 node.val ρ' π' := by
    intro ρ' hρ' hf
    rcases (har.reads ρ').mp hρ' with hρ' | ⟨-, hq⟩
    · right
      obtain ⟨i, hi, hiρ⟩ := f2_right hf2 hρ'
      rw [← hrs.1] at hi
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hi
      obtain ⟨π', h1, h2, h3⟩ := hrd3 u hu' ρ' hiρ hf
      obtain ⟨σ'', h4, -, -, h5, -⟩ := hrd u hu'
      rw [hiρ] at h4
      cases h4
      exact ⟨π', h1, h2, h5, h3⟩
    · exact Or.inl hq
  have ownVisit : VisitSequence nodes ctx w wid π₀ ps T ps3 T3 [] := by
    intro H law seen initial
    rw [List.append_nil]
    have recorded : H seen T1 ps1 := by
      rcases recordOrigin with ⟨rfl,rfl⟩ | ⟨self,id,made⟩
      · exact initial
      · exact law.ordinary hW.run hst1.tpre hst1.pre ⟨π,π,self,.inl rfl⟩ made initial
    apply ownCalls (H seen) recorded
    intro before after t tf p id pre run grow kept own made prior
    exact law.ordinary run grow kept ⟨ρ,π,src.prefix (hst1.tpre.trans pre),.inr own⟩ made prior
  by_cases hgl : rc.global = true
  · -- the branch of the global reads
    have hog : OpenGiven w π := har.global.mp (by rw [← hrr.2.2.2.2]; exact hgl)
    simp only [tup, Std.uncurry_apply_pair, hgl, ↓reduceIte]
    obtain ⟨Φ, l, fb, Dd, m, hπe, -, -, -, -⟩ := id hog
    have hpe := hp.2
    rw [hπe] at hpe
    obtain ⟨u, fb', hnd, hul, -⟩ := exprRep_given hpe
    have hnodes : W1.ctx.program.exprs.nodes.val = nodes := by rw [hst1.state.hctx]; exact hN
    rw [← hnodes] at hnd
    rw [Lists.vec_index_ok _ _ _ hnd, bind_ok]
    simp only
    have hp3 : PlaceRep nodes heap3 p π :=
      placeRep_mono (nodesMono_refl nodes) (heapExtends_trans hst1.ext (heapExtends_trans hst2.ext hst3.ext)) hp
    have hn3' : a3.nodes ≤ a.nodes + rc.reads.items.val.length := hn3
    have rG := hroomGl hog M3 a3
      (by omega) (by rw [hcs3, ecs]) (by rw [← eei]; omega) (by rw [← eed]; omega)
      (by rw [← ewk]; omega)
    refine spec_mono (visit_global_specL E hwe hGM hTC hGL
      hsite hEns hst13.stateL
      (QueryTop.visit_balance paid (hN ▸ (show VisitTransfer nodes ctx w wid π₀ ps T ps3 T3 from ⟨[],ownVisit⟩)) E hGM entryGood entryRegion) (by rw [hcl3, ecl]; exact hk) hM3 hE3 hFx3 hCR3 hcln3 hp3 hπe hog hul.1
      (src.prefix hst13.tpre) hgP hF rG) ?_
    rintro res ⟨ps4, T4, a4, hst4, ⟨dd,globVisit,tailCall⟩, hM4, hE4, hFx4, hWM4, hAE4, hgv4, hCR4, -, hcl4, -, hcln4, hfr4,
      hnew4, hedg4, hglob4⟩
    have hn3a : node.val < a3.nodes := lt_of_lt_of_le hn hAE3.nodes
    refine ⟨ps4, T4, a4, hst13.trans hst4,
      ⟨[⟨W3,heap3,ps3,T3,dd,u⟩],?_,p,rc,W1,heap1,M2,heap2,M3,W3,heap3,
        placeCall,recordCall,keep1,givenCall,givenWork,loopCall,keep3,scan,?_⟩, hM4, hE4, hFx4,
      workMet_trans (workMet_ps_mono hst4.pre (by rw [← ewk]; exact hWM3)) hWM4 hAE4,
      hAE3.trans hAE4, by rw [hgv4, hgv13], by rw [hcl4, hcl3, ecl], hcln4,
      entryIn_ext hei3 hAE4 hfr4, hCR4, entryOrigins_noNew hor3 hst4.tpre hAE4 hfr4, ?_, ?_, ?_, hglob4⟩
    · intro H law seen prior
      exact globVisit H law seen (by simpa using ownVisit H law seen prior)
    · simp only [hgl,↓reduceIte]
      exact ⟨ps3,T3,dd,u,fb',hnd,rfl,tailCall⟩
    · intro n σ hn' hσ
      rcases hnew4 n σ hn' hσ with ⟨h1, h2⟩ | h1
      · exact hnewL T4 ps4 res.2.1 a4 hst4.tpre hst4.pre hst4.keeps hAE4 n σ h1 h2
      · obtain ⟨-, τ, -, hdone⟩ := h1.1.1 T4 (List.prefix_refl _)
        exact Or.inr ⟨⟨σ, .global (src.prefix (hst13.tpre.trans hst4.tpre)) h1.2.1
          (done_self E (hGM T4 hst4.state.run) hdone)⟩, Or.inr h1⟩
    · intro ρ' hρ' hf
      rcases hreadsL ρ' hρ' hf with h1 | ⟨π', h1, ⟨c', hc1', hc2'⟩, h4, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨π', done_prefix hst4.tpre h1,
          ⟨c', getElem?_of_prefix hst4.pre hc1', fin_keep hst4.keeps hc2'⟩, h4,
          routedR_ext hAE4 hn3a h3⟩
    · have step := (hst2.trans hst3).trans hst4
      refine ⟨ar, finRec_keep step.keeps.1 step.recs step.ext step.pre hfr, ?_⟩
      intro e he
      rcases hedg4 e he with h1 | h1
      · exact hedgL T4 a4 hst4.tpre hAE4 e h1
      · exact Or.inr (Or.inr h1)
  · -- no global reads
    have hgl' : rc.global = false := by simpa using hgl
    have hng : ¬ OpenGiven w π := by
      intro hog
      exact hgl (by rw [hrr.2.2.2.2]; exact har.global.mpr hog)
    simp only [tup, Std.uncurry_apply_pair, hgl', Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨ps3, T3, a3, hst13,
      ⟨[],ownVisit,p,rc,W1,heap1,M2,heap2,M3,W3,heap3,placeCall,recordCall,keep1,givenCall,givenWork,
        loopCall,keep3,scan,by rw [ite_eq_right hgl]; exact ⟨rfl,rfl⟩⟩, hM3, hE3, hFx3, by rw [← ewk]; exact hWM3, hAE3, hgv13,
      by rw [hcl3, ecl], hcln3, hei3, hCR3, hor3, fun n σ hn' hσ => hnewL T3 ps3 W3 a3 (List.prefix_refl _)
        (List.prefix_refl _) (keepsW_of_keeps (keeps_refl W3)) (AExt.refl _) n σ hn' hσ,
      hreadsL, ⟨ar, finRec_keep (hst2.trans hst3).keeps.1 (hst2.trans hst3).recs
        (hst2.trans hst3).ext (hst2.trans hst3).pre hfr, hedgL T3 a3 (List.prefix_refl _) (AExt.refl _)⟩, fun τ hq _ => ?_⟩
    obtain ⟨Φ', l', fb', D', m', -, -, -, he, ha, hD, hm, hs, -⟩ := hq
    exact absurd ⟨Φ', l', fb', D', m', he, ha, hD, hm, hs⟩ hng

end Lemma.Link.QueryClose
