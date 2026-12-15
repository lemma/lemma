module
public import Proofs.Query.RoomLedgerOrdinary

/-! Route B, layer 6 (rd-run-20): **the branch of the global reads of `Machine::visit` in the
ledger** (`visit_global_specL`). `World::global_reads` (engine/src/core/eval/query/machine.rs, `visit`) is
taken in the ledger by the named premise `GlobLedger`: from a world of the run, a step of the world
of the run with the `Globals` that `global_reads_spec` gives, the keys that `globals` interns from
them objects of the universe (`RootsCover`, `EdgesCover`). Then `globals_specL`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool}

/-- The global reads of a visited open given, including their edge and place counts.
Every retry extends the table at the call. The visit origin identifies the raw source
whose canonical place is this given. -/
def GlobalCall (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (π₀ : Place) (account : SlotAccount)
    (resume : (List Key → Prop) → (List Key → Place → Prop) → Nat → Nat → List Key → List Place → Prop)
    (suffix : Nat → Nat → List Key → List Place → Prop)
    (returned : List Key → List Place → List Nat → Prop) : Prop :=
  ∀ (G : List Key → Prop) (Ask : List Key → Place → Prop) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) (d l : Usize) (Dd : Definition)
    (m : MemberDecl), (∀ T', G T' → GR w π₀ T' ∧ T <+: T') →
    (∃ (Φ : Frame) (fb : Option Expr) (ρ : Place), Φ.instance.definition = d.val ∧
      OpenGiven w ⟨Φ, .given l.val fb⟩ ∧ VisitOrigin w π₀ T ρ ⟨Φ, .given l.val fb⟩) → (∀ T', G T' → GoodMet w T') →
    MWorldL nodes Λ ctx w wid G W heap ps T account →
    QueryTop.OrdinaryBalance ctx w wid π₀ .query (GR w π₀) T ps ∅ →
    w.ctx.prog.definitions[d.val]? = some Dd → Dd.member l.val = some m →
    (∀ T' R, G T' → GlobalRootAt w d.val l.val T' R → G (ins w T' R)) →
    resume G Ask d.val l.val T ps →
    (∀ T' σ, G T' → GlobalDem w d.val l.val σ → Ask T' σ) →
    eval.query.world.World.global_reads W heap d l ⦃ r => ∃ ps' T',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' .physical ∧
      suffix d.val l.val T' ps' ∧ GlobalProduction w W heap d l r ∧ GlobalPhysical w π₀ ps ps' T' ∧
      ∃ P Es, GlobalsRep r.2.2 r.1 P Es ∧ EdgesWf w Es ∧ PlacesWf w ps' T' P Es ∧
        EdgesFirstMet w T' Es ∧ (∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps' P Es ρ) ∧
        (∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T') ∧
        (∀ e ∈ Es, ∃ d' l', GlobalRootAt w d' l' T' (e.1 ++ e.2.1)) ∧ Es.length ≤ Room.Sw Λ.P Λ.A Λ.N ∧
        returned T' ps' P ⦄

/-- The physical producer preserves the caller's invariant on the input of
each attempt. It adds a precise description of the final attempt's suffix. -/
def GlobLedgerRun (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (entry : Place) : Prop :=
  ∀ inv : List Key → List Place → Prop, GlobalCall nodes Λ ctx w wid entry .physical
    (fun G Ask d l T old => inv T old ∧ ResumeGlobal inv nodes Λ ctx w wid G Ask d l)
    (fun d l => AttemptSlots inv w d l) (fun _ _ P => P.length ≤ Room.Dc Λ.P Λ.A Λ.N)

/-- The ordinary consumer needs its ledger on return and a count at every
extending table, including when a memo hit returned the compressed result. -/
def GlobLedgerPrefix (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (entry : Place) : Prop :=
  GlobalCall nodes Λ ctx w wid entry .indexed
    (fun G Ask d l _ _ => ∀ σ, GlobalDem w d l σ →
      EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G (fun t p => Ask t p ∧ (GR w entry t → QueryTop.OrdinaryCaller w entry .query t p)) σ)
    (fun _ _ t out => ∀ p ∈ out, p ∈ Λ.U.slots t) (fun T ps P =>
    ∀ Tf, T <+: Tf → GR w entry Tf → ∃ (rec : Place → ARec → Prop) (s : Finset Place),
      (∀ π, π ∈ s ↔ π ∈ RoomCount.KCanon .query w (firstMet w Tf) entry rec) ∧
      P.length ≤ s.card ∧ s.card ≤ Room.Dc Λ.P Λ.A Λ.N ∧
      ∀ x ∈ P, ∃ π ∈ s, ps[x]? = some π)

/-- **The rooms of `Machine::globals` in the ledger** for the `Globals` `gl` with the edges `Es`, for
the machine `M` standing for `a` (the rooms of `globals_specL`): the vectors of the machine. The
heap of the keys of the edges and of the places met takes its room from the ledger. They are asked
of the `Globals` of `GlobLedger` only (at most `Sw` edges and `Dc` places, rd-run-25). -/
def GRoomL (M : eval.query.machine.Machine) (a : AClosed) (gl : eval.query.world.Globals)
    (Es : List (Key × Key × Key)) : Prop :=
  a.nodes + 2 * Es.length + gl.places.items.val.length + 2 < Usize.max ∧
  M.classes.entries.val.length + 2 * Es.length + gl.places.items.val.length + 3 ≤ Usize.max ∧
  M.edge_index.entries.val.length + Es.length + 2 ≤ Usize.max ∧
  M.out.edges.val.length + Es.length < Usize.max ∧
  M.work.val.length + gl.places.items.val.length < Usize.max

/-- Every nonempty base of a class node has been met by the world. -/
def ClassRoots (T : List Key) (a : AClosed) : Prop :=
  ∀ n, n < a.nodes → a.entry n = none → a.base n ≠ [] → a.base n ∈ T

/-- Extending the machine with the same class index keeps all class roots. -/
theorem classRoots_same {T T' : List Key} {a a' : AClosed}
    {M M' : eval.query.machine.Machine} {vals : List eval.request.ReqVal}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (h : MachRep vals heap ps M a) (h' : MachRep vals heap' ps' M' a')
    (hw : WfHeap nodes heap') (hc : M'.classes = M.classes)
    (ha : AExt a a') (hp : T <+: T') (hr : ClassRoots T a) : ClassRoots T' a' := by
  intro n hn he hb
  have hn0 : n ≠ 0 := fun e => hb (by rw [e, (node0 h' hw).2.1])
  have hl : n < M'.out.contexts.val.length := by rwa [h'.out.nodes]
  obtain ⟨x, hx⟩ : ∃ x, M'.out.contexts.val[n]? = some x := ⟨_, List.getElem?_eq_getElem hl⟩
  have hxe := (h'.out.ctx n x hx).2.2
  rw [he] at hxe
  have hxn : x.entry = none := by
    cases ex : x.entry with
    | none => rfl
    | some c => rw [ex] at hxe; exact (hxe : False).elim
  have hk := h'.classesAll n x hn0 hx hxn
  rw [hc] at hk
  obtain ⟨-, -, -, y, hy, -, -⟩ := h.classesGet _ _ _ _ hk
  have hn' := (List.getElem?_eq_some_iff.mp hy).1
  rw [h.out.nodes] at hn'
  obtain ⟨eb, ee, -⟩ := ha.old n hn'
  rw [eb] at hb ⊢
  exact hp.subset (hr n hn' (ee.symm.trans he) hb)

/-- The actual global edge retained by the machine, expressed at its two class
nodes. The raw child root belongs to the walk that inserted the edge. -/
def ClassInsertion (w : World) (T : List Key) (a : AClosed) (e : Nat × Key × Nat) : Prop :=
  let k := (a.base e.1, e.2.1, a.base e.2.2)
  e.1 < a.nodes ∧ e.2.2 < a.nodes ∧ a.entry e.1 = none ∧ a.entry e.2.2 = none ∧
    EdgesWf w [k] ∧ EdgesFirstMet w T [k] ∧ ∃ d l, GlobalRootAt w d l T (k.1 ++ k.2.1)

theorem ClassInsertion.ext {w : World} {T T' : List Key} {a a' : AClosed} {e : Nat × Key × Nat}
    (ins : ClassInsertion w T a e) (ext : AExt a a') (pre : T <+: T') :
    ClassInsertion w T' a' e := by
  obtain ⟨hf, ht, ef, et, wf, first, d, l, root⟩ := ins
  unfold ClassInsertion
  dsimp only
  rw [(ext.old _ hf).1, (ext.old _ ht).1, (ext.old _ hf).2.1, (ext.old _ ht).2.1]
  exact ⟨hf.trans_le ext.nodes, ht.trans_le ext.nodes, ef, et, wf, edgesFirstMet_mono pre first,
    d, l, globalRootAt_mono pre root⟩

/-- **The branch of the global reads of `Machine::visit` in the ledger** of the open `given` `π`
(the place of `p`), the canonical place of the place `ρ` asked for. -/
theorem visit_global_specL (E : Demand.Env w A L) (hwe : WfExprs nodes) {π₀ : Place}
    (hGM : ∀ T, GR w π₀ T → GoodMet w T) (hTC : ∀ T, GR w π₀ T → TabCover Λ.U w T)
    (hGL : GlobLedgerPrefix nodes Λ ctx w A wid π₀)
    (hsite : SiteSpec nodes ctx w)
    (hEns : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD (GR w π₀) (QueryTop.CallerAsk w π₀) σ)
    {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hW : MWorldL nodes Λ ctx w wid (GR w π₀) W heap ps T)
    (paid : QueryTop.OrdinaryBalance ctx w wid π₀ .query (GR w π₀) T ps ∅) {M : eval.query.machine.Machine}
    {a : AClosed} {kind : ClosureKind} (hk : KindRep M.out.closure kind)
    (h : MachRep vals heap ps M a) (hEB : EntryBase a) (hFx : NodesFixed w T a)
    (hCR : ClassRoots T a) (hcl : ∀ n, a.nodes ≤ n → a.places n = [])
    {p : eval.outcome.Place} {π ρ : Place} (hp : PlaceRep nodes heap p π) {Φ : Frame} {l : Nat}
    {fb : Option Expr} (hπ : π = ⟨Φ, .given l fb⟩) (hog : OpenGiven w π) {u : Usize}
    (hu : u.val = l) (src : VisitOrigin w π₀ T ρ π) (hgP : GoodP w A π)
    (hF : HoldF (Region w) π.frame)
    (hroomG : ∀ heap' gl P Es, GlobalsRep heap' gl P Es → Es.length ≤ Room.Sw Λ.P Λ.A Λ.N →
      P.length ≤ Room.Dc Λ.P Λ.A Λ.N → GRoomL M a gl Es) :
    (do
      let i4 ← eval.cells.frame_instance heap p.frame
      let d ← eval.cells.instance_definition heap i4
      let (g, world3, heap4) ← eval.query.world.World.global_reads W heap d u
      eval.query.machine.Machine.globals M world3 heap4 g) ⦃ res => ∃ ps' T' a',
      MStepL nodes Λ ctx w wid (GR w π₀) W heap ps T res.2.1 res.2.2 ps' T' ∧
      (∃ d, VisitSequence nodes ctx w wid π₀ ps T ps' T' [⟨W,heap,ps,T,d,u⟩] ∧
        GlobalTail M p ⟨W,heap,ps,T,d,u⟩ res) ∧
      MachRep vals res.2.2 ps' res.1 a' ∧ EntryBase a' ∧ NodesFixed w T' a' ∧
      WorkMet ps' M.work.val res.1.work.val a a' ∧ AExt a a' ∧ a'.givens = a.givens ∧ ClassRoots T' a' ∧
      res.1.nodes = M.nodes ∧ res.1.out.closure = M.out.closure ∧
      res.1.out.givens = M.out.givens ∧ (∀ n, a'.nodes ≤ n → a'.places n = []) ∧
      (∀ n, a.nodes ≤ n → n < a'.nodes → a'.entry n = none) ∧
      (∀ n σ, n < a'.nodes → σ ∈ a'.places n → (n < a.nodes ∧ σ ∈ a.places n) ∨
        (GlobalMet w π₀ T' ps' a' n σ ∧ OpenRead w π σ ∧ Follows w kind σ ∧
          ∃ es C, CWalk a' 0 es n C)) ∧
      (∀ e ∈ a'.edges, e ∈ a.edges ∨ ClassEdgeOK w a' e ∧ ClassInsertion w T' a' e) ∧
      ∀ τ, OpenRead w π τ → Follows w kind τ →
        ∃ es m C σ, CWalk a' 0 es m C ∧ σ ∈ a'.places m ∧ τ = unfoldP a' m C σ ⦄ := by
  obtain ⟨hρ, hd⟩ := src.asked_done
  have hctx := hW.hctx
  subst hctx hπ
  obtain ⟨Φ', l', fb', Dd, m, he', -, hD, hm, -⟩ := id hog
  simp only [Place.mk.injEq, Expr.given.injEq] at he'
  obtain ⟨rfl, rfl, rfl⟩ := he'
  refine spec_bind (with_call (gv_frame_instance hp.1)) ?_
  rintro i4 ⟨frameCall,hi4⟩
  refine spec_bind (with_call (gv_instance_definition hi4)) ?_
  rintro dd ⟨defCall,hdd⟩
  have hdv : dd.val = Φ.instance.definition := hdd.1
  have hGc : ∀ T' R, (GR w π₀ T' ∧ T <+: T') →
      GlobalRootAt w dd.val u.val T' R → (GR w π₀ (ins w T' R) ∧ T <+: ins w T' R) := by
    intro T' R hT' hr
    rw [hdv, hu] at hr
    exact ⟨run_global hT'.1 (asked_prefix hT'.2 hρ) (done_prefix hT'.2 hd) rfl hog hr,
      hT'.2.trans (ins_prefix w T' R)⟩
  have hdem : ∀ T' σ, T <+: T' → GlobalDem w dd.val u.val σ → Asked w T' π₀ σ := by
    intro T' σ hT' hσ
    rw [hdv, hu] at hσ
    exact .demand (asked_prefix hT' hρ) (done_prefix hT' hd) (demands_of_globalDem rfl hog hσ)
  have hWr : MWorldL nodes Λ W.ctx w wid (fun T' => GR w π₀ T' ∧ T <+: T') W heap ps T :=
    ⟨{ hW.toMWorld with run := ⟨hW.run, List.prefix_refl _⟩ }, hW.led, hW.ok⟩
  refine spec_bind (with_call (hGL (fun T' => GR w π₀ T' ∧ T <+: T') (GA w π₀) W heap ps T dd u Dd m
    (fun _ h' => h') ⟨Φ, fb, ρ, hdv.symm, hu.symm ▸ hog, hu.symm ▸ src⟩
    (fun T' h' => hGM T' h'.1) hWr paid (by rw [hdv]; exact hD) (by rw [hu]; exact hm) hGc
    (fun σ _ => ensureAtL_restrict (hEns σ) T) (fun T' σ h' hσ => hdem T' σ h'.2 hσ))) ?_
  rintro ⟨gl, W2, heap2⟩ ⟨globalCall,ps2, T2, hRK, inside, produced, physical, P, Es, hGR, hEW, hPW, hEF, hiff, hfrom, hrootAt, hEsS, hPD⟩
  dsimp only at hRK hGR hPW hEF hiff hfrom hEsS hPD
  simp only [Std.uncurry_apply_pair]
  have hS2 : MStepL nodes Λ W.ctx w wid (GR w π₀) W heap ps T W2 heap2 ps2 T2 :=
    MStepL.mono_G (G := fun t => GR w π₀ t ∧ T <+: t) (fun _ h' => h'.1)
      ⟨hRK.toMStep,(indexedState hRK.stateL inside).led,hRK.ok⟩
  have hT2 : T <+: T2 := hS2.tpre
  have hTC2 : TabCover Λ.U w T2 := hTC T2 hS2.state.run
  have hUR : RootsCover Λ.U T2 ps2 P := rootsCover_of hPW hTC2
  have hUE : EdgesCover Λ.U T2 Es := edgesCover_of hEF hfrom hTC2
  obtain ⟨rec, s, -, size, count, slots⟩ := hPD T2 (List.prefix_refl _) hS2.state.run
  obtain ⟨r1, r2, r3, r4, r5⟩ := hroomG heap2 gl P Es hGR hEsS (size.trans count)
  have hPs : ∀ x ∈ P, x < ps2.length := by
    intro x hx
    obtain ⟨σ, -, hσ⟩ := slots x hx
    exact (List.getElem?_eq_some_iff.mp hσ).1
  have hiff' : ∀ τ, GlobalRead w Φ.instance.definition l τ ↔ GlobalsHold ps2 P Es τ := by
    rw [← hdv, ← hu]; exact hiff
  have hasked := globals_asked E hρ hd hgP hF hog rfl hT2 hEW hPW hEF hiff'
  have start : ∀ x ∈ P, ∀ p, ps2[x]? = some p → ∀ t, T2 <+: t → QueryTop.CallerAsk w π₀ t p := by
    intro x hx p atX t pre
    obtain ⟨ask,τ,_,done⟩ := hasked x hx p atX t pre
    refine ⟨ask,fun run => ?_⟩
    obtain ⟨σ,n,C,slot,_,inner,spells⟩ := hPW x hx
    cases Option.some.inj (slot.symm.trans atX)
    have read := globalRead_unswap E (spells_class E hEW.1 spells)
      ((hiff' _).mpr ⟨x,hx,p,n,C,slot,inner,spells,rfl⟩)
    exact .visit (.global (src.prefix (hT2.trans pre))
      ((openRead_iff_global w Φ l fb _).mpr ⟨hog,read⟩) (done_self E (hGM t run) done))
  refine spec_mono (with_call (globals_specL E hwe hGM hsite hS2.stateL hk
    (machRep_ps_mono hS2.pre (machRep_mono hS2.ext h)) hEB (nodesFixed_T_mono hS2.tpre hFx) gl
    hGR hPs hEW hPW (fun _ _ σ _ => hEns σ) start
    hUR hUE (size.trans count) hEsS r1 r2 r3 r4 r5)) ?_
  rintro res ⟨machineCall,ps3, T3, a1, a3, ms, Nd, hCS, keep, storage, history, hM3, hEB3, hFx3, hGE, hGMt, hmo, hwalk, hWM, hAE,
    -, -, hn3, hcl3, hgv3, -, -, -⟩
  have hp23 := hCS.pre
  have hT23 := hCS.tpre
  have hclean : ∀ n, a3.nodes ≤ n → a3.places n = [] := by
    intro n hn
    have h1 := hGMt.old.1
    rw [hGMt.beyond n hn, hGE.beyond n (by omega), hcl n (by have := hGE.old.1; omega)]
  have charged : VisitSequence nodes W.ctx w wid π₀ ps T ps3 T3 [⟨W,heap,ps,T,dd,u⟩] := by
    let v : GlobalVisitInput := ⟨W,heap,ps,T,dd,u⟩
    have occurred : v.Occurred nodes W.ctx w wid π₀ :=
      ⟨rfl,hW.rep,hW.run,⟨Φ,fb,ρ,hdv.symm,hu.symm ▸ hog,hu.symm ▸ src⟩,_,globalCall,produced⟩
    intro H law seen initial
    apply history (H (seen ++ [v])) (law.global v occurred hS2.tpre hS2.pre physical initial)
    rintro before after t tf p id pre run grow kept ⟨x,hx,atX⟩ made prior
    obtain ⟨σ,n,C,slot,_,inner,spells⟩ := hPW x hx
    cases Option.some.inj (slot.symm.trans atX)
    have read := globalRead_unswap E (spells_class E hEW.1 spells)
      ((hiff' _).mpr ⟨x,hx,p,n,C,slot,inner,spells,rfl⟩)
    obtain ⟨_,τ,_,done⟩ := hasked x hx p slot t pre
    have self := done_self E (hGM t run) done
    exact law.ordinary run grow kept ⟨p,p,.global (src.prefix (hT2.trans pre))
      ((openRead_iff_global w Φ l fb _).mpr ⟨hog,read⟩) self,.inl rfl⟩ made prior
  refine ⟨ps3, T3, a3, hS2.trans hCS,
    ⟨dd,charged,i4,gl,W2,heap2,frameCall,defCall,globalCall,machineCall,storage,keep⟩, hM3, hEB3, hFx3, hWM, hAE,
    by rw [hGMt.same.2.1, hGE.same.1], ?_, hn3, hcl3, hgv3, hclean, ?_, ?_, ?_, ?_⟩
  · intro n hn he hb
    by_cases hna : n < a.nodes
    · obtain ⟨eb, ee, -⟩ := hAE.old n hna
      rw [eb] at hb ⊢
      exact (hT2.trans hT23).subset (hCR n hna (ee.symm.trans he) hb)
    apply hT23.subset
    by_cases hn1 : n < a1.nodes
    · have eb := (hGMt.old.2 n hn1).1
      obtain ⟨-, -, k, hk, ek⟩ := hGE.fresh n (by omega) hn1
      rw [eb] at hb ⊢
      rcases ek with ek | ek
      · rw [ek] at hb ⊢
        exact (hfrom k hk).resolve_left hb
      · rw [ek]
        exact List.mem_of_find?_eq_some (hEF _ _ _ hk).1
    · obtain ⟨-, mm, hm, eb⟩ := hGMt.fresh n (by omega) hn
      obtain ⟨x, hx, b, hi, hinn, er, -⟩ := hmo mm hm
      obtain ⟨σ, b', C, hi', hf, hinn', -⟩ := hPW x hx
      rw [hi] at hi'
      cases hi'
      rw [eb, er] at hb ⊢
      rcases hinn with ⟨hz, -⟩ | ⟨hr, -⟩
      · simp [hz] at hb
      · exact List.mem_of_find?_eq_some (hf b hr)
  · intro n h1 h2
    by_cases hn1 : n < a1.nodes
    · rw [(hGMt.old.2 n hn1).2.1]; exact (hGE.fresh n h1 hn1).1
    · exact (hGMt.fresh n (by omega) h2).1
  · intro n σ hn hσ
    rcases hGMt.places n σ hσ with h1 | ⟨mm, hmm, e1, e2, e3, e4⟩
    · by_cases hna : n < a.nodes
      · obtain ⟨-, -, e⟩ := hGE.old.2 n hna
        rw [e] at h1
        exact Or.inl ⟨hna, h1⟩
      · by_cases hna1 : n < a1.nodes
        · obtain ⟨-, e, -⟩ := hGE.fresh n (by omega) hna1
          rw [e] at h1
          simp at h1
        · rw [hGE.beyond n (by omega), hcl n (by omega)] at h1
          simp at h1
    · right
      obtain ⟨x, hx, n', hx', hinn, hR, hfol⟩ := hmo mm hmm
      have hnl : n' ≤ (Place.path mm.2).length := by
        rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
        · omega
        · exact hr.le_length
      subst e1
      obtain ⟨π2, n2, C, hπ2, -, hinn2, hsp⟩ := hPW x hx
      rw [hx'] at hπ2
      cases hπ2
      have hnn : n2 = n' := innermost_unique hinn2 hinn
      subst hnn
      have hgr : GlobalRead w Φ.instance.definition l mm.2 :=
        globalRead_unswap E (spells_class E hEW.1 hsp)
          ((hiff' _).mpr ⟨x, hx, mm.2, n2, C, hx', hinn2, hsp, rfl⟩)
      refine ⟨⟨fun T'' hT'' => hasked x hx _ hx' T'' (hT23.trans hT''), ?_, ?_, e3,
        List.mem_of_getElem? (getElem?_of_prefix hp23 hx')⟩,
        (openRead_iff_global w Φ l fb _).mpr ⟨hog, hgr⟩, hfol, ?_⟩
      · rw [e2, hR, List.length_take, min_eq_left hnl]; exact hinn
      · rw [e2, hR]; exact List.take_prefix _ _
      · obtain ⟨es, m, hcw, hmem, hbm, hem, h0m⟩ := hwalk x hx mm.2 hx' hfol n2 C hinn2 hsp
        by_cases hR0 : (Place.path mm.2).take n2 = []
        · rw [e4 (by rw [hR]; exact hR0)]
          exact ⟨[], [], CWalk.nil 0⟩
        · have hm : m < a3.nodes := by
            by_contra hc
            rw [hclean m (by omega)] at hmem
            simp at hmem
          have := class_unique hM3 hCS.state.wf hn hm e3 hem (by rw [e2, hR, hbm])
            (by rw [e2, hR]; exact hR0)
          subst this
          exact ⟨es, C, hcw⟩
  · intro x hx
    rw [hGMt.same.1] at hx
    rcases hGE.edges.2 x hx with h1 | ⟨k, hk, e1, e2, e3, e4, e5, e6, e7⟩
    · exact Or.inl h1
    · right
      obtain ⟨-, dd, hoc⟩ := hEW.1 k.1 k.2.1 k.2.2 hk
      obtain ⟨f1, f2, -⟩ := hGMt.old.2 x.1 e2
      obtain ⟨g1, g2, -⟩ := hGMt.old.2 x.2.2 e3
      have hn13 := hGMt.old.1
      constructor
      · unfold ClassEdgeOK
        refine ⟨by omega, by omega, by rw [e1]; exact hEW.2 k hk, ⟨dd, ?_, ?_⟩, by rw [g2]; exact e7⟩
        · rw [f1, e4, e1]; exact hoc.root1
        · rw [f1, e4, e1, g1, e5]; exact hoc
      · unfold ClassInsertion
        dsimp only
        rw [f1, e4, e1, g1, e5, f2, g2]
        have sub : [k] ⊆ Es := by simpa using hk
        obtain ⟨d, l, root⟩ := hrootAt k hk
        exact ⟨by omega, by omega, e6, e7,
          ⟨fun f p t hm => hEW.1 f p t (sub hm), fun z hm => hEW.2 z (sub hm)⟩,
          edgesFirstMet_mono hT23 (fun f p t hm => hEF f p t (sub hm)),
          d, l, globalRootAt_mono hT23 root⟩
  · intro τ hq hf
    obtain ⟨-, hgr⟩ := (openRead_iff_global w Φ l fb τ).mp hq
    obtain ⟨x, hx, σ, n, C, hσ, hinn, hsp, rfl⟩ := (hiff' τ).mp hgr
    have hG3 : GoodMet w T3 := hGM T3 hCS.state.run
    have hFτ := region_openRead E hgP hF hq
    have hxd := global_hx E hEW (edgesFirst_of_met (edgesFirstMet_mono hT23 hEF)) hinn hsp hFτ
    have hFσ : HoldF (Region w) σ.frame :=
      (loop_inv E hG3 (firstMet_choice E (goodMet_roots hG3)) hxd.choose_spec.1 hFτ
        (fixedIn_zero T3 _)).1
    have hfσ := (follows_global E hEW hinn hsp hFσ kind).mpr hf
    obtain ⟨es, mn, hcw, hmem, hb⟩ := hwalk x hx σ hσ hfσ n C hinn hsp
    refine ⟨es, mn, C, σ, hcw, hmem, ?_⟩
    simp only [unfoldP, hb]

end Lemma.Link.QueryClose
