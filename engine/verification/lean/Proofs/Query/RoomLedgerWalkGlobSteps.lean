module
public import Proofs.Machine.BytesCanonCalls
public import Proofs.Machine.Inserts
public import Proofs.Query.RoomLedgerReadSlots
public import Proofs.Query.RoomLedgerWalkGlobChild

/-! The room of the walks, route B, layer 5 (rw-run-4, job 2): **`World::global_steps` in the
ledger** (`global_steps_L`, the port of `global_steps_spec`).

One step per child, the child made canonical (`canonical_child_L`): the world keeps its ledger with
the table grown by at most one root per child, in place of the bound of the load. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap}

/-- **What the ledger needs of the children of the instance at `Kp`** under the tables `G`: every
child the walk may make, one part below `Kp`, covered (`GlobCoverAt`). -/
def ChildrenCover (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (w : World) (d l : Nat) (G : List Key → Prop) (Kp : Key) :
    Prop :=
  ∀ T' (I : Instance) rs, G T' → AInstanceAt w I.path I rs → Sited w I.path →
    ((∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l' j, I.path = Kp ++ [.label l', .position j]) →
    ∀ s : Finset Place, (∀ p, GlobalSlot w [] T' p → GlobalDem w d l p → p ∈ s) →
      GlobCoverAt P A N {U with places := s} w d l T' Kp I

def CanonicalSet (s : eval.query.table.IdSet) : Prop :=
  ∃ (V : eval.query.world.World), ∃ src, V.canonical_ids src = ok (s,V)

open Lemma.Machine.GlobalBytes

abbrev ReadCheck := eval.query.world.World → eval.query.table.IdSet → eval.query.table.IdSet → Prop

/-- Each active position owns the call on its actual child. No copy follows
a suspended lookup. The generated body equation fixes the successor. -/
def CanonDetail (work : RootWork) (copy : ReadCheck) (path : Usize)
    (children : Slice eval.query.world.Reached) (z : CanonCursor) : Prop :=
  ∃ W h gw out need i, z = gtup W h gw out need i ∧
    (need.isSome ∨ ¬ i < children.len ∨
      ∃ ch r V hv, children.val[i.val]? = some ch ∧
        W.canonical_child h path ch.«instance» = ok (r,V,hv) ∧
        ChildCanon work W h path ch.«instance» (r,V,hv) ∧
        match r with
        | .Err _ => True
        | .Ok _ => ∃ dst, V.canonical_ids ch.reads = ok (dst,V) ∧ copy V ch.reads dst)

abbrev CanonHistory (work : RootWork) (copy : ReadCheck) (k path : Usize)
    (children : Slice eval.query.world.Reached) :=
  Lemma.Machine.History (canonBody k path children) (fun z _ => CanonDetail work copy path children z)

def CanonResult (work : RootWork) (copy : ReadCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (k path : Usize) (children : Slice eval.query.world.Reached)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.GlobalWalk × eval.query.world.Globals) : Prop :=
  CanonHistory work copy k path children (gtup W h gw out none 0#usize)
    (gdone q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      (match q.1 with | .Ok _ => none | .Err p => some p))

def ReadRun : ReadCheck := fun _ _ dst => SmallReads dst

/-- The invariant of `global_steps` in the ledger after `c` children (`GInv` with the world ledger
for the bound of the load). -/
def GInvL (d l : Nat) (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (G : List Key → Prop)
    (Kp : Key) (k : Usize) (children : List eval.query.world.Reached)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (gw' : eval.query.world.GlobalWalk)
    (out' : eval.query.world.Globals) (c : Nat)
    (fin : List Key → List Place → List (Usize × Usize × eval.query.table.IdSet) → Prop) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧ W'.ctx = W.ctx ∧
    KeepsF W W' ∧ CanonChanges (indices W) (indices W') ∧
    ∃ ps' T' ob', ps <+: ps' ∧ T <+: T' ∧ WalkAlloc w d l [] T' ps ps' ∧ T'.length ≤ T.length + c ∧ G T' ∧
      WorldLedger nodes P A N U heapB heap' W' w wid ps' T' rs ob' ps'.toFinset ∧
      (∀ t, Lemma.Machine.Inserts t gw.index → Lemma.Machine.Inserts t gw'.index) ∧
      (∀ t, Lemma.Machine.Inserts t gw.made → Lemma.Machine.Inserts t gw'.made) ∧
      gw'.own = gw.own ∧ out'.places = out.places ∧
      InstIndex gw'.insts.val gw'.index ∧ Lemma.Machine.TableHolds gw'.made out'.edges.val ∧
      gw.insts.val <+: gw'.insts.val ∧ gw'.insts.val.length ≤ gw.insts.val.length + c ∧
      out.edges.val <+: out'.edges.val ∧ out'.edges.val.length ≤ out.edges.val.length + c ∧
      (∀ e ∈ out'.edges.val, e ∈ out.edges.val ∨ (EdgeKeyOk w T' heap' e ∧ EdgeRoot T' heap' e)) ∧
      ∃ news, gw'.steps.val = gw.steps.val ++ news ∧ news.length ≤ c ∧ (∀ st ∈ news, CanonicalSet st.2.2) ∧
        (∀ (j : Nat) st, news[j]? = some st → ∃ ch, children[j]? = some ch ∧
          StepOut nodes w T' Kp heap' W gw'.insts.val out'.edges.val k ch st) ∧
        (∀ (j : Nat) ci, gw'.insts.val[j]? = some ci → gw.insts.val.length ≤ j →
          ∃ st ∈ news, st.2.1.val = j) ∧
        fin T' ps' news

theorem gInvL_le {d l} {w : World} {wid : Bool} {rs : Runs} {G : List Key → Prop} {Kp : Key} {k : Usize}
    {children : List eval.query.world.Reached} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {gw : eval.query.world.GlobalWalk}
    {out : eval.query.world.Globals} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    {gw' : eval.query.world.GlobalWalk} {out' : eval.query.world.Globals} {c c' : Nat}
    {fin : List Key → List Place → List (Usize × Usize × eval.query.table.IdSet) → Prop} (hc : c ≤ c')
    (h : GInvL d l nodes P A N U heapB w wid rs G Kp k children W heap ps T gw out W' heap' gw' out' c
      fin) :
    GInvL d l nodes P A N U heapB w wid rs G Kp k children W heap ps T gw out W' heap' gw' out' c'
      fin := by
  obtain ⟨h1, h2, h3, h4, h5, changes, ps', T', ob', h7, h8, slots, h9, h10, h11, ix, made, h13, h14, h15, h16, h17,
    h18, h19, h20, h20e, news, h21, h22, built, h23, h24, h25⟩ := h
  exact ⟨h1, h2, h3, h4, h5, changes, ps', T', ob', h7, h8, slots, by omega, h10, h11, ix, made, h13, h14, h15, h16, h17,
    by omega, h19, by omega, h20e, news, h21, by omega, built, h23, h24, h25⟩

/-- **The loop of `global_steps` in the ledger**: `GInvL` after every child, until a child needs a
place. -/
theorem global_steps_loop_L (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap) {wid : Bool} {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) {G : List Key → Prop} {d l : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj}
    (hc : WCtx nodes W.ctx w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N U heapB heap W w wid ps T rs ob ps.toFinset) (hG : G T)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A' (Reach w))
    {k path : Usize} {Kp : Key} (hp : PathRep heap path.val Kp)
    (children : Slice eval.query.world.Reached)
    (hch : ∀ (c : Nat) ch, children.val[c]? = some ch → ChildIn nodes w d l Kp heap W ch)
    (hfxP : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (hcov : ChildrenCover P A N U w d l G Kp)
    (fund : ∀ t, G t → T <+: t → GlobalFunds P A N w [] t ps)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (hix : InstIndex gw.insts.val gw.index) (hmade : Lemma.Machine.TableHolds gw.made out.edges.val)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hroomI : gw.insts.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomS : gw.steps.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomE : out.edges.val.length + children.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.global_steps_loop W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
      W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals
      W.global_sets heap k path children gw out none 0#usize ⦃ s =>
      CanonHistory RootRun ReadRun k path children (gtup W heap gw out none 0#usize) s ∧
      ∃ W' heap' gw' out' need, s = gdone W' heap' gw' out' need ∧
        GInvL d l nodes P A N U heapB w wid rs G Kp k children.val W heap ps T gw out W' heap' gw' out'
          children.val.length (fun T' ps' news => match need with
            | none => news.length = children.val.length
            | some q => ∃ σ, PlaceRep nodes heap' q σ ∧ (∃ R, GlobalRootAt w d l T' R ∧ WalkDem w (ToRoot R) σ) ∧ Unfin W' ps' σ) ⦄ := by
  have hL := ledger_load_of_place_count h.ledger hw (Dr := Dr) {hf.toStaticFits with}
    ((fund T hG (List.prefix_refl _)).length h.rep.table.2.1)
  unfold wlR at hL
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  unfold eval.query.world.World.global_steps_loop
  apply Lemma.Machine.history (measure := fun s => children.val.length + 1 - gIdx s)
    (inv := fun s => ∃ W' heap' gw' out' need c, s = gtup W' heap' gw' out' need c ∧
      c.val ≤ children.val.length ∧
      GInvL d l nodes P A N U heapB w wid rs G Kp k children.val W heap ps T gw out W' heap' gw' out'
        c.val (fun T' ps' news => match need with
          | none => news.length = c.val
          | some q => ∃ σ, PlaceRep nodes heap' q σ ∧ (∃ R, GlobalRootAt w d l T' R ∧ WalkDem w (ToRoot R) σ) ∧ Unfin W' ps' σ))
  · rintro s ⟨W', heap', gw', out', need, c, rfl, hcl, hinv⟩
    dsimp only [gtup,canonBody]
    unfold eval.query.world.World.global_steps_loop.body
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨⟨W',heap',gw',out',some q,c,rfl,.inl rfl⟩,W', heap', gw', out', some q, rfl, gInvL_le hcl hinv⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : c < Slice.len children
      · simp only [hlt, ↓reduceIte]
        have hlt' : c.val < children.val.length := by simpa using hlt
        obtain ⟨he0, hw0, hcs0, hctx0, hK0, changes, ps0, T0, ob0, hps0, hT0, slots0, hTl0, hG0, h0, ix, made, hown0,
          hpl0, hix0, hmd0, hip0, hil0, hep0, hel0, hek0, news, hst0, hnl, built, hnews, hnew, hfin⟩ := hinv
        simp only at hfin
        step with Slice.index_usize_spec children c (by simpa using hlt') as ⟨ch, hch'⟩
        have hchx : children.val[c.val]? = some ch := by
          rw [List.getElem?_eq_getElem hlt']; simp [hch']
        obtain ⟨I, rs', xs, hI, hai, hsI, hstp, hnamed, hxs, hdec⟩ := hch c.val ch hchx
        have hfx0 : ∀ n, RootAt Kp n →
            T0.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n) := by
          intro n hn
          obtain ⟨U, rfl⟩ := hT0
          exact find_append (hfxP n hn)
        obtain ⟨s,cap,inside,add,allowed⟩ := ((fund T0 hG0 hT0).advance slots0).operands d l
        have atChild : WorldLedger nodes P A N {U with places := s} heapB heap' W' w wid ps0 T0 rs ob0 s U.places :=
          ⟨h0.rep,{h0.ledger with places := inside},h0.mat,h0.fams⟩
        step with (with_call (canonical_child_L (W := W') hn E h64 (fits_slots hf cap) (hctx0 ▸ hc)
          (hctx0 ▸ gv_requestRep_ext he0 hreq) (hctx0 ▸ hsite) hw0 hcs0 atChild hReach
          (gv_pathRep_ext he0 hp) (gv_instanceRep_ext he0 hI) hai hsI hstp hfx0 hnamed hroom
          (hcov T0 I rs' hG0 hai hsI hstp s (fun p slot dem => add p slot (.inl dem))) allowed)) as ⟨r, W1, heap1, childCall,childRun,hpost1⟩
        obtain ⟨he1, hw1, hcs1, hctx1, hK1, ps1, T1, ob1, hps1, hT1, slots1, hTor, h1, hout⟩ := hpost1
        have physical : WorldLedger nodes P A N U heapB heap1 W1 w wid ps1 T1 rs ob1 ps1.toFinset :=
          ⟨h1.rep,{h1.ledger with places := fun _ mem => List.mem_toFinset.mpr mem},h1.mat,h1.fams⟩
        have hTl1 : T1.length ≤ T0.length + 1 := by
          rcases hTor with rfl | ⟨R, -, rfl⟩
          · omega
          · exact ins_length_le w T0 R
        have hG1 : G T1 := by
          rcases hTor with rfl | ⟨R, hR, rfl⟩
          · exact hG0
          · exact hGc T0 R hG0 hR
        obtain ⟨c1, hc1e, hc1v⟩ := usize_add_ok (x := c) (y := 1#usize) (by
          have := children.property; simp; omega)
        have hc1' : c1.val = c.val + 1 := by simpa using hc1v
        have hc1s : (c + 1#usize) ⦃ y => y = c1 ⦄ := by rw [hc1e]; exact ok_eq_spec c1
        have hnews1 : ∀ (j : Nat) st, news[j]? = some st → ∃ ch, children.val[j]? = some ch ∧
            StepOut nodes w T1 Kp heap1 W gw'.insts.val out'.edges.val k ch st := by
          intro j st hj
          obtain ⟨ch0, h1, h2⟩ := hnews j st hj
          exact ⟨ch0, h1, stepOut_mono he1 hT1 (List.prefix_refl _) (List.prefix_refl _) h2⟩
        cases r with
        | Err q =>
          simp only
          step with hc1s as ⟨c2, hc2⟩
          subst hc2
          refine ⟨⟨W',heap',gw',out',none,c,rfl,.inr (.inr
            ⟨ch,.Err q,W1,heap1,hchx,childCall,(childRun plan).1,trivial⟩)⟩,⟨W1, heap1, gw', out', some q, c2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, by omega, heapExtends_trans he0 he1, hw1, hcs1, hctx1.trans hctx0,
            keepsF_trans hK0 hK1, changes.trans (childRun plan).2, ps1, T1, ob1, hps0.trans hps1, hT0.trans hT1, slots0.trans hT1 slots1, by omega, hG1, physical,
            ix, made, hown0, hpl0, hix0, hmd0, hip0, by omega, hep0, by omega,
            fun e he => (hek0 e he).imp_right fun hx =>
              ⟨edgeKeyOk_ext he1 hT1 hx.1, edgeRoot_ext he1 hT1 hx.2⟩, news, hst0, by omega,
            built, hnews1, hnew, hout⟩, ?_⟩
          simp only [gIdx]
          omega
        | Ok p1 =>
          obtain ⟨ci, edge⟩ := p1
          simp only
          step with (with_call (steps_edge_spec W1 heap1 gw' out' edge hmd0 (by omega))) as
            ⟨q2, edgeCall, hW2, hh2, hgi2, hgx2, hgo2, hgs2, hop2, hmd2, hep2, hel2, hed2, hen2⟩
          obtain ⟨W2, heap2, gw2, out2⟩ := q2
          simp only at hW2 hh2 hgi2 hgx2 hgo2 hgs2 hop2 hmd2 hep2 hel2 hed2 hen2
          have nextMade : ∀ t, Lemma.Machine.Inserts t gw.made → Lemma.Machine.Inserts t gw2.made := by
            intro t prior
            cases edge with
            | none => cases Result.ok_injective edgeCall; exact made t prior
            | some e =>
              obtain ⟨⟨b,kt⟩,ins,rest⟩ := (bind_eq_ok ..).mp edgeCall
              obtain ⟨g,-,rest⟩ := (bind_eq_ok ..).mp rest
              cases Result.ok_injective rest
              exact (made t prior).step ins
          subst W2
          subst hh2
          have hix2 : InstIndex gw2.insts.val gw2.index := by rw [hgi2, hgx2]; exact hix0
          step with get_spec gw2.index (ci, 0#usize, 0#usize) hix2.1 as ⟨o, ho⟩
          step with (with_call (steps_index_spec gw2 ci o hix2 (by simpa using ho) (by rw [hgi2]; omega))) as
            ⟨q3, indexCall, hix3, hip3, hil3, hci3, hnew3⟩
          obtain ⟨v7, kt3, x⟩ := q3
          simp only at hix3 hip3 hil3 hci3 hnew3
          have nextIndex : ∀ t, Lemma.Machine.Inserts t gw.index → Lemma.Machine.Inserts t kt3 := by
            intro t prior
            have prev : Lemma.Machine.Inserts t gw2.index := hgx2.symm ▸ ix t prior
            cases o with
            | some j => cases Result.ok_injective indexCall; exact prev
            | none =>
              obtain ⟨⟨b,kt⟩,ins,rest⟩ := (bind_eq_ok ..).mp indexCall
              obtain ⟨v,-,rest⟩ := (bind_eq_ok ..).mp rest
              cases Result.ok_injective rest
              exact prev.step ins
          have hKW2 : KeepsF W W1 := keepsF_trans hK0 hK1
          have hdec2 : ∀ x ∈ xs, ∃ j : Usize, W1.canon.val[x]? = some (some j) := fun x hx => by
            obtain ⟨j, hj⟩ := hdec x hx
            exact ⟨j, hKW2.1.1.1.2.1 x j hj⟩
          have hxsl : xs.length ≤ ps.length := by
            refine nodup_length_le hxs.2.1 (fun x hx => ?_)
            obtain ⟨j, hj⟩ := hdec x hx
            rw [← h.rep.canonLen]
            exact (List.getElem?_eq_some_iff.mp hj).1
          step with (with_call (canonical_ids_spec W1 hxs hdec2 (by omega))) as ⟨q4, canonCall, hW4, ys, hys, hyse⟩
          obtain ⟨reads, W4⟩ := q4
          simp only at hW4 hys hyse canonCall
          subst hW4
          have hsl : gw2.steps.val.length = gw.steps.val.length + c.val := by
            rw [hgs2, hst0, List.length_append, hfin]
          step with alloc.vec.Vec.push_spec gw2.steps (k, x, reads) (by omega) as ⟨v8, hv8⟩
          step with hc1s as ⟨c2, hc2⟩
          subst hc2
          have heW : HeapExtends heap heap2 := heapExtends_trans he0 he1
          have hip3' : gw'.insts.val <+: v7.val := by rw [← hgi2]; exact hip3
          have hstep : StepOut nodes w T1 Kp heap2 W v7.val out2.edges.val k ch (k, x, reads) :=
            ⟨rfl, I, xs, gv_instanceRep_ext heW hI, hxs,
              ⟨T1, ci, edge, List.prefix_refl _, hout, hci3, hed2⟩,
              ys, hys, fun y => (hyse y).trans (canonIds_keeps hKW2.1.1.1 hdec y)⟩
          have small : SmallReads reads := by
            have len := (fund T hG (List.prefix_refl _)).length h.rep.table.2.1
            have price := (RoomCount.queryRoom_terms P A N).2.2.1.trans plan
            unfold roomCap bRecord at price
            refine ⟨ps,by omega,ys,hys,fun y hy => ?_⟩
            obtain ⟨i,-,j,slot,rfl⟩ := (canonIds_keeps hKW2.1.1.1 hdec y).mp ((hyse y).mp hy)
            obtain ⟨π,π',v,ks,-,atId,-⟩ := h.rep.canon i j slot
            exact (List.getElem?_eq_some_iff.mp atId).1
          refine ⟨⟨W',heap',gw',out',none,c,rfl,.inr (.inr
            ⟨ch,.Ok (ci,edge),W4,heap2,hchx,childCall,(childRun plan).1,reads,canonCall,small⟩)⟩,
            ⟨W4, heap2,
            { insts := v7, index := kt3, own := gw2.own, steps := v8, made := gw2.made }, out2,
            none, c2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, heW, hw1,
            hcs1, hctx1.trans hctx0, hKW2, changes.trans (childRun plan).2, ps1, T1, ob1, hps0.trans hps1,
            hT0.trans hT1, slots0.trans hT1 slots1, by omega, hG1, physical, nextIndex, nextMade, hgo2.trans hown0,
            hop2.trans hpl0, hix3, hmd2, hip0.trans hip3',
            by show v7.val.length ≤ _; rw [hgi2] at hil3; omega,
            hep0.trans hep2, by omega, ?_, news ++ [(k, x, reads)], ?_, by simp; omega, ?_, ?_, ?_,
            by simp [hfin, hc1']⟩, ?_⟩
          · intro e hem
            rcases hen2 e hem with hem | hem
            · exact (hek0 e hem).imp_right fun hx =>
                ⟨edgeKeyOk_ext he1 hT1 hx.1, edgeRoot_ext he1 hT1 hx.2⟩
            · refine Or.inr ⟨childOut_edge E (hGM T1 hG1) hai hsI hstp hnamed
                (fun n hn => find_of_prefix hT1 (hfx0 n hn)) (hem ▸ hout), ?_⟩
              obtain ⟨a, b, c'⟩ := e
              exact edgeRoot_of_childOut hT1 hfx0 hstp (hem ▸ hout)
          · rw [hv8, hgs2, hst0, List.append_assoc]
          · intro st mem
            rcases List.mem_append.mp mem with old | last
            · exact built st old
            cases List.mem_singleton.mp last
            exact ⟨W4,ch.reads,canonCall⟩
          · intro j st hj
            by_cases hjl : j < news.length
            · rw [List.getElem?_append_left hjl] at hj
              have hj' := hj
              obtain ⟨ch0, h1, h2⟩ := hnews1 j st hj'
              exact ⟨ch0, h1, stepOut_mono (heapExtends_refl _) (List.prefix_refl _) hip3' hep2 h2⟩
            · have hj' := hj
              rw [List.getElem?_append_right (by omega)] at hj'
              have hj0 : j - news.length = 0 := by
                have := (List.getElem?_eq_some_iff.mp hj').1
                simp at this; omega
              rw [hj0] at hj'
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
              subst hj'
              refine ⟨ch, ?_, hstep⟩
              have : j = c.val := by omega
              rw [this]
              exact hchx
          · intro j c' hj hle
            by_cases hjl : j < gw2.insts.val.length
            · obtain ⟨u, hu⟩ := hip3
              rw [← hu, List.getElem?_append_left hjl] at hj
              rw [hgi2] at hj
              obtain ⟨st, hst, hsj⟩ := hnew j c' hj hle
              exact ⟨st, List.mem_append_left _ hst, hsj⟩
            · have := hnew3 j c' hj (by omega)
              exact ⟨(k, x, reads), by simp, this.symm⟩
          · simp only [gIdx]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hce : c.val = children.val.length := by
          have : ¬ c.val < children.val.length := by simpa using hlt
          omega
        refine ⟨⟨W',heap',gw',out',none,c,rfl,.inr (.inl hlt)⟩,W', heap', gw', out', none, rfl, ?_⟩
        rw [← hce]
        exact hinv
  · exact ⟨W, heap, gw, out, none, 0#usize, rfl, by simp, heapExtends_refl _, hw, hcs, rfl,
      keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl, .refl, ps, T, ob, List.prefix_refl _,
      List.prefix_refl _, (fun _ mem => .inl mem), by simp, hG, h, fun _ path => path, fun _ path => path, rfl, rfl, hix, hmade, List.prefix_refl _, by simp,
      List.prefix_refl _, by simp, fun e he => Or.inl he, [], by simp, by simp, by simp, by simp,
      fun j ci hj hle => absurd (List.getElem?_eq_some_iff.mp hj).1 (by omega), by simp⟩

/-- **`World::global_steps` in the ledger** (`global_steps_loop_L`). -/
theorem global_steps_L (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap) {wid : Bool} {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) {G : List Key → Prop} {d l : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj}
    (hc : WCtx nodes W.ctx w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N U heapB heap W w wid ps T rs ob ps.toFinset) (hG : G T)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A' (Reach w))
    {k path : Usize} {Kp : Key} (hp : PathRep heap path.val Kp)
    (children : Slice eval.query.world.Reached)
    (hch : ∀ (c : Nat) ch, children.val[c]? = some ch → ChildIn nodes w d l Kp heap W ch)
    (hfxP : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (hcov : ChildrenCover P A N U w d l G Kp)
    (fund : ∀ t, G t → T <+: t → GlobalFunds P A N w [] t ps)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (hix : InstIndex gw.insts.val gw.index) (hmade : Lemma.Machine.TableHolds gw.made out.edges.val)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hroomI : gw.insts.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomS : gw.steps.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomE : out.edges.val.length + children.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.global_steps W heap k path children gw out ⦃ r =>
      CanonResult RootRun ReadRun W heap k path children gw out r ∧
      GInvL d l nodes P A N U heapB w wid rs G Kp k children.val W heap ps T gw out r.2.1 r.2.2.1
        r.2.2.2.1 r.2.2.2.2 children.val.length (fun T' ps' news => match r.1 with
          | .Ok _ => news.length = children.val.length
          | .Err q => ∃ σ, PlaceRep nodes r.2.2.1 q σ ∧ (∃ R, GlobalRootAt w d l T' R ∧ WalkDem w (ToRoot R) σ) ∧ Unfin r.2.1 ps' σ) ⦄ := by
  unfold eval.query.world.World.global_steps
  refine spec_bind (global_steps_loop_L hn E plan h64 hf hc hreq hsite hw hcs h hG hGM hGc hReach hp
    children hch hfxP hcov fund gw out hix hmade hroom hroomI hroomS hroomE) ?_
  rintro s ⟨run,W', heap', gw', out', need, rfl, hinv⟩
  cases need with
  | none => exact (spec_ok _).mpr ⟨run,hinv⟩
  | some q => exact (spec_ok _).mpr ⟨run,hinv⟩

end Lemma.Link.QueryWorld
