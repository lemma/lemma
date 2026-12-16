module
public import Proofs.Machine.BytesGraphRows
public import Proofs.Machine.BytesGraphUnits

/-! Storage at the query calls, including the Reach graph retained by Known. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Closure
open Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Link.QueryTop Lemma.Link.HeapSpec
open Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.QueryWorld Lemma.Link.RoomUnit
open Lemma.eval.query.graph

namespace Lemma.Machine

variable {nodes : List ir.program.Node} {base heap last : eval.heap.Heap}
  {cl : eval.query.machine.Closed} {a : AClosed} {W : eval.query.world.World}
  {w : World} {L : Limits} {g : eval.query.graph.KeyGraph}

/-- At any of the heaps seen during the graph loops. The appended vector
starts with the root segments, which may have spare capacity already. -/
def PartsStorage (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) : Prop :=
  (∀ x ∈ cl.edges.val, ∃ segs, eval.cells.path_segments heap x.path = ok segs ∧
    GraphRoom segs.val.length segBytes) ∧
  ∀ x ∈ cl.givens.val, ∃ own, own_parts heap x = ok own ∧ GraphRoom own.val.length segBytes ∧
    ∀ y ∈ cl.contexts.val, ∃ root whole, eval.cells.path_segments heap y.base = ok root ∧
      known_graph_loop0_loop0 own root 0#usize = ok whole ∧ whole.val = root.val ++ own.val ∧
      GraphRoom whole.val.length segBytes ∧
      ∀ i, VecFits (root.val ++ own.val.take i).length segBytes

def StartStorage (heap : eval.heap.Heap) (cl : eval.query.machine.Closed)
    (start : GraphBuilder) (av : alloc.vec.Vec Usize) (ctx : GraphBuilder) : Prop :=
  Growth start ctx ∧ GraphRoom av.val.length idBytes ∧ BuilderBytes ctx ∧ PartsStorage heap cl

theorem partsStorage (word : Usize.max = 2 ^ 64 - 1) (initial : GraphStart nodes base cl)
    (ext : HeapExtends base heap) (wf : WfHeap nodes heap) (bytes : HeapBytes heap) :
    PartsStorage heap cl := by
  obtain ⟨-,edge,given⟩ := initial heap ext wf bytes
  constructor
  · intro x hx
    obtain ⟨segs,call,fit⟩ := edge x hx
    exact ⟨segs,call,graphRoom fit (by decide)⟩
  intro x hx
  obtain ⟨own,call,fit,bases⟩ := given x hx
  refine ⟨own,call,graphRoom fit (by decide),?_⟩
  intro y hy
  obtain ⟨root,read,space⟩ := bases y hy
  have room : root.val.length + own.val.length ≤ Usize.max := by
    unfold VecFits segBytes isizeMax at space
    omega
  obtain ⟨whole,append,eq⟩ := spec_imp_exists (whole_loop_spec own root room)
  refine ⟨root,whole,read,append,eq,graphRoom (by rw [eq,List.length_append]; exact space) (by decide),?_⟩
  intro i
  rw [List.length_append,List.length_take]
  exact VecFits.mono space (by omega) le_rfl

theorem startStorage {start av ctx} (word : Usize.max = 2 ^ 64 - 1) (initial : GraphStart nodes base cl)
    (ext : HeapExtends base heap) (wf : WfHeap nodes heap) (bytes : HeapBytes heap)
    (new : GraphBuilder.new = ok start) (call : contexts heap start cl = ok (av,ctx)) :
    StartStorage heap cl start av ctx := by
  obtain ⟨⟨b,v,d,hb,eq,fit,room⟩,-⟩ := initial heap ext wf bytes
  rw [new,Result.ok.injEq] at hb
  subst b
  rw [call,Result.ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨Growth.contextsGrowth call,graphRoom fit (by decide),room,
    partsStorage word initial ext wf bytes⟩

/-- Each call to spells has two flag vectors of the same length. Include
the path copy even for entries which the first-entry test can skip. -/
def FilterStorage (last : eval.heap.Heap) (W : eval.query.world.World)
    (g : eval.query.graph.KeyGraph) : Prop :=
  ∀ e ∈ W.ctx.request.entries.val, ∃ segs hit, eval.cells.path_segments last e.1 = ok segs ∧
    GraphRoom segs.val.length segBytes ∧ g.spells segs.deref = ok hit ∧ GraphRoom g.nodes.val 1

theorem filterStorage {f} (wf : WfHeap nodes last) (bytes : HeapBytes last)
    (req : RequestRep last W.ctx.request f) (good : GraphWf g) (flags : GraphRoom g.nodes.val 1) :
    FilterStorage last W g := by
  intro e he
  obtain ⟨k,x,path,-⟩ := req.1 e he
  obtain ⟨segs,read,rep,len⟩ := spec_imp_exists (Encode.path_segments_spec last wf e.1 k path)
  have rel : List.Forall₂ SegRep segs.deref.val k := by simpa [alloc.vec.Vec.deref] using rep
  obtain ⟨hit,call,-⟩ := spec_imp_exists (spells_spec g good segs.deref rel)
  have := Lists.path_lt path
  have size := cells_le_of_bytes bytes
  exact ⟨segs,hit,read,graphRoom (by unfold VecFits segBytes isizeMax; omega) (by decide),call,flags⟩

def NeedPrefixes (a : AClosed) : Prop :=
  ∀ i b A E, NeedInv a i b A E → Sz b graphLimit ∧ A.ends.length ≤ 1

theorem needPrefixes (count : ∀ E, a.nodes +
    runCharge (edgeRuns a ++ givenRuns E (a.givens.filter neededSel)) + 1 ≤ graphLimit) :
    NeedPrefixes a := by
  intro i b A E inv
  have pre : A.runs <+: edgeRuns a ++ givenRuns E (a.givens.filter neededSel) := by
    rw [inv.runs]
    refine ⟨givenRuns E ((a.givens.drop i).filter neededSel), ?_⟩
    simp only [givenRuns,List.append_assoc,← List.map_append,← List.filter_append,List.take_append_drop]
  have size := runCharge_prefix pre
  have cap := count E
  have keys := inv.keys
  have ns := inv.nodes
  have pats := inv.pats
  have edges := inv.edges
  unfold runCharge at size cap pats edges
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,inv.ends_length⟩

def NeededStorage (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (g : eval.query.graph.KeyGraph) : Prop :=
  NeedPrefixes a ∧ ∃ start av ctx raw, NeededBuild heap cl a g start av ctx raw ∧
    StartStorage heap cl start av ctx ∧ Growth ctx raw ∧ Finished start raw g

theorem neededStorage (word : Usize.max = 2 ^ 64 - 1) (initial : GraphStart nodes heap cl)
    (wf : WfHeap nodes heap) (bytes : HeapBytes heap) (pre : NeedPrefixes a)
    (built : ∃ start av ctx raw, NeededBuild heap cl a g start av ctx raw) :
    NeededStorage heap cl a g := by
  obtain ⟨start,av,ctx,raw,run⟩ := built
  refine ⟨pre,start,av,ctx,raw,run,?_⟩
  obtain ⟨A,E,new,call,loopEq,inv,done⟩ := run
  have init := startStorage word initial (heapExtends_refl _) wf bytes new call
  have path := Growth.needed loopEq
  obtain ⟨sz,ends⟩ := pre _ _ _ _ inv
  exact ⟨init,path,finished word new (init.1.trans path) inv.rep sz ends done⟩

noncomputable def baseCharge (a : AClosed) : Nat := a.nodes + runCharge (edgeRuns a) + 1

def KnownCount (W : eval.query.world.World) (w : World) (L : Limits) (a : AClosed) : Prop :=
  baseCharge a + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a +
    QueryGraphKnown.reqParts w.ctx.req ≤ graphLimit

theorem givenLimit (cap : KnownCount W w L a) : a.givens.length ≤ graphLimit := by
  unfold KnownCount givenBudget at cap
  omega

theorem lpSize {sel ends i b walked} (cap : KnownCount W w L a)
    (lp : LP nodes w L base a sel ends (TW W w.ctx L.rows) (baseCharge a) i heap b walked) :
    ∃ A, BuilderRep b A ∧ Sz b graphLimit ∧ A.ends.length ≤ 1 := by
  obtain ⟨direct,walks,A,E,I,sz,-⟩ := lp.st
  have rows : rowParts (emittedPool w.ctx L a) direct ≤ rowBudget w.ctx L a := rowParts_le _
  have pay := givenBudget_take sel w.ctx (TW W w.ctx L.rows) a.givens i
  unfold KnownCount at cap
  exact ⟨A,I.rep,sz.mono (by omega),I.ends_le⟩

def WalkStorage (kt : eval.table.KeyTable) (gs : Nat) : Prop :=
  ∃ walked, IndexHistory kt walked ∧ walked.entries.val.length ≤ gs

theorem walkStorage {kt gs b c} (word : Usize.max = 2 ^ 64 - 1)
    (new : eval.table.KeyTable.new = ok kt) (len : gs ≤ graphLimit)
    (path : Growth.WalkGrowth b c kt gs) : WalkStorage kt gs := by
  obtain ⟨-,walked,h,k⟩ := path
  exact ⟨walked,indexHistory word new h (k.trans len),k⟩

/-- Both given loops and the subsequent request loop. The heap of a
given prefix is an extension with the very same cells as the initial heap. -/
def GivenPrefixes (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World)
    (L : Limits) (base : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed) : Prop :=
  ∀ sel ends i heap b walked,
    LP nodes w L base a sel ends (TW W w.ctx L.rows) (baseCharge a) i heap b walked →
    (∃ A, BuilderRep b A ∧ Sz b graphLimit ∧ A.ends.length ≤ 1) ∧
    IndexRoom walked ∧ PartsStorage heap cl

theorem sameCellsBytes (ext : HeapExtends base heap) (wf : WfHeap nodes heap)
    (cells : heap.cells.val.length ≤ base.cells.val.length) (small : CellsSmall base)
    (fit : VecFits base.cells.val.length keyedIndexBytes) : HeapBytes heap := by
  have eq := ext.1.eq_of_length (Nat.le_antisymm ext.1.length_le cells)
  exact heapBytes_of_cells wf (by unfold CellsSmall; rw [← eq]; exact small)
    (VecFits.mono fit cells le_rfl)

theorem givenPrefixes (word : Usize.max = 2 ^ 64 - 1) (initial : GraphStart nodes heap cl)
    (cap : KnownCount W w L a) (ext : HeapExtends heap base)
    (cells : base.cells.val.length ≤ heap.cells.val.length) (small : CellsSmall heap)
    (fit : VecFits heap.cells.val.length keyedIndexBytes) : GivenPrefixes nodes W w L base cl a := by
  intro sel ends i h b walked lp
  have hx := heapExtends_trans ext lp.hx
  have bytes := sameCellsBytes hx lp.hw (lp.cells.trans cells) small fit
  have limit := lp.wk.2.2.trans ((List.length_take_le i a.givens).trans (lp.le.trans (givenLimit cap)))
  refine ⟨lpSize cap lp,⟨graphFit limit (by decide),?_⟩,partsStorage word initial hx lp.hw bytes⟩
  unfold graphLimit at limit
  unfold VecFits slotBytes isizeMax
  omega

def RequestPrefixes (W : eval.query.world.World) (w : World) (L : Limits)
    (last : eval.heap.Heap) (a : AClosed) : Prop :=
  ∀ R direct walks E i b,
    LQ last W.ctx.request.entries.val R a (a.givens.filter (knownSel w.ctx a)) direct walks
      w.ctx.prog.root L.rows E (baseCharge a +
        givenBudget (knownSel w.ctx a) w.ctx (TW W w.ctx L.rows) a.givens +
        rowParts (emittedPool w.ctx L a) direct) i b →
    ∃ A, BuilderRep b A ∧ Sz b graphLimit ∧ A.ends.length ≤ 1

theorem requestPrefixes (cap : KnownCount W w L a) (req : RequestRep last W.ctx.request w.ctx.req)
    (fin : ∃ S : Finset Key, ∀ k, w.ctx.req k ≠ none → k ∈ S) : RequestPrefixes W w L last a := by
  rintro R direct walks E i b ⟨-,dq,ks,A,I,sz,-,nd,keys⟩
  have supplied := sum_le_reqParts fin nd (fun k hk => by
    obtain ⟨⟨j,-,e,he,hp⟩,-⟩ := (keys k).mp hk
    exact (entry_iff_req req k).mp ⟨j,e,he,hp⟩)
  have rows : rowParts (emittedPool w.ctx L a) direct ≤ rowBudget w.ctx L a := rowParts_le _
  have pay := givenBudget_mono (gs := a.givens) (sel := knownSel w.ctx a) (sel' := allSel)
    (List.Subset.refl _) le_rfl (fun _ _ _ => rfl) w.ctx (TW W w.ctx L.rows)
  unfold KnownCount at cap
  exact ⟨A,I.rep,sz.mono (by omega),I.ends_le⟩

/-- Consultations with no declaration or no supplied value skip shape.
A false shape returns before row_keys, independently of the open walk. -/
def ShapeVisit (W : eval.query.world.World) (v : Consultation) :=
  ∃ decl, W.ctx.member v.x.definition v.x.label = ok decl ∧
    ∀ m id, decl = some m → v.x.supplied = some id → ∃ p b,
      W.table.place v.x.place = ok p ∧
      eval.given.shape_of_member W.ctx v.heap p.frame v.x.label m.ty id = ok b ∧
      GlobalBytes.ShapeMember W.ctx v.heap p.frame v.x.label m.ty id b ∧
      (b = true → ∃ keys h, row_keys W.ctx v.heap id = ok (keys,h))

theorem shapeVisit {ps ends v} (env : CEnv nodes W w L base ps)
    (issued : Consulted nodes W w L base cl a ends v) : ShapeVisit W v := by
  have call := issued.call
  unfold consults_rows at call
  obtain ⟨flag,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨opt,member,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨opt,member,?_⟩
  rintro m id rfl supplied
  have V := vEnv_of_w env.wc env.wh env.rep.2.1
  have decl := spec_at (given_member V.prog V.tables v.x.definition v.x.label) member
  split at decl
  · cases decl
  rename_i D hd
  split at decl
  · cases decl
  rename_i md hm
  obtain ⟨mr,eq,rep⟩ := decl
  cases Option.some.inj eq
  have space := memberTypeSpace env.rep.1.2 hd hm rep.2.1
  simp only [supplied] at call
  obtain ⟨p,atPlace,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,check,call⟩ := (bind_eq_ok ..).mp call
  have val := issued.supplied
  rw [supplied] at val
  cases present : v.givenAt.supplied with
  | none => rw [present] at val; exact val.elim
  | some x =>
    rw [present] at val
    obtain ⟨k,req⟩ := issued.source x present
    have cap := env.rep.2.2.2.2.1 k x req
    refine ⟨p,b,atPlace,check,GlobalBytes.shapeMember
      ⟨w.ctx,V.prog,V.rep.2,
      .of_small (Nat.le_of_not_gt fun lt => env.set.planned.hsmall (Or.inr (Or.inl lt))),
      env.set.planned.haccepted.htyped.2.1⟩ issued.wf space val cap check,?_⟩
    rintro rfl
    simp only [↓reduceIte] at call
    obtain ⟨⟨keys,h⟩,rows,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨keys,h,rows⟩

/-- The issued calls, including both sides of the walked insertion.
Copies at a row-loop prefix cover the extra site lookup on a fallback. -/
structure ConsultBuffers (nodes : List ir.program.Node) (W : eval.query.world.World)
    (w : World) (L : Limits) (ends : Ends) (first : eval.table.KeyTable)
    (v : Consultation) : Prop where
  prior : IndexHistory first v.walked
  updated : IndexHistory first v.updated
  shape : ShapeVisit W v
  rows : RowVisit nodes W w.ctx v
  sites : SiteVisit W w.ctx L ends v
  units : UnitVisit W w.ctx ends v
  copies : ∀ h, HeapExtends v.heap h → WfHeap nodes h →
    h.cells.val.length ≤ v.heap.cells.val.length →
    ∀ id : Usize, ∀ k, PathRep h id.val k → PathCopy h id k

def ConsultStorage (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World)
    (L : Limits) (base : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (ends : Ends) (first : eval.table.KeyTable) (last : eval.heap.Heap)
    (updated : eval.table.KeyTable) : Prop :=
  (∃ ps, CEnv nodes W w L base ps) ∧ (∃ edges, SiteStorage W edges) ∧
  Consultations nodes W w L base cl a ends first (ConsultBuffers nodes W w L ends first)
    a.givens.length last updated ∧ IndexHistory first updated

/-- Use a concrete given index to select a call, even when the same
member was reached in more than one context. -/
theorem ConsultStorage.atIndex {first last ends updated}
    (calls : ConsultStorage nodes W w L base cl a ends first last updated)
    (i : Nat) (hi : i < a.givens.length) :
    ∃ v, v.index = i ∧ Consulted nodes W w L base cl a ends v ∧
      ConsultBuffers nodes W w L ends first v := by
  obtain ⟨-,-,visits,-⟩ := calls
  generalize a.givens.length = n at visits hi
  induction visits with
  | start => omega
  | step v prev issued buffers ih =>
    by_cases h : v.index = i
    · exact ⟨v,h,issued,buffers⟩
    exact ih (by omega)

theorem consultStorage {ps first ends updated} (word : Usize.max = 2 ^ 64 - 1)
    (env : CEnv nodes W w L base ps) (limits : ConsultLimits w.ctx L a)
    (rep : ClosedRep W.ctx.request.values.val base ps cl a)
    (cap : KnownCount W w L a) (new : eval.table.KeyTable.new = ok first)
    (ext : HeapExtends heap base) (cells : base.cells.val.length ≤ heap.cells.val.length)
    (small : CellsSmall heap) (fit : VecFits heap.cells.val.length keyedIndexBytes)
    (visits : Consultations nodes W w L base cl a ends first (fun _ => True)
      a.givens.length last updated) : ConsultStorage nodes W w L base cl a ends first last updated := by
  obtain ⟨edges,sites⟩ := siteStorage env
  refine ⟨⟨ps,env⟩,⟨edges,sites⟩,?_⟩
  generalize a.givens.length = n at visits ⊢
  induction visits with
  | start =>
    obtain ⟨t,eq,empty,-⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
    rw [new,Result.ok.injEq] at eq
    subst t
    exact ⟨.start,indexHistory word new .refl (by simp [empty])⟩
  | step v prev issued check ih =>
    obtain ⟨path,prior⟩ := ih
    obtain ⟨-,ins,len⟩ := Growth.consult issued.call
    have le := issued.prior.2.2.trans (List.length_take_le ..)
    have lt := (List.getElem?_eq_some_iff.mp issued.abstractGiven).1
    have total := givenLimit cap
    have next := indexHistory word new (prior.1.trans ins) (by omega)
    have hx := heapExtends_trans ext issued.ext
    have sz := issued.cells.trans cells
    have bytes := sameCellsBytes hx issued.wf sz small fit
    have mem := List.mem_of_getElem? issued.abstractGiven
    refine ⟨.step v path issued ⟨prior,next,shapeVisit env issued,
      rowVisit word (env.mono issued.ext issued.wf) limits bytes mem issued.supplied issued.source,
      siteVisit word limits sites mem issued.site,unitVisit env sites rep issued,?_⟩,next⟩
    intro h more wf size id k hp
    exact pathCopy wf (sameCellsBytes (heapExtends_trans hx more) wf (size.trans sz) small fit) hp

def ReachStorage (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World) (L : Limits)
    (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (g : eval.query.graph.KeyGraph) (mid : eval.heap.Heap) : Prop :=
  GivenPrefixes nodes W w L heap cl a ∧ ∃ start av ctx kt raw,
    ReachBuild nodes W w L heap cl a g mid start av ctx kt raw ∧
    StartStorage heap cl start av ctx ∧ Growth ctx raw ∧ WalkStorage kt cl.givens.val.length ∧
    Finished start raw g ∧
    ∃ updated, ConsultStorage nodes W w L heap cl a .All kt mid updated

def KnownStorage (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World) (L : Limits)
    (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (g : eval.query.graph.KeyGraph) (last : eval.heap.Heap) : Prop :=
  KnownCount W w L a ∧ ∃ spelled mid start av ctx kt fallback walked raw,
    KnownBuild nodes W w L heap cl a g last spelled mid start av ctx kt fallback walked raw ∧
    ReachStorage nodes W w L heap cl a spelled mid ∧ FilterStorage last W spelled ∧
    GivenPrefixes nodes W w L mid cl a ∧ StartStorage mid cl start av ctx ∧
    WalkStorage kt cl.givens.val.length ∧ Growth ctx fallback ∧ RawStorage start fallback ∧
    RequestPrefixes W w L last a ∧ Growth fallback raw ∧ Finished start raw g ∧
    ConsultStorage nodes W w L mid cl a .Fallback kt last walked

theorem knownStorage {ps} (word : Usize.max = 2 ^ 64 - 1) (initial : GraphStart nodes heap cl)
    (env : CEnv nodes W w L heap ps) (rep : ClosedRep W.ctx.request.values.val heap ps cl a)
    (small : CellsSmall heap) (fit : VecFits heap.cells.val.length keyedIndexBytes)
    (limits : ConsultLimits w.ctx L a) (cap : KnownCount W w L a)
    (built : ∃ spelled mid start av ctx kt fallback walked raw,
      KnownBuild nodes W w L heap cl a g last spelled mid start av ctx kt fallback walked raw) :
    KnownStorage nodes W w L heap cl a g last := by
  obtain ⟨spelled,mid,start,av,ctx,kt,fallback,walked,raw,run⟩ := built
  refine ⟨cap,spelled,mid,start,av,ctx,kt,fallback,walked,raw,run,?_⟩
  obtain ⟨A,-,⟨first,ids,ready,table,builder,reach⟩,wf,new,call,init,loopEq,lp,visits,req,entryEq,
    hrep,ends,sz,done⟩ := run
  have len := rep.givens.length_eq.le.trans (givenLimit cap)
  have pre := givenPrefixes word initial cap (heapExtends_refl _) le_rfl small fit
  obtain ⟨wk,newR,callR,initR,loopR,lpR,visitsR,doneR⟩ := reach
  have walkR := Growth.reach initR loopR
  have walkK := Growth.fallback init loopEq
  have bytes := heapBytes_of_cells env.hw small fit
  have startR := startStorage word initial (heapExtends_refl _) env.hw bytes newR callR
  obtain ⟨A',repR,szR,endsR⟩ := lpSize cap lpR
  have finR := finished word newR (startR.1.trans walkR.1) repR szR endsR doneR
  have bytesM := sameCellsBytes lpR.hx lpR.hw lpR.cells small fit
  have bytesL := sameCellsBytes (heapExtends_trans lpR.hx lp.hx) lp.hw (lp.cells.trans lpR.cells) small fit
  have startK := startStorage word initial lpR.hx lpR.hw bytesM new call
  have path := startK.1.trans walkK.1
  obtain ⟨B,repB,szB,endsB⟩ := lpSize cap lp
  obtain ⟨S,sub,-⟩ := env.set.intake.2.2
  have pass := Growth.supplied entryEq
  refine ⟨⟨pre,first,ids,ready,table,builder,⟨wk,newR,callR,initR,loopR,lpR,visitsR,doneR⟩,startR,
    walkR.1,walkStorage word initR len walkR,finR,wk,
    consultStorage word env limits rep cap initR (heapExtends_refl _) le_rfl small fit visitsR⟩,
    filterStorage lp.hw bytesL req wf finR.spelling,
    givenPrefixes word initial cap lpR.hx lpR.cells small fit,startK,walkStorage word init len walkK,
    walkK.1,rawStorage word new path repB szB endsB,requestPrefixes cap req ⟨S,sub⟩,pass,
    finished word new (path.trans pass) hrep (sz.mono cap) ends done,
    consultStorage word (env.mono lpR.hx lpR.hw) limits (closedRep_mono lpR.hx rep) cap init lpR.hx lpR.cells small fit visits⟩

end Lemma.Machine
