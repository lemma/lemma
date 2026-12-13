module
public import Proofs.Machine.BytesGlobalSets
public import Proofs.Query.RoomLedgerOrdinary

/-! Storage along the retry chain of each actual global visit, including
the successful copy at a hit and the scratch of a discarded attempt. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.QueryGraphKnown Lemma.Link.QueryClose Lemma.Link.QueryTop
open Lemma.Link.RoomUnit Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.query.graph
open Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

variable {nodes : List ir.program.Node} {w : Lemma.Ir.World} {L : Limits}
  {base : eval.heap.Heap} {ps : List Place} {ref W : eval.query.world.World}
  {h : eval.heap.Heap} {d l : Usize} {r : AttemptResult}

def MemoSpace (W : eval.query.world.World) : Prop :=
  WfKeyTable W.globals ∧ W.globals.entries.val.length < nameLimit ∧
  IndexRoom W.globals ∧ GraphRoom W.global_sets.val.length (bIdSet + bVec)

theorem memoSpace (rep : w.ctx.Representable) (state : MemoState w W h) : MemoSpace W := by
  obtain ⟨slots,t,memo⟩ := state
  have count := globalEntries memo rep
  exact ⟨memo.1,count,indexRoom_of_count (count.le.trans (by decide)),
    wideRoomOf (memo.2.1.le.trans (count.le.trans (by decide))) (by decide)⟩

def SmallOutput (g : Globals) : Prop :=
  g.places.items.val.length ≤ 2^56 ∧ g.edges.val.length ≤ 2^56

def WriteSpace (W : eval.query.world.World) (d l : Usize) (g : Globals) (r : AttemptResult) : Prop :=
  ∃ added copy, W.globals.insert (d,l,0#usize) W.global_sets.len = ok (added,r.2.1.globals) ∧
    g.copy = ok copy ∧ CopySpace g copy ∧ W.global_sets.push copy = ok r.2.1.global_sets ∧
    (r.2.1.globals.slots.val.length ≠ W.globals.slots.val.length →
      VecFits W.globals.slots.val.length slotBytes ∧ VecFits r.2.1.globals.slots.val.length slotBytes)

theorem writeSpace (word : Usize.max = 2^64-1) {X g}
    (prior : MemoSpace W) (after : MemoSpace r.2.1) (same : MemoKeep W X)
    (write : MemoWrite d l X h g r) (cap : ∀ a, r.1 = .Ok a → SmallOutput a) :
    WriteSpace W d l g r ∧ OutputSpace g := by
  obtain ⟨added,t,copy,sets,ins,cl,push,rfl⟩ := write
  have size := cap g rfl
  have clone := copySpace word cl (.inl size.1) (.inl size.2)
  rw [same.1,same.2] at ins
  rw [same.2] at push
  refine ⟨⟨added,copy,ins,cl.1,clone,push,?_⟩,clone.1⟩
  intro changed
  refine IndexRoom.insert after.2.2.1 prior.1 ?_ ins (Ne.symm changed)
  intro _
  have bound := prior.2.1
  unfold nameLimit at bound
  omega

def WalkStorage (W : eval.query.world.World) (h : eval.heap.Heap) (d l : Usize) (units : TourUnits)
    (leads : Slice Bool) (r : AttemptResult) : Prop :=
  ∃ root h1 first start empty result, EmptyInstance h W.ctx.program.root 0#usize root h1 ∧
    KeyTable.new = ok first ∧
    W.global_walk h1 units leads start empty = ok result ∧
    TourStorage first units leads (W,h1,start,empty,0#usize) result ∧
    TourSpace first result.2.2.2.1 result.2.2.2.2 ∧
    match result.1 with
    | .Err q => r = (.Err q,result.2.1,result.2.2.1) ∧ MemoKeep W result.2.1
    | .Ok _ => ∃ g, r.1 = .Ok g ∧ WantSpace first result.2.1 result.2.2.2.1 result.2.2.2.2 g ∧
        WriteSpace W d l g r

theorem walkStorage (word : Usize.max = 2^64-1) {ni ng np units leads initial}
    (limits : LimitsFit ni ng np) (prior : MemoSpace W) (after : MemoSpace r.2.1)
    (fresh : IdSet.new = ok initial) (run : WalkRun ni ng np W h d l units leads initial r)
    (cap : ∀ a, r.1 = .Ok a → SmallOutput a) : WalkStorage W h d l units leads r := by
  obtain ⟨root,h1,first,v,added,index,start,empty,result,placed,new,push,ins,rfl,rfl,call,
    trace,_,same,done⟩ := run
  obtain ⟨path,last⟩ := tourStorage word new limits trace (tourStart word new fresh push ins)
  refine ⟨root,h1,first,_,_,result,placed,new,call,path,last,?_⟩
  cases eq : result.1 with
  | Err q => rw [eq] at done; exact ⟨done,same⟩
  | Ok u =>
    rw [eq] at done
    obtain ⟨g,wants,write⟩ := done
    have stored := writeSpace word prior after same write cap
    refine ⟨g,?_,wantSpace word new limits.places last wants stored.2,stored.1⟩
    obtain ⟨a,t,c,v,-,-,-,rfl⟩ := write
    rfl

/-- All three calls precede the empty test. The nameable_units and site
proofs only use the shared context, identified by the visit and retry. -/
def MissSpace (W : eval.query.world.World) (c : Ctx) (d l : Usize)
    (units : alloc.vec.Vec (Usize × Usize × Usize)) (edges : SiteEdges)
    (leads : alloc.vec.Vec Bool) : Prop :=
  nameable_units W.ctx d l = ok units ∧ GraphRoom units.val.length 24 ∧
    NameRun W.ctx c.prog c.ann d l units (SpanStorage W c d l) ∧ SiteStorage W edges ∧
    leads_to_units edges.deref units.deref = ok leads ∧ GraphRoom leads.val.length 1

theorem siteContext {edges} (same : W.ctx = ref.ctx) (sites : SiteStorage ref edges) :
    SiteStorage W edges :=
  ⟨by rw [same]; exact sites.call,sites.count,sites.headers,sites.pairs,
    by rw [same]; exact sites.definitions,sites.stack,by rw [same]; exact sites.loop⟩

theorem missSpace (env : CEnv nodes ref w L base ps) (same : W.ctx = ref.ctx)
    (mem : ∃ D m, w.ctx.prog.definitions[d.val]? = some D ∧ D.member l.val = some m)
    {units edges leads} (names : nameable_units W.ctx d l = ok units)
    (sites : site_edges W.ctx = ok edges) (marks : leads_to_units edges.deref units.deref = ok leads)
    (len : leads.val.length = edges.val.length) : MissSpace W w.ctx d l units edges leads := by
  have V := vEnv_of_w env.wc env.wh env.rep.2.1
  obtain ⟨e,storage⟩ := siteStorage env
  rw [same,storage.call,Result.ok.injEq] at sites
  subst e
  have atW := siteContext same storage
  have vectors : ∀ dim u D, DimListRep dim.val D →
      u.units.val.map vals3 = Hnf.nameableUnits w.ctx.prog w.ctx.ann d.val l.val →
      VectorRun W.ctx w.ctx.prog w.ctx.ann d l dim u → VectorStorage W w.ctx d l dim u := by
    intro dim u D rep named run
    rw [same] at run
    obtain ⟨count,room,e,flags,first,seen,dims,target,cols,sites,rest⟩ :=
      vectorStorage env storage dim u D rep named run
    refine ⟨count,room,e,flags,first,seen,dims,target,cols,siteContext same sites,?_⟩
    rw [same]
    exact rest
  have ctx : VEnv W.ctx w.ctx.prog w.ctx.ann := by rw [same]; exact V
  obtain ⟨u,call,eq,run⟩ := spec_imp_exists (nameable_units_run ctx env.set.planned.hhnf d l mem
    (VectorStorage W w.ctx d l) vectors)
  rw [names,Result.ok.injEq] at call
  subst u
  have size := units_length_le eq
  rw [unitCatalogue] at size
  have limit := V.rep.2.2.1.2.2.2.2.1
  refine ⟨names,nameRoom (size.trans limit.le) (by decide),spanStorage limit run,atW,marks,?_⟩
  rw [len]
  exact graphRoom (VecFits.mono storage.headers.1 le_rfl (by decide)) (by decide)

theorem attemptChanges {ni ng np} (run : AttemptRun ni ng np W h d l r) :
    CanonChanges (indices W) (indices r.2.1) := by
  rcases run with ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,_,empty | walk⟩
  · exact .refl
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := empty
    exact .refl
  obtain ⟨_,_,_,_,_,_,_,_,_,result,_,_,_,_,_,_,_,_,changes,_,done⟩ := walk
  cases eq : result.1 with
  | Err p =>
    rw [eq] at done
    rw [done]
    exact changes
  | Ok u =>
    rw [eq] at done
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := done
    exact changes

def AttemptStorage (c : Ctx) (d l : Usize) (W : eval.query.world.World) (h : eval.heap.Heap)
    (r : AttemptResult) : Prop :=
  CanonChanges (indices W) (indices r.2.1) ∧ MemoSpace W ∧ MemoSpace r.2.1 ∧
  ((∃ k src dst, W.globals.get (d,l,0#usize) = ok (some k) ∧ W.global_sets.val[k.val]? = some src ∧
      GlobalCopy h src dst ∧ CopySpace src dst ∧ r = (.Ok dst,W,h)) ∨
    (W.globals.get (d,l,0#usize) = ok none ∧
      ∃ units edges leads initial, MissSpace W c d l units edges leads ∧ IdSet.new = ok initial ∧
        ((units.val = [] ∧ WriteSpace W d l ⟨initial,alloc.vec.Vec.new _⟩ r) ∨
          (units.val ≠ [] ∧ WalkStorage W h d l units.deref leads.deref r))))

theorem attemptStorage (word : Usize.max = 2^64-1) (env : CEnv nodes ref w L base ps)
    (same : W.ctx = ref.ctx)
    (mem : ∃ D m, w.ctx.prog.definitions[d.val]? = some D ∧ D.member l.val = some m)
    {ni ng np} (limits : LimitsFit ni ng np)
    (run : AttemptRun ni ng np W h d l r ∧ MemoState w W h ∧ MemoState w r.2.1 r.2.2)
    (cap : ∀ a, r.1 = .Ok a → SmallOutput a) : AttemptStorage w.ctx d l W h r := by
  obtain ⟨branch,before,after⟩ := run
  have src := memoSpace env.rep before
  have dst := memoSpace env.rep after
  refine ⟨attemptChanges branch,src,dst,?_⟩
  rcases branch with ⟨k,g,b,hit,atK,copy,rfl⟩ | ⟨miss,u,e,marks,is,names,sites,leads,len,fresh,rest⟩
  · have size := cap b rfl
    exact .inl ⟨k,g,b,hit,atK,copy,copySpace word copy (.inr size.1) (.inr size.2),rfl⟩
  refine .inr ⟨miss,u,e,marks,is,missSpace env same mem names sites leads len,fresh,?_⟩
  rcases rest with ⟨empty,write⟩ | ⟨nonempty,walk⟩
  · exact .inl ⟨empty,(writeSpace word src dst (.refl W) write cap).1⟩
  exact .inr ⟨nonempty,walkStorage word limits src dst fresh walk cap⟩

theorem attemptsStorage (word : Usize.max = 2^64-1) (env : CEnv nodes ref w L base ps)
    (same : W.ctx = ref.ctx)
    (mem : ∃ D m, w.ctx.prog.definitions[d.val]? = some D ∧ D.member l.val = some m)
    {ni ng np} (limits : LimitsFit ni ng np) {X hx out}
    (calls : Attempts w ni ng np d l W h X hx out) (cap : ∀ g, out = some g → SmallOutput g) :
    CheckedAttempts Recorded (AttemptStorage w.ctx d l) d l W h X hx out := by
  induction calls with
  | start => exact .start
  | retry _ ctx call run ensure keep trace ih =>
    exact .retry (ih fun _ eq => by cases eq) ctx call
      (attemptStorage word env (ctx.trans same) mem limits run (fun _ eq => by cases eq)) ensure keep trace
  | finish _ ctx call run ih =>
    exact .finish (ih fun _ eq => by cases eq) ctx call
      (attemptStorage word env (ctx.trans same) mem limits run (fun g eq => by cases eq; exact cap _ rfl))

def VisitStorage (w : Lemma.Ir.World) (v : GlobalVisitInput) : Prop :=
  ∃ g X hx, v.world.global_reads v.heap v.definition v.member = ok (g,X,hx) ∧
    OutputSpace g ∧ CheckedAttempts Recorded (AttemptStorage w.ctx v.definition v.member)
      v.definition v.member v.world v.heap X hx (some g)

theorem visitStorage (word : Usize.max = 2^64-1) (env : CEnv nodes ref w L base ps)
    {v : GlobalVisitInput} {entry} (visit : v.Occurred nodes ref.ctx w true entry) :
    VisitStorage w v := by
  obtain ⟨same,-,-,-,⟨g,X,hx⟩,call,A,N,D,m,ids,es,hd,hm,plan,calls,rep,edges,places⟩ := visit
  have dc := (RoomCount.close_terms_lt plan).2.2.2.2.2.1
  have sw := RoomCount.sw_le_dc w.ctx.prog A N
  have idCap : ids.length ≤ 2^56 := by omega
  have edgeCap : es.length ≤ 2^56 := by omega
  refine ⟨g,X,hx,call,outputSpace rep idCap edgeCap,
    attemptsStorage word env same ⟨D,m,hd,hm⟩ (limitsFit plan) calls ?_⟩
  rintro a eq
  cases eq
  exact ⟨by rw [← rep.1.1,List.length_map] at idCap; exact idCap,rep.2.length_eq.le.trans edgeCap⟩

/-- The accounting sequence and the generated close bodies have the same
ordered calls. The initial route, when taken, preserves the memo too. -/
def PassEvidence (check : GlobalVisitInput → Prop) (ctx : eval.context.Ctx) (w : Lemma.Ir.World) (entry : Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (raw : eval.outcome.Place)
    (kind : eval.query.machine.Closure) (X : eval.query.world.World) (hx : eval.heap.Heap)
    (cl : eval.query.machine.Closed) (out : List Place) : Prop :=
  ∃ V hv M slots t final visits, CloseLoopEntry W h raw kind V hv M ∧
    closeLoopAt V hv M = ok (tup X (hx,cl)) ∧
    WorldRep ctx.program.exprs.nodes.val hv V w true slots t ∧
    VisitSequence ctx.program.exprs.nodes.val ctx w true entry slots t out final visits ∧
    CloseTrace V hv M X hx cl visits ∧
    OrdinaryBalance ctx w true entry .query (GR w entry) t slots ∅ ∧
    ∀ v ∈ visits, GlobalVisitReceipt ctx w true entry ∅ v ∧ check v

abbrev PassStorage (ctx : eval.context.Ctx) (w : Lemma.Ir.World) (entry : Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (raw : eval.outcome.Place)
    (kind : eval.query.machine.Closure) (X : eval.query.world.World) (hx : eval.heap.Heap)
    (cl : eval.query.machine.Closed) (out : List Place) : Prop :=
  PassEvidence (VisitStorage w) ctx w entry W h raw kind X hx cl out

theorem passStorage (word : Usize.max = 2^64-1) (env : CEnv nodes ref w L base ps)
    {ctx : eval.context.Ctx} (same : ref.ctx = ctx) (nodeEq : nodes = ctx.program.exprs.nodes.val)
    {entry raw kind X hx cl out final}
    (visits : PaidGlobalVisits ctx w true entry W h raw kind X hx cl out final ∅) :
    PassStorage ctx w entry W h raw kind X hx cl out := by
  subst ctx nodes
  obtain ⟨V,hv,M,slots,t,calls,start,loop,rep,seq,trace,paid,all⟩ := visits
  exact ⟨V,hv,M,slots,t,final,calls,start,loop,rep,seq,trace,paid,fun v hv =>
    ⟨all v hv,visitStorage word env (all v hv).1⟩⟩

end Lemma.Machine.GlobalBytes
