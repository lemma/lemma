module
public import Proofs.Machine.BytesPassHistory
public import Proofs.Machine.BytesWorld
public import Proofs.Query.RustMustEntry

/-! Storage of the accepting machine. The waiting vector is indexed by place id.
The potential bounds both growing vectors even when a pop retains the stack allocation. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand
open Lemma.Link.QueryMust Lemma.Link.QueryWorld Lemma.Link.RoomLedger

namespace Lemma.Machine

def KeySetRoom : eval.query.machine.KeySet → Prop
  | .All => True
  | .Keys s => SetRoom s

theorem keySetRoom {heap : eval.heap.Heap} {ks : eval.query.machine.KeySet} {S : Set Key}
    (h : KSet heap ks S) (bytes : HeapBytes heap) : KeySetRoom ks := by
  cases ks with
  | All => trivial
  | Keys s =>
    obtain ⟨xs,rep,paths,-⟩ := h
    exact setRoom_of_count rep ((ids_length_le rep.2.1 paths).trans (cells_le_of_bytes bytes))

structure MustLoopBytes (W : eval.query.world.World) (heap : eval.heap.Heap)
    (kt : eval.table.KeyTable) (sets : alloc.vec.Vec eval.query.machine.KeySet)
    (wt : alloc.vec.Vec Bool) (st : alloc.vec.Vec Usize) : Prop where
  world : WorldBytes W heap
  index : IndexRoom kt
  values : VecFits sets.val.length bKeySet
  waiting : VecFits wt.val.length 1
  stack : VecFits st.val.length idBytes
  entries : kt.entries.val.length ≤ graphLimit
  storage : GraphRoom sets.val.length bKeySet ∧ GraphRoom wt.val.length 1
  operands : VecFits st.val.length placeBytes
  keys : ∀ a i s, keyGet kt a 0 0 = some i → sets.val[i]? = some s → KeySetRoom s

/-- Count computed and waiting places against the physical vector, including
the slots retained from earlier tables. -/
theorem pot_places (D : Finset Place) (ps : List Place) (kt : eval.table.KeyTable)
    (wt : List Bool) (st : List Usize) : pot D ps kt wt st ≤ 6 * ps.length + 1 := by
  have cp : D.filter (CP ps kt) ⊆ ps.toFinset := by
    intro π h
    obtain ⟨c,hc,-⟩ := (Finset.mem_filter.mp h).2
    exact List.mem_toFinset.mpr (List.mem_of_getElem? hc)
  have wp : D.filter (WtP ps wt) ⊆ ps.toFinset := by
    intro π h
    obtain ⟨c,hc,-⟩ := (Finset.mem_filter.mp h).2
    exact List.mem_toFinset.mpr (List.mem_of_getElem? hc)
  have := (Finset.card_le_card cp).trans ps.toFinset_card_le
  have := (Finset.card_le_card wp).trans ps.toFinset_card_le
  have := topNew_le kt wt st
  unfold pot
  omega

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- Every state of the must loop, at its own table. The stack bound includes
all the additional projection operands which a turn may push. -/
theorem mustLoopBytes (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (count : ∀ T, MRun c A L e T → ∑ π ∈ MDcR hs ht he T, (1 + nd (c.accepting A L) π) ≤
      Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows)
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {β : Type} [Preorder β]
    {m : Place → β} {D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T}
    (hn : WfExprs nodes) (repr : (c.accepting A L).ctx.Representable)
    (inv : LIL nodes Λ ctx (c.accepting A L) A (MRun c A L e)
      (fun t => AskedMust (c.accepting A L) t e.place) m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    (plan : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap) :
    MustLoopBytes W heap kt sets wt st ∧
    VecFits (Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows) idBytes := by
  have world := worldBytes inv.step.stateL hn repr plan
  have nr := (world_counts inv.step.stateL).2.1
  have cap := (RoomCount.queryRoom_terms Λ.P Λ.A Λ.N).2.2.1.trans plan
  unfold bRecord roomCap at cap
  have run := inv.step.state.run
  have paid := count T run
  have limit := (RoomCount.close_terms_lt hs.planned.hroom).2.2.2.1
  have stack : st.val.length ≤ Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows := by
    rcases List.eq_nil_or_concat st.val with empty | ⟨xs,t,last⟩
    · simp [empty]
    rw [List.concat_eq_append] at last
    obtain ⟨σ,π,hπ,-⟩ := inv.stk t (by rw [last]; simp)
    have top := inv.top_len (D' := MDcR hs ht he T) (fun σ π ask done =>
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ⟨T,run,Or.inr ⟨σ,mustM_stack ask,done⟩⟩,T,σ,run,List.prefix_refl T,ask,done⟩) last hπ
    rw [last,List.length_append,List.length_singleton]
    omega
  have budget : VecFits (Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows) idBytes := by
    unfold VecFits idBytes isizeMax
    omega
  have potBound := pot_places D ps kt wt.val st.val
  have values := inv.setsl.trans potBound
  have entries := inv.entl.trans potBound
  have waiting := inv.wtl
  refine ⟨⟨world,indexRoom_of_count (by omega),?_,?_,VecFits.mono budget stack le_rfl,?_,?_,?_,?_⟩,budget⟩
  · unfold VecFits isizeMax bKeySet
    omega
  · unfold VecFits isizeMax
    omega
  · unfold graphLimit
    omega
  · exact ⟨GlobalBytes.wideRoomOf (by omega) (by decide),GlobalBytes.wideRoomOf (by omega) (by decide)⟩
  · unfold VecFits placeBytes isizeMax
    omega
  · intro a i s get atIndex
    obtain ⟨-,-,π,s',-,found,keys⟩ := inv.rep.2 a 0 0 i get
    have eq := Option.some.inj (found.symm.trans atIndex)
    subst s'
    exact keySetRoom keys world.buffers.heap

open GlobalBytes Aeneas.Std.Result Lemma.Proofs Lemma.Link.HeapSpec Lemma.eval.query.machine

/-- Finite sets moved into the cache or returned by get own a fresh index. -/
def StoredKeys : KeySet → Prop
  | .All => True
  | .Keys s => Retained s

theorem unionKeys (word : Usize.max = 2^64-1) {a b s}
    (call : KeySet.union a b = ok s) (room : KeySetRoom s) : StoredKeys s := by
  cases a with
  | All => cases Result.ok_injective call; trivial
  | Keys x =>
    cases b with
    | All => cases Result.ok_injective call; trivial
    | Keys y =>
      unfold KeySet.union at call
      obtain ⟨t,join,eq⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective eq
      exact retainSet word room (Creator.union t join)

theorem copiedKeys (word : Usize.max = 2^64-1) {src dst h S}
    (rep : KSet h src S) (heap : HeapBytes h) (made : src.copy = ok dst) : StoredKeys dst := by
  have count := cells_le_of_bytes heap
  obtain ⟨copy,call,keys⟩ := spec_imp_exists (ks_copy_spec rep (by omega))
  cases Result.ok_injective (call.symm.trans made)
  have room := keySetRoom keys heap
  cases src with
  | All => cases Result.ok_injective made; trivial
  | Keys s =>
    unfold KeySet.copy at made
    obtain ⟨t,dup,eq⟩ := (bind_eq_ok ..).mp made
    cases Result.ok_injective eq
    exact retainSet word room (copyBuilt dup)

def CacheKeys (v : alloc.vec.Vec KeySet) : Prop :=
  ∀ s ∈ v.val, StoredKeys s ∧ ∀ dst, s.copy = ok dst → StoredKeys dst

/-- This applies also to intermediate gets while compute holds the waiting
flags. Only the sets vector needs to be shared with the loop input. -/
theorem CacheKeys.get {ms : Musts} {W h p ks V hv} (cache : CacheKeys ms.sets)
    (call : ms.get W h p = ok (.Ok ks,V,hv)) :
    StoredKeys ks ∧ ∃ i : Nat, ∃ src : KeySet, ms.sets.val[i]? = some src ∧
      StoredKeys src ∧ src.copy = ok ks := by
  unfold Musts.get at call
  obtain ⟨⟨c,X,hx⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,_,call⟩ := (bind_eq_ok ..).mp call
  cases o with
  | none =>
    obtain ⟨_,_,eq⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective eq
  | some i =>
    obtain ⟨src,atSlot,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨copy,made,eq⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective eq
    have slot := QueryCanon.vec_index_eq_ok atSlot
    have stored := cache src (List.mem_of_getElem? slot)
    exact ⟨stored.2 _ made,i.val,src,slot,stored.1,made⟩

def LoopRoom (x : MustState) :=
  MustLoopBytes x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

/-- The state after a turn pays for each intermediate waiting-vector
growth, each queued projection operand and each reverse stack push. -/
structure TurnPrefixes (y : MustState) : Prop where
  wait : ∀ ms id live, WaitTrace ms id live → live.val.length = y.2.2.2.2.1.val.length →
    ∃ flags, History (Musts.wait_loop.body id)
      (fun state _ => GraphRoom state.waiting.val.length 1) ms (ms.index,ms.sets,flags) ∧
      flags.val.length = live.val.length
  retry : ∀ waiting W q (more : alloc.vec.Vec eval.outcome.Place) st,
    NeedsTrace waiting W q more.deref st y.2.2.2.2.2 →
    y.2.2.2.2.2.val.length = st.val.length + more.val.length + 1 →
    GraphRoom more.val.length placeBytes ∧
      ∃ k : Usize, k.val = more.val.length + 1 ∧ History (needsBody waiting q more.deref)
        (fun z r => NeedsTurn W y.2.2.2.2.2.val.length z r ∧
          ∃ s : alloc.vec.Vec Usize, ∃ i : Usize, z = tup W (s,i) ∧ GraphRoom s.val.length idBytes)
        (tup W (st,k)) (tup W y.2.2.2.2.2)

theorem retrySpace {y : MustState} (room : LoopRoom y) : TurnPrefixes y := by
  constructor
  · rintro ms id live ⟨flags,size,limit,run⟩ eq
    exact ⟨flags,chargeSteps run fun _ _ h =>
      graphRoom (VecFits.mono room.waiting (h.trans (limit.trans eq.le)) le_rfl) (by decide),size⟩
  · rintro waiting W q more st ⟨k,count,run⟩ eq
    rw [QueryMust.deref_val] at count run
    rw [← eq] at run
    refine ⟨graphRoom (VecFits.mono room.operands (by omega) le_rfl) (by decide),
      k,count,chargeSteps run ?_⟩
    intro z r step
    have ⟨s,i,atStack,length,_⟩ := step
    exact ⟨step,s,i,atStack,graphRoom (VecFits.mono room.stack (by omega) le_rfl) (by decide)⟩

structure MustSpace (x : MustState) : Prop where
  room : LoopRoom x
  prefixes : TurnPrefixes x
  canon : CanonHistory x.1
  records : SlotHistory x.1.table.records.val
  table : ∃ first, eval.table.KeyTable.new = ok first ∧ IndexHistory first x.2.2.1
  sets : CacheKeys x.2.2.2.1

/-- A pop and a suspended turn retain the old sets. Only a successful
compute appends, and its last union supplies the new index history. -/
theorem cacheStep (word : Usize.max = 2^64-1) {x y : MustState}
    (action : MustAction x y) (before : CacheKeys x.2.2.2.1) (room : LoopRoom y) :
    Inserts x.2.2.1 y.2.2.1 ∧ CacheKeys y.2.2.2.1 := by
  obtain ⟨W,h,kt,sets,wt,st⟩ := x
  obtain ⟨V,hv,next,values,waiting,stack⟩ := y
  rcases action with ⟨_,_,rfl,rfl,_⟩ | ⟨top,live,p,r,more,_,_,_,_,_,post⟩
  · exact ⟨.refl,before⟩
  cases r with
  | Err q =>
    obtain ⟨rfl,rfl,_⟩ := post
    exact ⟨.refl,before⟩
  | Ok s =>
    obtain ⟨_,append,⟨_,insert⟩,⟨a,b,join⟩,S,rep⟩ := post
    refine ⟨.step .refl insert,?_⟩
    intro k mem
    change k ∈ values.val at mem
    rw [append,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact before _ old
    exact ⟨unionKeys word join (keySetRoom rep room.world.buffers.heap),
      fun _ call => copiedKeys word rep room.world.buffers.heap call⟩

theorem mustTurns (word : Usize.max = 2^64-1) {check : MustState → Prop}
    (pay : ∀ x, check x → LoopRoom x) {x t first}
    (new : eval.table.KeyTable.new = ok first) (path : History mustBody (MustTurn check PrivateKeep) x t)
    (canon : CanonHistory x.1) (slots : SlotHistory x.1.table.records.val)
    (ins : Inserts first x.2.2.1) (sets : CacheKeys x.2.2.2.1) :
    History mustBody (MustTurn MustSpace CreatedSpan) x t ∧
    ∀ V hv kt values wt, t = tup V (hv,kt,values,wt) →
      IndexSteps (indices x.1) (indices V) ∧ IndexHistory first kt ∧ CacheKeys values := by
  induction path with
  | stop eq tag =>
    have room := pay _ tag.1
    have hist := indexHistory word new ins room.entries
    refine ⟨.stop eq ⟨⟨room,retrySpace room,canon,slots,⟨_,new,hist⟩,sets⟩,tag.2⟩,?_⟩
    intro V hv kt values wt done
    have same := tag.2.2.symm.trans done
    simp only [tup,Prod.mk.injEq] at same
    obtain ⟨_,_,_,_,_,_,_,table,_,_,_,_,_,_,_,_,cl,re,rn,_,_,_,_,rfl,rfl,_⟩ := same
    unfold indices
    rw [← cl,← re,← rn,← table]
    exact ⟨.refl,hist,sets⟩
  | @more x y t eq tag tail ih =>
    have room := pay _ tag.1
    have hist := indexHistory word new ins room.entries
    obtain ⟨keep,action⟩ := tag.2
    have span := spanHistory word canon (spanSpace word keep)
    have next := (recordHistory word span.steps.records slots).1
    have nextRoom : LoopRoom y := by
      cases tail with
      | stop eq state => exact pay _ state.1
      | more eq state tail => exact pay _ state.1
    obtain ⟨step,cache⟩ := cacheStep word action sets nextRoom
    obtain ⟨trace,finish⟩ := ih span.finish next (ins.trans step) cache
    refine ⟨.more eq ⟨⟨room,retrySpace room,canon,slots,⟨_,new,hist⟩,sets⟩,span,action⟩ trace,?_⟩
    intro V hv kt values wt done
    obtain ⟨later,index,stored⟩ := finish V hv kt values wt done
    exact ⟨span.steps.trans later,index,stored⟩

structure CreatedMust (W : eval.query.world.World) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (ks : KeySet) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop where
  start : CanonHistory W
  finish : CanonHistory V
  steps : IndexSteps (indices W) (indices V)
  initialSlots : SlotHistory W.table.records.val
  finalSlots : SlotHistory V.table.records.val
  prefixes : RecordPrefixes W.table.records.val V.table.records.val
  stored : StoredPath W.table.records.val V.table.records.val
  trace : MustRun MustSpace CreatedSpan CreatedEnsure W h p ks V hv
  result : StoredKeys ks
  source : ∃ Y hy ms, ∃ i : Nat, ∃ src, eval.query.machine.Musts.get ms Y hy p = ok (.Ok ks,V,hv) ∧
    ms.sets.val[i]? = some src ∧ StoredKeys src ∧ src.copy = ok ks ∧
    ∃ first, eval.table.KeyTable.new = ok first ∧ IndexHistory first ms.index

theorem atEnsureHistory (word : Usize.max = 2^64-1) {W h p V hv}
    (prior : CanonHistory W) (call : AtEnsure Recorded W h p V hv) :
    AtEnsure CreatedEnsure W h p V hv := by
  obtain ⟨id,eq,run⟩ := call
  exact ⟨id,eq,ensureHistory word prior (ensureSpace word run)⟩

theorem mustHistory (word : Usize.max = 2^64-1) {check : MustState → Prop}
    (pay : ∀ x, check x → LoopRoom x) {W h p ks V hv}
    (prior : CanonHistory W) (slots : SlotHistory W.table.records.val)
    (run : MustRun check PrivateKeep Recorded W h p ks V hv)
    (world : WorldBytes V hv) : CreatedMust W h p ks V hv := by
  obtain ⟨kt,c,X,hx,st,Y,hy,index,sets,wt,new,call,start,first,push,loop,turns,get,last,lookup⟩ := run
  have launch := spanHistory word prior (spanSpace word start)
  have initial := (recordHistory word launch.steps.records slots).1
  obtain ⟨trace,endLoop⟩ := mustTurns word pay new turns launch.finish initial .refl (by
    intro s mem
    simp at mem)
  obtain ⟨body,hist,cache⟩ := endLoop Y hy index sets wt rfl
  have tail := spanHistory word (body.keep launch.finish) (spanSpace word last)
  have steps := (launch.steps.trans body).trans tail.steps
  obtain ⟨final,stored⟩ := recordHistory word steps.records slots
  obtain ⟨result,i,src,slot,storedSource,copy⟩ := CacheKeys.get cache get
  exact ⟨prior,tail.finish,steps,slots,final,recordPrefixes word slots world.records,stored,
    ⟨kt,c,X,hx,st,Y,hy,index,sets,wt,new,call,launch,atEnsureHistory word prior first,
      push,loop,trace,get,tail,atEnsureHistory word tail.start lookup⟩,result,
    Y,hy,⟨index,sets,wt⟩,i,src,get,slot,storedSource,copy,kt,new,hist⟩

/-- The id vector returned by the machine is the item buffer of the last set. -/
def MustBuffers (ctx : eval.context.Ctx) (base : eval.heap.Heap) (place : eval.outcome.Place)
    (rows : Usize) (out : eval.query.machine.MustKeys) (last : eval.heap.Heap) : Prop :=
  ∃ depth W0 W ks,
    eval.query.world.World.new ctx .Accepting rows depth = .ok W0 ∧
    eval.query.machine.must W0 base place = .ok (out,W,last) ∧
    WorldBytes W last ∧ out = mkOf ks ∧ KeySetRoom ks ∧
    CreatedMust W0 base place ks W last

end Lemma.Machine
