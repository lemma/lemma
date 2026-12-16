module
public import Proofs.Machine.BytesSearchMove
public import Proofs.Machine.BytesRepScratch

/-! The search of a public step. Each prefix ends at an actual generated
state. Marks are shared across the full path and survive the final pop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.table
open Lemma.Link.RoomLedger Lemma.Ir.Room

namespace Lemma.Machine.GlobalBytes

structure SearchStorage (L : LoopEnv) (s : LState) : Prop where
  buffers : SearchBuffers L s
  reads : SeenStorage s.2.2.2.2.1.reads s.2.2.2.2.1.seen
  missing : SeenStorage s.2.2.2.2.2.1 s.2.2.2.2.2.2.1
  nested : RepSets Retained s.2.2.2.2.1.rep
  entries : GraphRoom (L.fixedR.length + L.D) entryBytes
  slots : GraphRoom (max 16 (4 * (L.fixedR.length + L.D))) slotBytes
  places : GraphRoom L.D placeBytes
  offsets : GraphRoom L.D idBytes
  pool : GraphRoom L.T outcomeBytes

open Lemma.Ir Lemma.Ir.AbsStep in
private theorem seenStorageAtCapacity {nodes heap v t ps}
    (seen : QuerySearch.SeenRep nodes heap v.val t ps) (space : ps.length + 1 ≤ Usize.max)
    (room : SeenRoom v t) (path : FromNew t) : SeenStorage v t := by
  obtain ⟨first,new,ins⟩ := path
  have count := seenRep_entries seen
  exact ⟨graphRoom room.1 (by decide),first,new,indexAtCapacity (by omega) new ins room.2⟩

open Lemma.Ir Lemma.Ir.AbsStep in
private theorem accStorage {L : LoopEnv} {Lim reps heap n V g missing seen}
    (room : LoopRoom L Lim reps)
    (acc : AccAt L.nodes heap L.K L.lim L.Cr n V g missing seen)
    (reach : ∀ fs, V fs → Reach L.K fs) (visits : n ≤ L.T)
    (gathered : RepRoom g.rep) (reads : SeenRoom g.reads g.seen) (miss : SeenRoom missing seen)
    (made : MadeGathered g) (built : FromNew seen) :
    SeenStorage g.reads g.seen ∧ SeenStorage missing seen ∧ RepSets Retained g.rep := by
  obtain ⟨a,rs,_,ms,hg,_,read,_,hm,_,size,len,count⟩ := acc
  have tree := room.rep
  refine ⟨seenStorageAtCapacity hg.2.1 ?_ reads made.2,
    seenStorageAtCapacity hm (by omega) miss built,
    retainRepOfSize hg.1 gathered (by omega) made.1⟩
  rcases room.reads with full | ⟨dom,fixed⟩
  · have := Nat.mul_le_mul_right L.Cr visits
    omega
  have sub : rs ⊆ L.fixedL.map (·.place) ++ L.ps := by
    intro ρ mem
    obtain ⟨fs,qs,o,hv,hk,_,hq⟩ := (read ρ).mp mem
    exact dom fs qs o (reach fs hv) hk ρ hq
  have := hg.2.1.2.1.length_le_of_subset sub
  simp only [List.length_append,List.length_map] at this
  unfold LoopEnv.D at fixed
  omega

theorem searchStorageAtCapacity {L Lim reps paid s}
    (wit : WitBound L) (room : LoopRoom L Lim reps) (inv : LoopInvAt L paid s)
    (buffers : SearchBuffers L s) (made : MadeState s) : SearchStorage L s := by
  obtain ⟨heap,depths,memo,choices,g,missing,seen,searching⟩ := s
  obtain ⟨_,_,_,_,live,final,_⟩ := inv
  have held : SeenStorage g.reads g.seen ∧ SeenStorage missing seen ∧ RepSets Retained g.rep := by
    cases searching with
    | false =>
      exact accStorage room (final rfl).1 (fun _ h => h.1) le_rfl buffers.gathered
        buffers.reads buffers.missing made.1 made.2
    | true =>
      obtain ⟨_,_,state,acc,_⟩ := live rfl
      exact accStorage room acc (fun _ h => h.1) (live_facts wit state).2.2.2.2.1.2.1.le
        buffers.gathered buffers.reads buffers.missing made.1 made.2
  exact ⟨buffers,held.1,held.2.1,held.2.2,graphRoom buffers.entryMark (by decide),
    graphRoom buffers.slotMark (by decide),graphRoom buffers.frameMark (by decide),
    graphRoom (VecFits.mono buffers.frameMark le_rfl (by decide)) (by decide),
    graphRoom buffers.poolMark (by decide)⟩

abbrev noFixed := Array.to_slice (Std.Array.empty eval.outcome.Entry)

inductive Visits (seed : Slice eval.outcome.Entry) (look : Look) (p : eval.outcome.Place) (mode : Mode) (L : LoopEnv)
    (paid : Nat → Nat) (dt : eval.query.table.DepthTable) : LState → Prop where
  | start {m0 m c g t} :
      eval.outcome.Memo.new = ok m0 → search_loop0 seed m0 0#usize = ok m →
      Choices.new = ok c → Gathered.new = ok g → KeyTable.new = ok t →
      LoopInvAt L paid (L.heap0,dt,m,c,g,alloc.vec.Vec.new _,t,true) →
      SearchStorage L (L.heap0,dt,m,c,g,alloc.vec.Vec.new _,t,true) →
      Visits seed look p mode L paid dt (L.heap0,dt,m,c,g,alloc.vec.Vec.new _,t,true)
  | next {s u} : Visits seed look p mode L paid dt s → searchBodyAt look p mode s = ok (.cont u) →
      SearchMove look p mode s u → LoopInvAt L paid u → SearchStorage L u →
      Visits seed look p mode L paid dt u

theorem Visits.last {seed look p mode L paid dt s} (path : Visits seed look p mode L paid dt s) :
    LoopInvAt L paid s ∧ SearchStorage L s ∧ MadeState s := by
  induction path with
  | start new fixed choices gather index inv room =>
    exact ⟨inv,room,madeNew gather,_,index,.refl⟩
  | next prior body move inv room ih => exact ⟨inv,room,move.made ih.2.2⟩

abbrev SearchReturn := eval.heap.Heap × eval.query.table.DepthTable × Gathered × ReadVec

def Complete (seed : Slice eval.outcome.Entry) (look : Look) (p : eval.outcome.Place) (mode : Mode) (L : LoopEnv)
    (paid : Nat → Nat) (dt : eval.query.table.DepthTable) (r : SearchReturn) :=
  ∃ m c t, Visits seed look p mode L paid dt (r.1,r.2.1,m,c,r.2.2.1,r.2.2.2,t,false) ∧
    SearchStorage L (r.1,r.2.1,m,c,r.2.2.1,r.2.2.2,t,false)

theorem visits {look : Look} {p mode L paid dt seed Lim m c g v t}
    (H : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : ∀ heap, HeapStepRoom heap → NodeOkAt L look.ctx p Lim heap)
    (C : SearchCharge L look.ctx p paid)
    (leaves : QueryAStep.RawLeaves L) (site : QueryAStep.VisitSite look.ctx p L Lim)
    (space : ∀ s, LoopInvAt L paid s → SearchBuffers L s)
    (headroom : ∀ s, Visits seed look p mode L paid dt s → HeapStepRoom s.1)
    (start : Visits seed look p mode L paid dt (L.heap0,dt,m,c,g,v,t,true))
    : search_loop1 L.heap0 dt p mode look.ctx.program look.ctx.annotations look.ctx.tables
      look.ctx.request look.reps look.limit m c g v t true
        ⦃ r => LoopPostAt L paid r ∧ Complete seed look p mode L paid dt r ⦄ := by
  unfold search_loop1
  apply loop.spec_decr_nat (measure := loopMeasure L) (inv := Visits seed look p mode L paid dt)
  case hInv => exact start
  rintro ⟨h,d,m,c,g,v,t,b⟩ path
  obtain ⟨inv,room,made⟩ := path.last
  have stepRoom := headroom _ path
  have current := node h stepRoom
  obtain ⟨out,body,post⟩ := spec_imp_exists
    (search_loop1_body_spec_charged_at H C h d m c g v t b inv (fun _ => current))
  dsimp only
  rw [body, spec_ok]
  cases b with
  | false =>
    simp only [search_loop1.body,Bool.false_eq_true,↓reduceIte,Result.ok.injEq] at body
    subst out
    exact ⟨post,m,c,t,path,room⟩
  | true =>
    cases out with
    | done r =>
      simp only [search_loop1.body,↓reduceIte] at body
      obtain ⟨⟨step,h'⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨a,d,m,c,g,v,t,leaf⟩,-,body⟩ := (bind_eq_ok ..).mp body
      simp only [Std.uncurry_apply_pair] at body
      split at body
      · obtain ⟨⟨b,c',m'⟩,-,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
      · cases Result.ok_injective body
    | cont u =>
      have next := space u post.1
      have move := searchMove H current C leaves site stepRoom inv body room.buffers post.1 next
      exact ⟨.next path body move post.1 (searchStorageAtCapacity H.wit H.room post.1 next (move.made made)), post.2⟩

abbrev SearchAnswer := core.result.Result Gathered eval.outcome.Place × eval.heap.Heap ×
  eval.query.table.DepthTable × ReadVec

def SearchExit (g : Gathered) (v : ReadVec) (a : core.result.Result Gathered eval.outcome.Place)
    (more : ReadVec) : Prop :=
  (v.val = [] ∧ a = .Ok g ∧ more = alloc.vec.Vec.new _) ∨
    ∃ p, v.val = p :: more.val ∧ a = .Err p ∧
      search_loop2 (alloc.vec.Vec.new _) v 1#usize = ok more ∧ GraphRoom more.val.length placeBytes

def PrefixRun (seed : Slice eval.outcome.Entry) (look : Look) (p : eval.outcome.Place) (mode : Mode) (h : eval.heap.Heap)
    (dt : eval.query.table.DepthTable) (r : SearchAnswer) : Prop :=
  ∃ L paid g v, L.heap0 = h ∧ L.nodes = look.ctx.program.exprs.nodes.val ∧
    L.ps.length ≤ 2^55 ∧ DoneDom L ∧
    (seed.val = L.fixedR ∧ List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL ∧
      (L.fixedL.map (·.place)).Nodup) ∧ Complete seed look p mode L paid dt (r.2.1,r.2.2.1,g,v) ∧
    SearchExit g v r.1 r.2.2.2

abbrev SearchRun := PrefixRun noFixed

theorem prefixRunWith {seed : Slice eval.outcome.Entry} {look : Look} {p mode L paid dt Lim r}
    (H : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : ∀ heap, HeapStepRoom heap → NodeOkAt L look.ctx p Lim heap)
    (C : SearchCharge L look.ctx p paid)
    (leaves : QueryAStep.RawLeaves L) (site : QueryAStep.VisitSite look.ctx p L Lim)
    (space : ∀ s, LoopInvAt L paid s → SearchBuffers L s)
    (headroom : ∀ s, Visits seed look p mode L paid dt s → HeapStepRoom s.1)
    (places : L.ps.length ≤ 2^55) (dom : DoneDom L)
    (fixed : seed.val = L.fixedR)
    (logical : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (nd : (L.fixedL.map (·.place)).Nodup) (wf : WfHeap L.nodes L.heap0)
    (small : CellsSmall L.heap0) (depth : DepthRep L.nodes L.heap0 dt)
    (call : search L.heap0 dt look p mode seed (alloc.vec.Vec.new _) = ok r) :
    PrefixRun seed look p mode L.heap0 dt r := by
  obtain ⟨m0,m,c,g,t,new,init,choices,gather,index,inv⟩ :=
    search_initial_at (look := look) (paid := paid) H dt seed fixed wf small depth logical nd
  have path := Visits.start (look := look) (p := p) (mode := mode) new init choices gather index inv
    (searchStorageAtCapacity H.wit H.room inv (space _ inv) ⟨madeNew gather,_,index,.refl⟩)
  unfold search at call
  simp only [new,init,choices,gather,index,bind_ok] at call
  obtain ⟨⟨hv,dv,y,v⟩,loopCall,call⟩ := (bind_eq_ok ..).mp call
  have run := visits H node C leaves site space headroom path
  rw [loopCall, spec_ok] at run
  have complete := run.2
  simp only [Std.uncurry_apply_pair,alloc.vec.Vec.is_empty,bind_ok] at call
  split at call
  · rename_i empty
    cases Result.ok_injective call
    exact ⟨L,paid,y,v,rfl,H.nodes.symm,places,dom,⟨fixed,logical,nd⟩,complete,.inl ⟨by simpa using empty,rfl,rfl⟩⟩
  · rename_i nonempty
    obtain ⟨more,tail,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨q,head,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    obtain ⟨u,eq,len⟩ := spec_imp_exists (search_loop2_spec (alloc.vec.Vec.new _) v (by
      simp))
    cases Result.ok_injective (tail.symm.trans eq)
    have split : v.val = q :: more.val := by
      have slot := (vec_index_usize_eq_ok_iff ..).mp head
      simp only [alloc.vec.Vec.new] at len
      rw [len]
      cases he : v.val with
      | nil => simp [he] at slot
      | cons a xs => simp [he] at slot; subst a; rfl
    refine ⟨L,paid,y,v,rfl,H.nodes.symm,places,dom,⟨fixed,logical,nd⟩,complete,.inr ⟨q,split,rfl,tail,?_⟩⟩
    obtain ⟨m',c',t',-,last⟩ := complete
    have cap : VecFits v.val.length placeBytes := last.missing.1.1
    rw [split,List.length_cons] at cap
    exact graphRoom (VecFits.mono cap (Nat.le_succ _) le_rfl) (by decide)

theorem prefixRun (word : Usize.max = 2^64-1) {look : Look} {p mode L paid dt Lim r}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      p mode look.reps look.limit) (C : SearchCharge L look.ctx p paid)
    (leaves : QueryAStep.RawLeaves L) (site : QueryAStep.VisitSite look.ctx p L Lim)
    (space : ∀ s, LoopInvAt L paid s → SearchBuffers L s)
    (places : L.ps.length ≤ 2^55) (dom : DoneDom L)
    {seed : Slice eval.outcome.Entry} (fixed : seed.val = L.fixedR)
    (logical : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (nd : (L.fixedL.map (·.place)).Nodup) (wf : WfHeap L.nodes L.heap0)
    (small : CellsSmall L.heap0) (depth : DepthRep L.nodes L.heap0 dt)
    (call : search L.heap0 dt look p mode seed (alloc.vec.Vec.new _) = ok r) :
    PrefixRun seed look p mode L.heap0 dt r := by
  refine prefixRunWith H.toLoopFacts (fun h _ => NodeOk.atHeap H.node h) C leaves site space
    ?_ places dom fixed logical nd wf small depth call
  intro s path
  have cap := path.last.2.1.buffers.cellBudget
  exact .inl (by unfold HeapRoom; omega)

theorem searchRun (word : Usize.max = 2^64-1) {look : Look} {p mode L paid dt Lim r}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      p mode look.reps look.limit) (C : SearchCharge L look.ctx p paid)
    (leaves : QueryAStep.RawLeaves L) (site : QueryAStep.VisitSite look.ctx p L Lim)
    (space : ∀ s, LoopInvAt L paid s → SearchBuffers L s)
    (places : L.ps.length ≤ 2^55) (dom : DoneDom L)
    (fixed : L.fixedR = []) (logical : L.fixedL = []) (wf : WfHeap L.nodes L.heap0)
    (small : CellsSmall L.heap0) (depth : DepthRep L.nodes L.heap0 dt)
    (call : search L.heap0 dt look p mode noFixed (alloc.vec.Vec.new _) = ok r) :
    SearchRun look p mode L.heap0 dt r :=
  prefixRun word H C leaves site space places dom (by rw [fixed]; rfl)
    (by rw [fixed,logical]; exact .nil) (by rw [logical]; exact List.nodup_nil) wf small depth call

end Lemma.Machine.GlobalBytes
