module
public import Proofs.Machine.BytesComputed
public import Proofs.Query.RustMustGetL

/-! Fresh indexes of finite key sets, including the copies made by a
successful lookup and by either identity case of intersection. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QueryMust Lemma.Link.QueryWorld Lemma.Link.HeapSpec Lemma.Link.RoomLedger
open Lemma.eval.query.machine Lemma.eval.query.table

namespace Lemma.Machine

open GlobalBytes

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

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
  {w : World} {G : List Key → Prop} {W : eval.query.world.World} {h : eval.heap.Heap} {ps : List Place} {T : List Key}

theorem mustHeap (state : MWorldL nodes Λ ctx w false G W h ps T) : HeapBytes h :=
  heapBytes_of_cells state.wf state.small
    (VecFits.mono (ledgerIndexFits state.ok.plan) (world_counts state).1 le_rfl)

theorem meetBuilt {a b s} (call : meet a b = ok s) : Built s := by
  unfold meet meet_loop at call
  obtain ⟨first,new,run⟩ := (bind_eq_ok ..).mp call
  refine QueryCanon.loop_ok_inv (fun z => Built z.1) Built ?_ (builtNew new) run
  rintro ⟨acc,i⟩ prior r eq
  simp only [meet_loop.body] at eq
  split at eq
  · obtain ⟨id,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨has,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨next,step,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    cases has with
    | false => cases Result.ok_injective step; exact prior
    | true =>
      obtain ⟨⟨added,t⟩,ins,step⟩ := (bind_eq_ok ..).mp step
      cases Result.ok_injective step
      exact Built.more prior (single ins)
  · cases Result.ok_injective eq
    exact prior

theorem interKeys (state : MWorldL nodes Λ ctx w false G W h ps T)
    {a b s S U V} (left : KSet h a S) (right : KSet h b U)
    (call : KeySet.inter a b = ok s) (rep : KSet h s V) : StoredKeys s := by
  have heap := mustHeap state
  cases a with
  | All => exact copiedKeys state.ok.h64 right heap call
  | Keys x =>
    cases b with
    | All => exact copiedKeys state.ok.h64 left heap call
    | Keys y =>
      unfold KeySet.inter at call
      obtain ⟨t,run,eq⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective eq
      exact retainSet state.ok.h64 (keySetRoom rep heap) (meetBuilt run)

theorem emptyKeys (state : MWorldL nodes Λ ctx w false G W h ps T)
    {s S} (call : KeySet.none = ok s) (rep : KSet h s S) : StoredKeys s := by
  unfold KeySet.none at call
  obtain ⟨t,new,eq⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective eq
  exact retainSet state.ok.h64 (keySetRoom rep (mustHeap state)) (builtNew new)

abbrev KeyAnswer := core.result.Result KeySet eval.outcome.Place

/-- Each lookup is at the current world, heap and waiting flags. The
canonical id fixes the precise source slot, even for equal cached sets. -/
def LookupAt (ms : Musts) (W : eval.query.world.World) (h : eval.heap.Heap)
    (q : eval.outcome.Place) (r : KeyAnswer) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ms.get W h q = ok (r,V,hv) ∧ ∃ c, canonical_of W h q = ok (c,V,hv) ∧
    match r with
    | .Err p => ms.index.get (c,0#usize,0#usize) = ok none ∧ V.table.place c = ok p
    | .Ok ks => StoredKeys ks ∧ ∃ i src, ms.index.get (c,0#usize,0#usize) = ok (some i) ∧
        ms.sets.val[i.val]? = some src ∧ StoredKeys src ∧ src.copy = ok ks

theorem lookupAt {ms : Musts} {q r V hv} (cache : CacheKeys ms.sets)
    (call : ms.get W h q = ok (r,V,hv)) : LookupAt ms W h q r V hv := by
  refine ⟨call,?_⟩
  unfold Musts.get at call
  obtain ⟨⟨c,X,hx⟩,canon,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,find,call⟩ := (bind_eq_ok ..).mp call
  cases o with
  | none =>
    obtain ⟨p,place,eq⟩ := (bind_eq_ok ..).mp call
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective eq) |>.imp_right Prod.mk.inj
    exact ⟨c,canon,find,place⟩
  | some i =>
    obtain ⟨src,atSlot,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨copy,made,eq⟩ := (bind_eq_ok ..).mp call
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective eq) |>.imp_right Prod.mk.inj
    have slot := QueryCanon.vec_index_eq_ok atSlot
    have stored := cache src (List.mem_of_getElem? slot)
    exact ⟨c,canon,stored.2 _ made,i,src,find,slot,stored.1,made⟩

theorem CacheKeys.get {ms : Musts} {p ks V hv} (cache : CacheKeys ms.sets)
    (call : ms.get W h p = ok (.Ok ks,V,hv)) :
    StoredKeys ks ∧ ∃ i : Nat, ∃ src : KeySet, ms.sets.val[i]? = some src ∧
      StoredKeys src ∧ src.copy = ok ks := by
  obtain ⟨_,_,_,fresh,i,src,_,slot,stored,made⟩ := lookupAt cache call
  exact ⟨fresh,i.val,src,slot,stored,made⟩

abbrev FoldInput := WTup (eval.heap.Heap × KeySet × Option eval.outcome.Place × Usize)
abbrev FoldOutput := WTup (eval.heap.Heap × KeySet × Option eval.outcome.Place)

def FoldWork (ms : Musts) (frame : Usize) (es : Slice Usize)
    (combine : KeySet → KeySet → Result KeySet)
    (x : FoldInput) (r : ControlFlow FoldInput FoldOutput) : Prop :=
  match r with
  | .done _ => True
  | .cont y =>
    ∃ W h acc, ∃ j : Usize, ∃ e V hv k result,
      x = tup W (h,acc,none,j) ∧ es.val[j.val]? = some e ∧
      LookupAt ms W h ⟨frame,e⟩ result V hv ∧
      match result with
      | .Err q => y = tup V (hv,acc,some q,k)
      | .Ok s => ∃ out, combine acc s = ok out ∧ StoredKeys out ∧ y = tup V (hv,out,none,k)

def FoldPath (body : FoldInput → Result (ControlFlow FoldInput FoldOutput))
    (work : FoldInput → ControlFlow FoldInput FoldOutput → Prop)
    (W : eval.query.world.World) (h : eval.heap.Heap) (initial : KeySet → Prop)
    (r : KeyAnswer) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ start acc need, initial start ∧ StoredKeys start ∧
    History body work (tup W (h,start,none,0#usize)) (tup V (hv,acc,need)) ∧
    r = (match need with | none => .Ok acc | some q => .Err q)

/-- The append that makes this turn's result available to later helper
calls. Waiting changes and stack pops leave the sets vector alone. -/
theorem cacheAppend {sets values : alloc.vec.Vec KeySet} {s S}
    (word : Usize.max = 2^64-1) (before : CacheKeys sets)
    (append : values.val = sets.val ++ [s]) (joined : ∃ a b, KeySet.union a b = ok s)
    (rep : KSet h s S) (heap : HeapBytes h) : CacheKeys values := by
  intro k mem
  rw [append,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact before _ old
  obtain ⟨a,b,join⟩ := joined
  exact ⟨unionKeys word join (keySetRoom rep heap),fun _ call => copiedKeys word rep heap call⟩

end Lemma.Machine
