module
public import Proofs.Machine.BytesHeapIntern
public import Proofs.Machine.BytesQuery
public import Proofs.Plan.ReportsBounds
public import Proofs.Query.RustWorldSwap
public import Proofs.Query.RustMustGetL
public import Proofs.Query.RoomCountCloseTerms
public import Proofs.Query.RustAStepPlanned

/-! Physical room of the query world. A table's entry count bounds the storage requested
by insertions from the initial sixteen slots. WfKeyTable alone does not bound spare slots. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QueryMust Lemma.Link.RoomLedger Lemma.Link.QuerySearch

namespace Lemma.Machine

/-- Both buffers, including the slot high water of an insert-only table. -/
def IndexRoom (t : eval.table.KeyTable) : Prop :=
  VecFits t.entries.val.length keyEntryBytes ∧
  VecFits (max 16 (4 * t.entries.val.length)) slotBytes

theorem indexRoom_of_count {t : eval.table.KeyTable} (h : t.entries.val.length ≤ 2 ^ 56) :
    IndexRoom t := by
  exact ⟨by unfold VecFits keyEntryBytes isizeMax; omega, Lemma.Bytes.vecFits_slots le_rfl h⟩

theorem IndexRoom.slots {t : eval.table.KeyTable} (h : IndexRoom t)
    (hd : Lemma.Bytes.TableDoubled t) : VecFits t.slots.val.length slotBytes :=
  VecFits.mono h.2 hd.2 le_rfl

/-- Even when a specification forgets the old slots, a fresh allocation
at an insert is small. A rehash only runs above the half-full threshold.
The old and new allocations each fit separately at that point. -/
theorem IndexRoom.rehash {t : eval.table.KeyTable} (h : IndexRoom t)
    {old : Nat} (trigger : old / 2 < t.entries.val.length) :
    VecFits old slotBytes ∧ VecFits (Lemma.Bytes.grownSlots old) slotBytes := by
  have := Lemma.Bytes.grownSlots_le old
  exact ⟨VecFits.mono h.2 (by omega) le_rfl,VecFits.mono h.2 (by omega) le_rfl⟩

/-- An actual insert which changes the number of slots. The bound is
on its result and therefore applies to every prefix of a growing table. -/
theorem IndexRoom.insert {t u : eval.table.KeyTable} (room : IndexRoom u)
    {key value added} (wf : WfKeyTable t)
    (space : (∀ e ∈ t.entries.val, e.key ≠ key) → t.entries.val.length + 1 ≤ Usize.max)
    (call : eval.table.KeyTable.insert t key value = .ok (added,u))
    (changed : t.slots.val.length ≠ u.slots.val.length) :
    VecFits t.slots.val.length slotBytes ∧ VecFits u.slots.val.length slotBytes := by
  obtain ⟨p,eq,ins,-,slots⟩ := spec_imp_exists
    (Lemma.Bytes.insert_slots_spec t key value wf space)
  rw [call,Result.ok.injEq] at eq
  subst p
  rcases ins with ⟨rfl,-,len⟩ | ⟨-,-,rfl⟩
  · rcases slots rfl with ⟨-,same⟩ | ⟨trigger,grown⟩
    · exact (changed same.symm).elim
    · change u.slots.val.length = Lemma.Bytes.grownSlots t.slots.val.length at grown
      rw [grown]
      apply room.rehash
      rw [len,List.length_append,List.length_singleton]
      exact trigger
  · exact (changed rfl).elim

/-- Includes the item buffer and the private index of an IdSet. -/
def SetRoom (s : eval.query.table.IdSet) : Prop :=
  VecFits s.items.val.length idBytes ∧ IndexRoom s.index

theorem setRoom_of_count {s : eval.query.table.IdSet} {xs : List Nat} (rep : IdSetRep s xs)
    (count : xs.length ≤ 2 ^ 56) : SetRoom s := by
  have len : s.items.val.length = xs.length := by rw [← rep.1, List.length_map]
  exact ⟨by unfold VecFits idBytes isizeMax; omega,
    indexRoom_of_count ((QueryTable.idSetRep_entries rep).trans count)⟩

def PartsRoom (p : eval.query.table.Parts) : Prop :=
  SetRoom p.lists ∧ SetRoom p.insts ∧ SetRoom p.other

def RepRoom : eval.query.table.Rep → Prop
  | .Top p | .Plain _ p => PartsRoom p
  | .Single _ => True

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem partsRoom_of_rep {p : eval.query.table.Parts} {q : AParts}
    (h : PartsRep nodes heap p q) (cells : heap.cells.val.length ≤ 2 ^ 56) : PartsRoom p := by
  obtain ⟨⟨ls,hl,fl⟩,⟨is,hi,fi⟩,⟨os,ho,fo⟩⟩ := h
  refine ⟨setRoom_of_count hl ?_, setRoom_of_count hi ?_, setRoom_of_count ho ?_⟩
  · rw [← hl.1,List.length_map]
    exact (QueryAStep.idSet_vals_le hl fl).1.trans cells
  · rw [← hi.1,List.length_map]
    exact (QueryAStep.idSet_vals_le hi (vs := q.insts.map Value.inst)
      (List.forall₂_map_right_iff.mpr fi)).1.trans cells
  · rw [← ho.1,List.length_map]
    exact (QueryAStep.idSet_vals_le ho fo).1.trans cells

theorem repRoom_of_rep {r : eval.query.table.Rep} {a : ARep}
    (h : RepRep nodes heap r a) (cells : heap.cells.val.length ≤ 2 ^ 56) : RepRoom r := by
  cases r <;> cases a <;> simp only [RepRep, RepRoom] at h ⊢
  all_goals first | exact partsRoom_of_rep h cells | exact partsRoom_of_rep h.2 cells

def RecordRoom (r : eval.query.table.Record) : Prop :=
  RepRoom r.rep ∧ SetRoom r.elems ∧ SetRoom r.families ∧ SetRoom r.reads

theorem recordRoom_of_rep {r : eval.query.table.Record} {a : ARec} {ps : List Place}
    (h : RecordRep nodes heap ps r a) (cells : heap.cells.val.length ≤ 2 ^ 56)
    (places : ps.length ≤ 2 ^ 56) : RecordRoom r := by
  have bound {s : eval.query.table.IdSet} {xs : List Nat} {ys : List Place}
      (rep : IdSetRep s xs) (ids : List.Forall₂ (fun i π => ps[i]? = some π) xs ys) :
      SetRoom s := by
    apply setRoom_of_count rep
    rw [← rep.1,List.length_map]
    apply QueryAStep.idSet_len_le rep
    intro i hi
    obtain ⟨π,-,hp⟩ := QuerySearch.forall₂_mem_left ids hi
    exact (List.getElem?_eq_some_iff.mp hp).1.trans_le places
  obtain ⟨hr,⟨ts,ht,ft⟩,⟨fs,hf,ff⟩,⟨rs,hs,fr⟩,-⟩ := h
  refine ⟨repRoom_of_rep hr cells, setRoom_of_count ht ?_, bound hf ff, bound hs fr⟩
  rw [← ht.1,List.length_map]
  apply QueryAStep.idSet_len_le ht
  intro i hi
  obtain ⟨t,-,ht'⟩ := QuerySearch.forall₂_mem_left ft hi
  exact (Lists.thunk_lt ht').trans_le cells

/-- The heap budget pays for a full KeyedIndex per cell even after doubling.
Keep the actual 96-byte denominator until the last inequality. -/
theorem ledgerIndexFits {P : Program} {A : Annotations} {N : Nat}
    (plan : P.queryRoom A N ≤ roomCap) : VecFits (Hcells P A N) keyedIndexBytes := by
  have bound := (RoomCount.queryRoom_terms P A N).1.trans plan
  unfold bCell roomCap at bound
  unfold VecFits keyedIndexBytes isizeMax
  omega

/-- Heap buffers throughout a monotone run, including steps called on intermediate
heaps and the temporary depth table indexed by cell id. -/
structure PrefixBytes (last : eval.heap.Heap) : Prop where
  heap : HeapBytes last
  intern : GlobalBytes.InternCover last
  depths : VecFits last.cells.val.length optUsizeBytes
  earlier : ∀ (ns : List ir.program.Node) (h : eval.heap.Heap),
    HeapExtends h last → WfHeap ns h → CellsSmall h → HeapBytes h
  step : ∀ ctx h c L memo es, HeapExtends h last → StepEnv ctx h c L memo es → StepStatesFit ctx h c

theorem prefixBytes (wf : WfHeap nodes heap) (small : CellsSmall heap)
    (fits : VecFits heap.cells.val.length keyedIndexBytes) : PrefixBytes heap := by
  have earlier (ns : List ir.program.Node) (h : eval.heap.Heap) (ext : HeapExtends h heap)
      (hw : WfHeap ns h) (hs : CellsSmall h) : HeapBytes h :=
    heapBytes_of_cells hw hs (VecFits.mono fits ext.1.length_le le_rfl)
  have bytes := heapBytes_of_cells wf small fits
  refine ⟨bytes,GlobalBytes.internCover bytes,VecFits.mono fits le_rfl (by decide), earlier, ?_⟩
  intro ctx h c L memo es ext env
  exact stepStatesBytes ctx h c L memo es env
    (earlier _ h ext env.2.1.2.2.1 env.2.2.2.2.2.2.2.2)

/-- A global memo entry names a distinct member, even if a definition
is unreachable. Count actual member declarations using annotation spots. -/
theorem globalEntries {W : eval.query.world.World} {w : World} {ps T}
    (h : QueryWorld.GlobalsMemo heap W w ps T) (repr : w.ctx.Representable) :
    W.globals.entries.val.length < nameLimit := by
  let members := w.ctx.prog.definitions.zipIdx.flatMap fun p =>
    p.1.members.map fun m => (p.2, m.label, 0)
  have sub : tableKeys W.globals ⊆ members := by
    intro k hk
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hk
    obtain ⟨zero,D,m,hd,hm⟩ := h.2.2.1 e mem
    have label : m.label = e.key.2.1.val := by simpa using List.find?_some hm
    exact List.mem_flatMap.mpr ⟨(D,e.key.1.val),List.mem_zipIdx_iff_getElem?.mpr hd,
      List.mem_map.mpr ⟨m,List.mem_of_find?_eq_some hm,by simp [label,zero]⟩⟩
  have len := h.1.1.length_le_of_subset sub
  simp only [members,List.length_flatMap,List.length_map] at len
  rw [zipIdx_fst_sum w.ctx.prog (fun D => D.members.length)] at len
  exact (len.trans (members_le_spotNodes w.ctx.prog w.ctx.ann)).trans_lt repr.2.1.2.1

/-- Parallel world vectors at a machine boundary. Each finished record includes
its six possible sets, each with a separate table. -/
structure WorldBytes (W : eval.query.world.World) (h : eval.heap.Heap) : Prop where
  buffers : PrefixBytes h
  places : VecFits W.table.places.val.length placeBytes
  records : VecFits W.table.records.val.length bRecord
  index : IndexRoom W.table.index
  canon : VecFits W.canon.val.length optUsizeBytes
  swaps : VecFits W.swaps.val.length chunkBytes
  finished : VecFits W.finished.val.length 1
  waiting : VecFits W.waiting.val.length 1
  asked : VecFits W.asked.val.length chunkBytes
  classes : IndexRoom W.classes
  reached : IndexRoom W.reached
  renamer : IndexRoom W.renamer.memo
  globals : IndexRoom W.globals
  globalSets : VecFits W.global_sets.val.length (bIdSet + bVec)
  swapsAt : ∀ v ∈ W.swaps.val, VecFits v.val.length bSwap
  askedAt : ∀ (i : Nat) v, W.finished.val[i]? = some false → W.asked.val[i]? = some v →
    VecFits v.val.length placeBytes
  record : ∀ (i : Nat) r, W.finished.val[i]? = some true → W.table.records.val[i]? = some r → RecordRoom r

variable {Λ : Ledg} {ctx : eval.context.Ctx} {w : World} {wid : Bool} {G : List Key → Prop}
  {W : eval.query.world.World} {ps : List Place} {T : List Key} {account : SlotAccount}

theorem world_counts (h : MWorldL nodes Λ ctx w wid G W heap ps T account) :
    heap.cells.val.length ≤ Hcells Λ.P Λ.A Λ.N ∧ ps.length ≤ Pid Λ.P Λ.A Λ.N ∧
    W.renamer.memo.entries.val.length ≤ Hren Λ.P Λ.A Λ.N ∧
    W.classes.entries.val.length ≤ Sw Λ.P Λ.A Λ.N ∧ W.reached.entries.val.length ≤ Sw Λ.P Λ.A Λ.N := by
  have fits := h.ok.fits.current h.ok.bound T
  have held : ∃ rs ob eligible, LedgerInv nodes Λ.P Λ.A Λ.N {Λ.U.current T with places := eligible} Λ.heapB W heap ps T rs ob ∧
      ps.length ≤ Pid Λ.P Λ.A Λ.N := by
    cases account with
    | indexed =>
      obtain ⟨rs,ob,eg,l,-⟩ := h.led
      exact ⟨rs,ob,_,l.ledger,(length_le_card l.ledger.psNodup l.ledger.places).trans fits.places⟩
    | physical =>
      obtain ⟨⟨rs,ob,eg,l,-⟩,count⟩ := h.led
      exact ⟨rs,ob,_,l.ledger,count⟩
  obtain ⟨rs,ob,eligible,l,count⟩ := held
  have hf : StaticFits Λ.P Λ.A Λ.N {Λ.U.current T with places := eligible} Λ.Dr Λ.heapB :=
    {fits.toStaticFits with}
  refine ⟨ledger_cells l h.wf hf,count,ledger_memo l h.wf hf,
    h.rep.classes.2.1.trans l.roots,?_⟩
  rw [← tableKeys_length]
  exact (length_le_card_rel l.reachedNodup l.reached
    fun _ _ _ _ _ a b => reachRel_inj h.wf a b).trans (l.reachedCard.trans hf.reached)

set_option maxRecDepth 4096 in
theorem recordVecFits {n : Nat} (h : n * bRecord ≤ roomCap) : VecFits n bRecord :=
  Lemma.Bytes.AddressWidth.fits_of_room (w := .w64) (n := n) (b := bRecord) h (by decide)

theorem worldBytes (h : MWorldL nodes Λ ctx w wid G W heap ps T account)
    (hn : WfExprs nodes) (repr : w.ctx.Representable)
    (plan : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap) : WorldBytes W heap := by
  obtain ⟨hc,hp,hm,hcl,hr⟩ := world_counts h
  obtain ⟨cells,memo,places,-⟩ := RoomCount.queryRoom_terms Λ.P Λ.A Λ.N
  have roots := RoomCount.sw_le_dc Λ.P Λ.A Λ.N
  have dc := (RoomCount.close_terms_lt plan).2.2.2.2.2.1
  have fits := VecFits.mono (ledgerIndexFits plan) hc le_rfl
  simp only [bCell,bRecord,bKeyEntry,roomCap] at cells memo places plan
  have pc : ps.length ≤ 2 ^ 56 := by omega
  have bytes : VecFits ps.length bRecord := recordVecFits ((Nat.mul_le_mul_right _ hp).trans (places.trans plan))
  obtain ⟨pl,nd,rl,wi,find,back⟩ := h.rep.table
  have idx : QuerySearch.SeenRep nodes heap W.table.places.val W.table.index ps := ⟨pl,nd,wi,find,back⟩
  have glob := globalEntries h.rep.globals repr
  unfold nameLimit at glob
  refine ⟨prefixBytes h.wf h.small fits,VecFits.mono bytes pl.length_eq.le (by decide),
    rl.symm ▸ bytes,indexRoom_of_count ((seenRep_entries idx).trans pc),
    VecFits.mono bytes h.rep.canonLen.le (by decide),VecFits.mono bytes h.rep.swapsLen.le (by decide),
    VecFits.mono bytes h.rep.finishedLen.le (by decide),VecFits.mono bytes h.rep.waitingLen.le (by decide),
    VecFits.mono bytes h.rep.askedLen.le (by decide),indexRoom_of_count (by omega),
    indexRoom_of_count (by omega),indexRoom_of_count (by omega),
    indexRoom_of_count (by omega),?_,?_,?_,?_⟩
  · rw [h.rep.globals.2.1]
    unfold VecFits bIdSet bVec isizeMax
    omega
  · intro v mem
    obtain ⟨i,atIndex⟩ := List.getElem?_of_mem mem
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [h.rep.swapsLen] at bound
    have get := List.getElem?_eq_getElem bound
    obtain ⟨p,-,place⟩ := Lists.forall₂_getElem?_right pl get
    exact VecFits.mono fits ((h.rep.swapsLe i _ v get atIndex).trans
      (QueryWorld.placeRep_path_lt h.wf place).le) (by decide)
  · intro i v unfinished get
    have bound := (List.getElem?_eq_some_iff.mp get).1
    rw [h.rep.askedLen,← h.rep.waitingLen] at bound
    have idle : W.waiting.val[i]? = some false := by
      have := h.idle i
      rw [List.getElem?_eq_getElem bound] at this ⊢
      cases eq : W.waiting.val[i] with
      | false => rfl
      | true => exact (this (congrArg some eq)).elim
    have sub : v.val ⊆ W.table.places.val := by
      intro p mem
      obtain ⟨ρ,j,pr,found,-⟩ := h.rep.askedFin i v idle unfinished get p mem
      obtain ⟨q,hq,qr⟩ := Lists.forall₂_getElem?_right pl found
      obtain ⟨f,x⟩ := placeRep_inj hn h.wf pr qr
      rw [QueryTable.place_ext (congrArg (·.val) f) (congrArg (·.val) x)]
      exact List.mem_of_getElem? hq
    exact VecFits.mono bytes (((h.rep.askedNodup i v get).length_le_of_subset sub).trans
      pl.length_eq.le) (by decide)
  intro i r done mem
  have lt := (List.getElem?_eq_some_iff.mp mem).1
  rw [rl] at lt
  obtain ⟨a,rep,-⟩ := h.rep.finished i _ r (List.getElem?_eq_getElem lt) done mem
  exact recordRoom_of_rep rep (by omega) pc

end Lemma.Machine
