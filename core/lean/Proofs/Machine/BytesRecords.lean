module
public import Proofs.Machine.BytesComputed
public import Proofs.Machine.BytesPrivateHistory

/-! The origin of each occupied record slot, including unfinished slots.
An inverse starts with a copy, runs zero or more swaps, interns the two
place vectors, then replaces one record. A recall allocates another copy. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Proofs Lemma.Link.HeapSpec
open Lemma.Link.QueryWorld Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

variable {W V : eval.query.world.World} {h : eval.heap.Heap} {i c : Usize}

theorem retainRecord (word : Usize.max = 2^64-1) {r} (room : RecordRoom r)
    (created : RecordSets Built r) : RecordSets Retained r :=
  ⟨retainRep word room.1 created.1,retainSet word room.2.1 created.2.1,
    retainSet word room.2.2.1 created.2.2.1,retainSet word room.2.2.2 created.2.2.2⟩

theorem computedRecord (word : Usize.max = 2^64-1) {p r hv}
    (call : W.compute h p = ok (.Ok r,V,hv)) (size : SmallRecord hv r) :
    RecordSets Retained r := by
  obtain ⟨cells,nodes,ps,a,slots,rep⟩ := size
  exact retainRecord word (recordRoom_of_rep rep (cells.trans (by decide)) (slots.trans (by decide)))
    (Creator.compute _ call)

theorem initialRecord (word : Usize.max = 2^64-1) {r} (empty : Record.empty = ok r) :
    RecordSets Retained r := by
  obtain ⟨s,new,_⟩ := spec_imp_exists QueryTable.idSet_new_spec
  have kept := (freshReads word new).2
  simp only [Record.empty,Rep.empty,Parts.empty,new,bind_ok] at empty
  cases Result.ok_injective empty
  exact ⟨⟨kept,kept,kept⟩,kept,kept,kept⟩

theorem copiedRecord (word : Usize.max = 2^64-1) {r} (src : ChildRecord V h r) :
    RecordStorage V r ∧ RecordSets Retained r := by
  have storage := recordStorage word src
  refine ⟨storage,retainRecord word storage.2.1 ?_⟩
  have built {s} (index : CopiedIndex s) : Built s := by
    obtain ⟨_,_,first,new,path⟩ := index
    exact ⟨first,new,path.1⟩
  obtain ⟨_,_,e,f,d,parts⟩ := storage
  refine ⟨?_,built e,built f,built d⟩
  obtain ⟨rep,elems,families,reads,global⟩ := r
  change RepSets CopiedIndex rep at parts
  change RepSets Built rep
  cases rep <;> simp only [RepSets] at parts ⊢
  all_goals exact ⟨built parts.1,built parts.2.1,built parts.2.2⟩

/-- At the exit, even if the swap vector was empty, the live frame is
the source of the moved rep and element set. -/
theorem lastFrame {id z t} (run : MatStorage RenameSpace id z t) :
    ∀ X hv r e f d, t = tup X (hv,r,e,f,d) → MatSpace (X,hv,r,e,f,d,0#usize) := by
  induction run with
  | @stop z t eq tag =>
    obtain ⟨Y,hy,u,s,a,b,k⟩ := z
    obtain ⟨space,_,rfl⟩ := tag
    intro X hv r e f d finish
    simp only [tup,Prod.mk.injEq] at finish
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := finish
    exact space
  | more _ _ _ ih => exact ih

/-- A creator is attached to the physical index, even for an empty record.
The two completed cases retain the exact generated call and write. -/
inductive Origin : Nat → Record → Prop
  | initial {W : eval.query.world.World} {p i V r} :
      W.id p = ok (i,V) → Record.empty = ok r →
      V.table.records.val = W.table.records.val ++ [r] →
      Origin W.table.records.val.length r
  | computed {W : eval.query.world.World} {p h r V hv i t} :
      W.compute h p = ok (.Ok r,V,hv) → V.table.set i r = ok t → Origin i.val r
  | image {W : eval.query.world.World} {h i c q r} :
      W.materialize h i c = ok q → MaterialSpace RenameSpace W h i c q →
      q.1.table.records.val[i.val]? = some r → Origin i.val r

def SlotHistory (xs : List Record) : Prop :=
  ∀ j r, xs[j]? = some r → Origin j r ∧ RecordSets Retained r

theorem SlotHistory.empty {xs : List Record} (empty : xs.length = 0) : SlotHistory xs := by
  intro j r atSlot
  have := (List.getElem?_eq_some_iff.mp atSlot).1
  omega

theorem SlotHistory.replace {xs : List Record} {j r} (prior : SlotHistory xs)
    (origin : Origin j r) (space : RecordSets Retained r) : SlotHistory (xs.set j r) := by
  intro k s slot
  by_cases eq : j = k
  · subst k
    have lt := (List.getElem?_eq_some_iff.mp slot).1
    rw [List.length_set] at lt
    rw [List.getElem?_set_self lt] at slot
    cases slot
    exact ⟨origin,space⟩
  rw [List.getElem?_set_ne eq] at slot
  exact prior k s slot

theorem Padding.keep (word : Usize.max = 2^64-1) {xs ys} (pad : Padding xs ys)
    (prior : SlotHistory xs) : SlotHistory ys := by
  induction pad with
  | refl => exact prior
  | trans _ _ left right => exact right (left prior)
  | @append W p i V r lookup empty added =>
    intro j s slot
    rw [added] at slot
    by_cases lt : j < W.table.records.val.length
    · rw [List.getElem?_append_left lt] at slot
      exact prior j s slot
    have len := (List.getElem?_eq_some_iff.mp slot).1
    rw [List.length_append,List.length_singleton] at len
    have eq : j = W.table.records.val.length := by omega
    subst j
    rw [List.getElem?_append_right le_rfl,Nat.sub_self] at slot
    cases slot
    exact ⟨.initial lookup empty added,initialRecord word empty⟩

/-- A read pays separately for the pre-existing source and every fresh
index, including fields discarded immediately by World.rep. -/
def ReadStorageAt (V : eval.query.world.World) (h : eval.heap.Heap) (r : Record) : Prop :=
  RecordStorage V r ∧ RecordSets Retained r ∧
  ∃ nodes ps π a, RecordRep nodes h ps r a ∧ StoredCopy nodes V h ps π r a ∧
    ∃ j : Nat, ∃ src : Record, ps[j]? = some π ∧ V.finished.val[j]? = some true ∧
      V.table.records.val[j]? = some src ∧ RecordRep nodes h ps src a ∧
      src.copy = ok r ∧ Origin j src ∧ RecordSets Retained src

theorem SlotHistory.read (word : Usize.max = 2^64-1) {r} (prior : SlotHistory V.table.records.val)
    (source : ChildRecord V h r) : ReadStorageAt V h r := by
  obtain ⟨copy,space⟩ := copiedRecord word source
  obtain ⟨_,nodes,ps,a,_,rep,π,stored⟩ := source
  refine ⟨copy,space,nodes,ps,π,a,rep,stored,?_⟩
  obtain ⟨j,src,slot,fin,atSrc,repSrc,call⟩ := stored
  exact ⟨j,src,slot,fin,atSrc,repSrc,call,prior j src atSrc⟩

/-- The order of writes and reads is preserved across compositions. In
particular, a materialization reads the old slot before interning either
of its place vectors. -/
inductive RecordPath (check : List Record → Prop)
    (read : eval.query.world.World → eval.heap.Heap → Record → Prop) :
    List Record → List Record → Prop
  | refl {xs} : RecordPath check read xs xs
  | pad {xs ys} : Padding xs ys → RecordPath check read xs ys
  | set {a b : PlaceTable} {i r} : a.set i r = ok b → b.records.val = a.records.val.set i.val r →
      Origin i.val r → RecordSets Retained r → check a.records.val →
      RecordPath check read a.records.val b.records.val
  | source {W : eval.query.world.World} {h i c q} :
      W.materialize h i c = ok q → MaterialSpace RenameSpace W h i c q →
      check W.table.records.val → RecordPath check read W.table.records.val W.table.records.val
  | copy {W : eval.query.world.World} {p h r V hv} :
      W.recall h p = ok (.Ok r,V,hv) → ChildRecord V hv r → read V hv r →
      RecordPath check read V.table.records.val V.table.records.val
  | trans {xs ys zs} : RecordPath check read xs ys → RecordPath check read ys zs →
      RecordPath check read xs zs

abbrev RecordSteps := RecordPath (fun _ => True) (fun _ _ _ => True)
abbrev StoredPath := RecordPath SlotHistory ReadStorageAt

theorem recordHistory (word : Usize.max = 2^64-1) {xs ys} (steps : RecordSteps xs ys)
    (prior : SlotHistory xs) : SlotHistory ys ∧ StoredPath xs ys := by
  induction steps with
  | refl => exact ⟨prior,.refl⟩
  | pad growth => exact ⟨growth.keep word prior,.pad growth⟩
  | set write eq origin space _ =>
    exact ⟨eq.symm ▸ prior.replace origin space,.set write eq origin space prior⟩
  | source call image _ => exact ⟨prior,.source call image prior⟩
  | copy call src _ => exact ⟨prior,.copy call src (prior.read word src)⟩
  | trans _ _ left right =>
    obtain ⟨mid,a⟩ := left prior
    obtain ⟨last,b⟩ := right mid
    exact ⟨last,.trans a b⟩

theorem materialRecords {q} (call : W.materialize h i c = ok q)
    (space : MaterialSpace RenameSpace W h i c q) :
    RecordSteps W.table.records.val q.1.table.records.val := by
  refine .trans (.source call space trivial) ?_
  have image := space
  obtain ⟨v,src,r,e,f,d,X,u,s,a,b,fs,Y,ds,Z,_,_,_,_,_,_,_,_,_,_,path,fi,di,fam,reads,
    _,_,_,slot,_,same,write,replace⟩ := space
  have final := lastFrame path X q.2 u s a b rfl
  have grow := (idsHistory fi).2.trans (idsHistory di).2
  rw [same] at grow
  exact .trans (.pad grow) (.set write replace (.image call image slot)
    ⟨final.2.1,final.2.2.1,fam,reads⟩ trivial)

/-- The item and entry vectors never shrink. The slot proof uses the actual
table at this point, including spare slots from earlier insertions. -/
theorem Retained.buffers {s} (space : Retained s) :
    GraphRoom s.items.val.length idBytes ∧ GraphRoom s.index.entries.val.length keyEntryBytes ∧
    GraphRoom s.index.slots.val.length slotBytes := by
  obtain ⟨⟨_,items,entries,_⟩,_,_,_,index,_⟩ := space
  exact ⟨items,entries,index.slots⟩

theorem Padding.length {xs ys} (pad : Padding xs ys) : xs.length ≤ ys.length := by
  induction pad with
  | refl => exact le_rfl
  | append _ _ eq => simp [eq]
  | trans _ _ left right => exact left.trans right

theorem RecordPath.length {check read xs ys} (steps : RecordPath check read xs ys) :
    xs.length ≤ ys.length := by
  induction steps with
  | refl | copy | source => exact le_rfl
  | pad growth => exact growth.length
  | set _ eq _ _ _ => simp [eq]
  | trans _ _ left right => exact left.trans right

open Lemma.Ir.Room

/-- Each prefix has its creators and the final record bound pays for
the outer allocation at that prefix, including a reallocation on padding. -/
def RecordPrefixes (xs ys : List Record) : Prop :=
  ∀ zs, RecordSteps xs zs → RecordSteps zs ys → SlotHistory zs ∧ GraphRoom zs.length bRecord

theorem recordPrefixes (word : Usize.max = 2^64-1) {xs ys} (start : SlotHistory xs)
    (bound : VecFits (List.length ys) bRecord) : RecordPrefixes xs ys := by
  intro zs pre post
  have fit := VecFits.mono bound post.length le_rfl
  have cap : max 8 (2 * zs.length + 4) * bRecord ≤ isizeMax := by
    rcases max_choice 8 (2 * zs.length + 4) with eq | eq <;> rw [eq]
    · decide
    exact fit
  exact ⟨(recordHistory word pre start).1,fit,fun _ _ a b =>
    ⟨(Nat.mul_le_mul_right _ a).trans cap,(Nat.mul_le_mul_right _ b).trans cap⟩⟩

end Lemma.Machine.GlobalBytes
