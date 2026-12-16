module
public import Proofs.Machine.BytesWorld
public import Proofs.Machine.BytesGlobalNested

/-! Storage of the operands before the caller copies or merges them. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

structure LimitsFit (ni ng np : Nat) : Prop where
  own : ni ≤ 2 ^ 55
  steps : ng ≤ 2 ^ 55
  places : np ≤ 2 ^ 55

theorem limitsFit {P : Program} {A N} (plan : P.queryRoom A N ≤ roomCap) :
    LimitsFit (Ins P A N) (Gst P A N) (Pid P A N) := by
  have own : Ins P A N * bIdSet ≤ P.queryRoom A N := by
    unfold Program.queryRoom; apply le_foldr_max; simp
  have steps : Gst P A N * bGlobalStep ≤ P.queryRoom A N := by
    unfold Program.queryRoom; apply le_foldr_max; simp
  have places := (RoomCount.queryRoom_terms P A N).2.2.1
  unfold bIdSet at own
  unfold bGlobalStep at steps
  unfold bRecord at places
  unfold roomCap at plan
  constructor <;> omega

/-- The budget for the full prefix remains available at every smaller length. -/
theorem wideRoomOf {n w : Nat} (count : n ≤ 2 ^ 55) (size : w ≤ 96) : GraphRoom n w := by
  have bound : max 8 (2*n+4) * w ≤ isizeMax :=
    (Nat.mul_le_mul_right w (show max 8 (2*n+4) ≤ 2 * 2^55 + 8 by omega)).trans
      ((Nat.mul_le_mul_left _ size).trans (by decide))
  exact ⟨(Nat.mul_le_mul_right _ (le_max_right ..)).trans bound,
    fun _ _ h k => ⟨(Nat.mul_le_mul_right _ h).trans bound,(Nat.mul_le_mul_right _ k).trans bound⟩⟩

def SetSpace (s : IdSet) : Prop :=
  SetRoom s ∧ GraphRoom s.items.val.length idBytes ∧
  GraphRoom s.index.entries.val.length keyEntryBytes ∧
  GraphRoom (max 16 (4 * s.index.entries.val.length)) slotBytes

theorem setSpace {s : IdSet} {xs} (rep : IdSetRep s xs) (cap : xs.length ≤ 2^56) : SetSpace s := by
  have room := setRoom_of_count rep cap
  exact ⟨room,graphRoom room.1 (by decide),graphRoom room.2.1 (by decide),
    graphRoom room.2.2 (by decide)⟩

theorem readsSpace {ps s} (size : List.length ps ≤ 2 ^ 55) (h : ReadsOk ps s) : SetSpace s := by
  obtain ⟨xs,rep,le⟩ := h
  exact setSpace rep ((length_le_of_rep rep le).trans (size.trans (by decide)))

def Retained (s : IdSet) : Prop :=
  SetSpace s ∧ ∃ t, KeyTable.new = ok t ∧ IndexHistory t s.index

theorem retained {s ps} (word : Usize.max = 2^64-1) (size : List.length ps ≤ 2^55)
    (read : ReadsOk ps s) (built : Built s) : Retained s := by
  obtain ⟨t,new,path⟩ := built
  refine ⟨readsSpace size read,t,new,indexHistory word new path ?_⟩
  obtain ⟨xs,rep,ids⟩ := read
  exact (QueryTable.idSetRep_entries rep).trans
    ((length_le_of_rep rep ids).trans (size.trans (by decide)))

def ChildCopies (v : alloc.vec.Vec Reached) : Prop :=
  ∀ x ∈ v.val, (∃ src : IdSet, src.copy = ok x.reads) ∧ Retained x.reads

theorem childCopies {v ps} (word : Usize.max = 2^64-1) (size : List.length ps ≤ 2^55)
    (copies : Copies v) (reads : ReadsAll ps v.val) : ChildCopies v := by
  intro x mem
  obtain ⟨src,copy⟩ := copies x mem
  exact ⟨⟨src,copy⟩,retained word size (reads x mem) (copyBuilt copy)⟩

def ChildrenSpace (v : alloc.vec.Vec Reached) : Prop :=
  GraphRoom v.val.length bReached ∧ ∀ x ∈ v.val, SetSpace x.reads

theorem childrenSpace {v : alloc.vec.Vec Reached} {ps}
    (size : List.length ps ≤ 2^55) (count : v.val.length ≤ 2^55)
    (reads : ReadsAll ps v.val) : ChildrenSpace v :=
  ⟨wideRoomOf count (by decide),fun x hx => readsSpace size (reads x hx)⟩

theorem freshReads {s : IdSet} (word : Usize.max = 2^64-1) (new : IdSet.new = ok s) :
    SmallReads s ∧ Retained s := by
  obtain ⟨v,eq,rep⟩ := spec_imp_exists QueryTable.idSet_new_spec
  cases Result.ok_injective (eq.symm.trans new)
  have read : ReadsOk [] s := ⟨[],rep,by simp⟩
  exact ⟨⟨[],by simp,read⟩,retained (ps := []) word (by simp) read (builtNew eq)⟩

theorem copiedReads {s t : IdSet} (word : Usize.max = 2^64-1) (small : SmallReads s)
    (copy : s.copy = ok t) : SmallReads t ∧ Retained t := by
  obtain ⟨ps,cap,xs,rep,ids⟩ := small
  have count := (length_le_of_rep rep ids).trans cap
  obtain ⟨v,eq,rep'⟩ := spec_imp_exists (QueryTable.idSet_copy_spec rep (by omega))
  cases Result.ok_injective (eq.symm.trans copy)
  have read : ReadsOk ps t := ⟨xs,rep',ids⟩
  exact ⟨⟨ps,cap,read⟩,retained word cap read (copyBuilt eq)⟩

def ReadStorage (src : IdSet) (id : Usize) (dst : IdSet) : Prop :=
  Retained src ∧ Retained dst ∧ ∃ mid added,
    src.copy = ok mid ∧ Retained mid ∧ mid.insert id = ok (added,dst) ∧ Inserts mid.index dst.index

theorem readStorage {src id dst} (word : Usize.max = 2^64-1)
    (input : SmallReads src ∧ Retained src) (out : SmallReads dst) (run : ReadBuild src id dst) :
    ReadStorage src id dst := by
  obtain ⟨mid,added,copy,ins⟩ := run
  obtain ⟨ps,cap,read⟩ := out
  exact ⟨input.2,retained word cap read ((copyBuilt copy).more (single ins)),mid,added,copy,
    (copiedReads word input.1 copy).2,ins,single ins⟩

/-- All fresh sets in a returned record, including fields discarded by rep. -/
def CopiedIndex (s : IdSet) : Prop :=
  ∃ src : IdSet, src.copy = ok s ∧ ∃ first, KeyTable.new = ok first ∧ IndexHistory first s.index

theorem indexAtCapacity {t : KeyTable} {first : KeyTable} (space : t.entries.val.length + 1 ≤ Usize.max)
    (new : KeyTable.new = ok first) (path : Inserts first t)
    (room : IndexRoom t) : IndexHistory first t := by
  have bound : ∀ u, Inserts first u → Inserts u t → GraphIndex u := by
    intro u pre post
    have le := post.length
    have slots := (pre.slotsOfRoom new (by omega)).2
    have entries := VecFits.mono room.1 le le_rfl
    have size := VecFits.mono room.2 (max_le_max (le_refl 16) (Nat.mul_le_mul_left 4 le)) le_rfl
    exact ⟨⟨entries,size⟩,graphRoom entries (by decide),
      graphRoom (VecFits.mono size slots le_rfl) (by decide)⟩
  exact ⟨path,bound _ path .refl,bound⟩

theorem indexOfRoom {t : KeyTable} {first : KeyTable} (word : Usize.max = 2^64-1)
    (new : KeyTable.new = ok first) (path : Inserts first t)
    (room : IndexRoom t) : IndexHistory first t := by
  have cap := room.1
  unfold VecFits keyEntryBytes isizeMax at cap
  exact indexAtCapacity (by omega) new path room

theorem builtIndex {t : IdSet} {first : KeyTable} (word : Usize.max = 2^64-1)
    (new : KeyTable.new = ok first) (path : Inserts first t.index)
    (room : SetRoom t) : IndexHistory first t.index :=
  indexOfRoom word new path room.2

theorem copiedIndex {s t : IdSet} (word : Usize.max = 2^64-1) (copy : s.copy = ok t)
    (room : SetRoom t) : CopiedIndex t := by
  obtain ⟨first,new,path⟩ := copyBuilt copy
  exact ⟨s,copy,first,new,builtIndex word new path room⟩

def RecordStorage (V : eval.query.world.World) (r : Record) : Prop :=
  (∃ i : Nat, ∃ src : Record, V.finished.val[i]? = some true ∧
    V.table.records.val[i]? = some src ∧ RecordRoom src ∧ src.copy = ok r) ∧
  RecordRoom r ∧ CopiedIndex r.elems ∧ CopiedIndex r.families ∧ CopiedIndex r.reads ∧
    match r.rep with
    | .Single _ => True
    | .Top p | .Plain _ p => CopiedIndex p.lists ∧ CopiedIndex p.insts ∧ CopiedIndex p.other

theorem partsStorage {s t : Parts} (word : Usize.max = 2^64-1)
    (copy : s.copy = ok t) (room : PartsRoom t) :
    CopiedIndex t.lists ∧ CopiedIndex t.insts ∧ CopiedIndex t.other := by
  unfold Parts.copy at copy
  obtain ⟨a,ca,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨b,cb,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨c,cc,copy⟩ := (bind_eq_ok ..).mp copy
  cases Result.ok_injective copy
  exact ⟨copiedIndex word ca room.1,copiedIndex word cb room.2.1,copiedIndex word cc room.2.2⟩

def CopiesOfRep : Rep → Prop
  | .Single _ => True
  | .Top p | .Plain _ p => CopiedIndex p.lists ∧ CopiedIndex p.insts ∧ CopiedIndex p.other

theorem repCopies {src u : Rep} (word : Usize.max = 2^64-1) (cu : src.copy = ok u)
    (part : RepRoom u) : CopiesOfRep u := by
  cases src <;> simp only [Rep.copy] at cu
  · obtain ⟨v,cv,cu⟩ := (bind_eq_ok ..).mp cu
    cases Result.ok_injective cu
    exact partsStorage word cv part
  · cases Result.ok_injective cu
    exact trivial
  · obtain ⟨v,cv,cu⟩ := (bind_eq_ok ..).mp cu
    cases Result.ok_injective cu
    exact partsStorage word cv part

theorem recordStorage {V hv r} (word : Usize.max = 2^64-1)
    (small : ChildRecord V hv r) : RecordStorage V r := by
  obtain ⟨cells,nodes,ps,a,slots,rep,π,i,src,-,fin,lookup,stored,copy⟩ := small
  have space := recordRoom_of_rep rep (cells.trans (by decide)) (slots.trans (by decide))
  have before := recordRoom_of_rep stored (cells.trans (by decide)) (slots.trans (by decide))
  refine ⟨⟨i,src,fin,lookup,before,copy⟩,?_⟩
  unfold Record.copy at copy
  obtain ⟨u,cu,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨e,ce,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨f,cf,copy⟩ := (bind_eq_ok ..).mp copy
  obtain ⟨d,cd,copy⟩ := (bind_eq_ok ..).mp copy
  cases Result.ok_injective copy
  refine ⟨space,copiedIndex word ce space.2.1,copiedIndex word cf space.2.2.1,
    copiedIndex word cd space.2.2.2,?_⟩
  have repSpace := repCopies word cu space.1
  cases u <;> exact repSpace

theorem appBuilt {W : eval.query.world.World} {h s path js pid out}
    (call : W.app_children_loop h s (alloc.vec.Vec.new _) path js pid 0#usize = ok (tup W out)) :
    ∀ x ∈ out.val, ReadBuild s pid x.reads := by
  unfold eval.query.world.World.app_children_loop at call
  let made := fun v : Children => ∀ x ∈ v.val, ReadBuild s pid x.reads
  refine QueryCanon.loop_ok_inv (fun z => made z.1) (fun z => made (wx z)) ?_
    (by simp [made]) call
  rintro ⟨v,k⟩ prior x eq
  simp only [eval.query.world.World.app_children_loop.body] at eq
  split at eq
  · obtain ⟨i,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨p,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨u,push,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    split at push
    · obtain ⟨mid,copy,push⟩ := (bind_eq_ok ..).mp push
      obtain ⟨⟨b,dst⟩,insert,push⟩ := (bind_eq_ok ..).mp push
      intro y mem
      change y ∈ u.val at mem
      rw [Replay.vec_push_ok_val push] at mem
      rcases List.mem_append.mp mem with old | last
      · exact prior y old
      cases List.mem_singleton.mp last
      exact ⟨mid,b,copy,insert⟩
    · cases Result.ok_injective push
      exact prior
  · cases Result.ok_injective eq
    exact prior

end Lemma.Machine.GlobalBytes
