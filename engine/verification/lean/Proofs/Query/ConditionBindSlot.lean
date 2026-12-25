module
public import Proofs.Query.ConditionColumn
public import Proofs.Query.ConditionSolved
public import Proofs.Query.InspectionSwitch
public import Proofs.Bounds.GuardProbes

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine QueryRequired QueryContract

variable {c : Ctx} {d : Region c} {nodes : List ir.program.Node}
  {W : query.world.World} {h out : heap.Heap} {ms : Requireds} {ps : List Place}
  {π y : Place} {es : List Entry} {a : Answers} {i n : Nat} {id : Usize}

/-- All unfinished places share a single extra slot. Finished places keep
    their original solver index, regardless of their position in the memo. -/
def ColumnSlot {c : Ctx} (d : Region c) (ps : List Place) (n : Nat) (y : Place) (id : Usize) :=
  (id.val = n ∧ ¬ d.active y) ∨ (id.val < n ∧ ps[id.val]? = some y ∧ d.active y)

theorem answers_slot {p : outcome.Place}
    (finishedLen : ms.finished.val.length = ms.sets.val.length)
    (lookup : W.table.id_of p ⦃ r => match r with
      | none => ¬ d.active y
      | some i => ps[i.val]? = some y ∧
          (d.active y ↔ ms.finished.val[i.val]? = some true) ⦄) :
    Answers.slot W.table ms.finished.slice p ms.sets.len
      ⦃ ColumnSlot d ps ms.sets.val.length y ⦄ := by
  have size : ms.sets.len.val = ms.sets.val.length := by simp
  unfold Answers.slot
  refine spec_bind lookup ?_
  rintro (_|j) found
  · rw [spec_ok]
    exact .inl ⟨size,found⟩
  obtain ⟨loc,flag⟩ := found
  have len : (Slice.len ms.finished.slice).val = ms.finished.val.length := by simp [alloc.vec.Vec.val]
  by_cases lt : j < Slice.len ms.finished.slice
  · have index : j.val < ms.finished.val.length := by scalar_tac
    have read := List.getElem?_eq_getElem index
    have call := slice_index_ok (v := ms.finished.slice) (u := j) read
    simp only [lt,↓reduceIte,call,bind_ok]
    cases bit : ms.finished.val[j.val]
    · simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact .inl ⟨size,fun active => by rw [bit,flag.mp active] at read; contradiction⟩
    · simp only [↓reduceIte,spec_ok]
      exact .inr ⟨finishedLen ▸ index,loc,flag.mpr (by rw [read,bit])⟩
  · simp only [lt,↓reduceIte,spec_ok]
    refine .inl ⟨size,fun active => ?_⟩
    have := (List.getElem?_eq_some_iff.mp (flag.mp active)).1
    scalar_tac

theorem SolvedRows.slot (rows : SolvedRows d nodes W h ms ps)
    {p : outcome.Place} (hp : PlaceRep nodes h p y) :
    Answers.slot W.table ms.finished.slice p ms.sets.len
      ⦃ ColumnSlot d ps ms.sets.val.length y ⦄ :=
  answers_slot rows.finishedLen (rows.lookup hp)

def Stored {c : Ctx} (d : Region c) (h : heap.Heap) (a : Answers) (y : Place) (id : Usize) :=
  ∃ ks, a.sets.val[id.val]? = some ks ∧ KSet h ks {k | d.seed y k}

/-- Keep ordinary rows available even before their memo entries are bound.
    A probe updates its own slot and cannot overwrite a different place. -/
structure BoundRows {c : Ctx} (d : Region c) (ps : List Place) (n : Nat)
    (es : List Entry) (i : Nat) (h : heap.Heap) (a : Answers) : Prop where
  length : a.rows.val.length = i
  count : a.sets.val.length = n + 1
  plain : ∀ {y id}, ColumnSlot d ps n y id → (d.active y → probe y.expr = false) → Stored d h a y id
  row : ∀ {j y}, j < i → (es.map Entry.place)[j]? = some y →
    ∃ id, a.rows.val[j]? = some id ∧ ColumnSlot d ps n y id ∧ Stored d h a y id

theorem BoundRows.finish (b : BoundRows d ps n es es.length h a) : Columns d h es a := by
  refine ⟨b.length,?_⟩
  intro i y get
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_map] at lt
  obtain ⟨id,row,_,stored⟩ := b.row lt get
  obtain ⟨ks,slot,rep⟩ := stored
  exact ⟨id,ks,row,slot,rep⟩

theorem SolvedRows.first (rows : SolvedRows d nodes W h ms ps)
    {sets : alloc.vec.Vec KeySet} {v : alloc.vec.Vec Usize}
    (stored : sets.val = ms.sets.val ++ [.All]) (fresh : v.val = []) :
    BoundRows d ps ms.sets.val.length es 0 h ⟨sets,v⟩ := by
  refine ⟨by simp [fresh],by simp [stored],?_,fun lt => (Nat.not_lt_zero _ lt).elim⟩
  intro y id slot ordinary
  rcases slot with ⟨last,absent⟩ | ⟨lt,loc,active⟩
  · refine ⟨.All,by simp [stored,last],Set.eq_univ_of_forall ?_⟩
    exact fun _ inside => (absent inside).elim
  · obtain ⟨ks,get,keys⟩ := rows.keys loc active
    refine ⟨ks,by simp [stored,List.getElem?_append_left lt,get],?_⟩
    simpa [Region.seed,active,report_base (c := c) (ordinary active)] using keys

theorem BoundRows.activity (b : BoundRows d ps n es es.length h a)
    (j : Nat) (y : Place) (id : Usize) (get : (es.map Entry.place)[j]? = some y)
    (found : a.rows.val[j]? = some id) :
    id.val ≠ a.sets.val.length - 1 ↔ d.active y := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_map] at lt
  obtain ⟨k,read,slot,_⟩ := b.row lt get
  cases Option.some.inj (read.symm.trans found)
  rw [b.count,Nat.add_sub_cancel]
  rcases slot with ⟨rfl,no⟩ | ⟨lt,_,yes⟩
  · simp [no]
  · exact iff_of_true (ne_of_lt lt) yes

theorem BoundRows.push (b : BoundRows d ps n es i h a)
    {v : alloc.vec.Vec Usize} (push : v.val = a.rows.val ++ [id])
    (pick : (es.map Entry.place)[i]? = some y) (slot : ColumnSlot d ps n y id)
    (keys : Stored d h a y id) :
    BoundRows d ps n es (i+1) h { a with rows := v } := by
  refine ⟨by simp [push,b.length],b.count,b.plain,?_⟩
  intro j z lt get
  by_cases same : j = i
  · subst j
    cases Option.some.inj (pick.symm.trans get)
    exact ⟨id,by simp [push,← b.length],slot,keys⟩
  have prior : j < i := by omega
  obtain ⟨k,read,stored⟩ := b.row prior get
  exact ⟨k,by rw [show v.val = _ from push,List.getElem?_append_left (b.length ▸ prior)]; exact read,stored⟩

theorem BoundRows.update (b : BoundRows d ps n es i h a)
    (lt : id.val < n) (loc : ps[id.val]? = some y)
    (ext : HeapExtends h out) {ks : KeySet} (keys : KSet out ks {k | d.seed y k}) :
    let updated := { a with sets := a.sets.set id ks }
    BoundRows d ps n es i out updated ∧ Stored d out updated y id := by
  let updated := { a with sets := a.sets.set id ks }
  have index : id.val < a.sets.val.length := by rw [b.count]; omega
  have changed : Stored d out updated y id :=
    ⟨ks,by simp [updated,alloc.vec.Vec.set_val_eq,index],keys⟩
  have keep : ∀ {z j}, ColumnSlot d ps n z j → Stored d h a z j → Stored d out updated z j := by
    intro z j slot old
    by_cases same : id.val = j.val
    · cases usize_ext same
      rcases slot with ⟨eq,_⟩ | ⟨_,atId,_⟩
      · omega
      · cases Option.some.inj (loc.symm.trans atId)
        exact changed
    obtain ⟨oldSet,read,valid⟩ := old
    refine ⟨oldSet,?_,kSet_mono ext valid⟩
    simp [updated,alloc.vec.Vec.set_val_eq,same,read]
  refine ⟨⟨b.length,by simp [alloc.vec.Vec.set_val_eq,b.count],?_,?_⟩,changed⟩
  · exact fun slot plain => keep slot (b.plain slot plain)
  · intro j z before pick
    obtain ⟨k,read,slot,old⟩ := b.row before pick
    exact ⟨k,read,slot,keep slot old⟩

end Lemma.Ir.Execution.Conditions
