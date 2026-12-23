module
public import Proofs.Query.WorldRounds
public import Proofs.Query.SizeBase

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link

namespace Lemma.Ir.Execution

open QueryTable WorldEnsure

theorem record_set_bounds {nodes : List ir.program.Node} {h : eval.heap.Heap}
    {ps : List Place} {r s : eval.query.table.IdSet} {ts fs : List Nat}
    {xs : List Thunk} {ys : List Place} (te : IdSetRep r ts)
    (tr : List.Forall₂ (fun i t => ThunkRep nodes h i t) ts xs) (fe : IdSetRep s fs)
    (fr : List.Forall₂ (fun i p => ps[i]? = some p) fs ys) :
    ts.length ≤ h.cells.val.length ∧ fs.length ≤ ps.length := by
  have elements : ts.length ≤ h.cells.val.length := by
    refine nodup_lt_length te.2.1 fun i hi => ?_
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨t,-,ht⟩ := Lemma.Ir.forall₂_getElem? tr hk
    exact Lemma.Link.ThunkRep.lt ht
  have families : fs.length ≤ ps.length := by
    refine nodup_lt_length fe.2.1 fun i hi => ?_
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨p,-,hp⟩ := Lemma.Ir.forall₂_getElem? fr hk
    exact (List.getElem?_eq_some_iff.mp hp).1
  exact ⟨elements,families⟩

/-- The semantic part and the two physical id sets have separate bounds.
Late reads can use the bounds even when the source has a different index. -/
theorem record_parts_space {nodes : List ir.program.Node} {h : eval.heap.Heap}
    {ps : List Place} {ws : eval.query.ways.Ways} {r : eval.query.table.Record} {a : ARec}
    (stored : RecordRep nodes h ps ws r a)
    (wy : ∀ j ∈ r.ways.items.val.map (·.val), j < ws.ways.val.length) :
    a.size ≤ 4 * h.cells.val.length + ps.length ∧
      r.reads.items.val.length + r.ways.items.val.length ≤ ps.length + ws.ways.val.length := by
  obtain ⟨rep,⟨ts,te,tr⟩,⟨fs,fe,fr⟩,⟨rs,ys,re,ye,ri,-⟩,-⟩ := stored
  have values := repRep_size rep
  obtain ⟨elements,families⟩ := record_set_bounds te tr fe fr
  have reads := nodup_lt_length re.2.1 ri
  rw [ye.1] at wy
  have ways := nodup_lt_length ye.2.1 wy
  unfold ARec.size
  rw [← tr.length_eq,← fr.length_eq,idSetRep_length re,idSetRep_length ye]
  constructor <;> omega

/-- All five parts of a record draw from the world that contains it.
    Each set counts a physical id once, including on repeated reads. -/
theorem stored_record_space {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
    {W : eval.query.world.World} {h : eval.heap.Heap} {ps : List Place} {π : Place}
    {r : eval.query.table.Record} {a : ARec}
    (inv : WorldCore nodes c w W h ps) (atRow : RecAt nodes h ps W.ways w π r a) :
    recSize r a ≤ 4 * Lemma.Size.held W h := by
  obtain ⟨values,indices⟩ := record_parts_space atRow.1 atRow.2.2.1
  unfold recSize Lemma.Size.held
  rw [inv.table.1.length_eq]
  omega

end Lemma.Ir.Execution
