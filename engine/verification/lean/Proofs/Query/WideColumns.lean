module
public import Proofs.Query.WideColumnsSlot
public import Proofs.Query.ConditionGuardStep
public import Proofs.Query.ConditionForms

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine

variable {c : Ctx} {d : Region c} {es : List Entry} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : Requireds} {ps : List Place}
  {i : Nat} {y : Place} {id : Usize} {v u : Indices}
  {sets : alloc.vec.Vec KeySet} {bits : alloc.vec.Vec Bool}

/-- The common guard selector reads only the index relation. The widening
closure reads the parallel vector of initial blockage marks. -/
structure WideColumns (d : Region c) (es : List Entry) (a : Answers)
    (bits : alloc.vec.Vec Bool) : Prop where
  mapped : RowIndices es a
  current : Indexed d es a
  length : bits.val.length = es.length
  blocked : FlagsFor (es.map Entry.place) bits.val (wideBit d)

structure WidePrefix (d : Region c) (ps : List Place) (n : Nat) (es : List Entry)
    (i : Nat) (v : Indices) : Prop where
  length : v.val.length = i
  row : ∀ {j y}, j < i → (es.map Entry.place)[j]? = some y →
    ∃ id, v.val[j]? = some id ∧ ColumnSlot d ps n y id

theorem WidePrefix.push {n : Nat} (prefixRows : WidePrefix d ps n es i v)
    (atPlace : (es.map Entry.place)[i]? = some y) (slot : ColumnSlot d ps n y id)
    (push : u.val = v.val ++ [id]) :
    WidePrefix d ps n es (i + 1) u := by
  refine ⟨by simp [push,prefixRows.length],?_⟩
  intro j q lt get
  rw [push]
  by_cases earlier : j < i
  · rw [List.getElem?_append_left (prefixRows.length.symm ▸ earlier : j < v.val.length)]
    exact prefixRows.row earlier get
  have eq : j = i := by omega
  subst j
  rw [atPlace] at get
  cases get
  exact ⟨id,by rw [← prefixRows.length]; simp,slot⟩

theorem WideRows.finish (rows : WideRows c nodes W h ms ps)
    (stored : sets.val = ms.sets.val ++ [.All])
    (prefixRows : WidePrefix rows.region ps ms.sets.val.length es es.length v)
    (flags : bits.val = (es.map Entry.place).map (wideBit rows.region)) :
    WideColumns rows.region es ⟨sets,v⟩ bits := by
  refine ⟨?_,?_,by simp [flags],fun i q get => by rw [flags,List.getElem?_map,get]; rfl⟩
  · intro j q get
    have lt := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_map] at lt
    obtain ⟨k,read,slot⟩ := prefixRows.row lt get
    obtain ⟨ks,atSet,_⟩ := rows.bit stored slot
    exact ⟨k,ks,read,atSet⟩
  · intro j q k get read
    have lt := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_map] at lt
    obtain ⟨r,same,slot⟩ := prefixRows.row lt get
    change v.val[j]? = some k at read
    rw [read] at same
    cases same
    simp only [stored,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
    rcases slot with ⟨eq,off⟩ | ⟨small,_,on⟩
    · simp [eq,off]
    · simp [Nat.ne_of_lt small,on]

end Lemma.Ir.Execution.Conditions
