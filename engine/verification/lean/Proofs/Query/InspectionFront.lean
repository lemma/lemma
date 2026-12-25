module
public import Proofs.Query.InspectionEdges
public import Proofs.Query.InspectionKeys

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.InspectionMarks

open eval.query.inspection QueryRequired InspectionScan

/-- Only indices before the cursor will ever be read again. A mark for
a shared operand can be set many times without duplicating that entry. -/
structure Front (es : List Entry) (n : Nat) (s : State) (scan : Scan) (h : eval.heap.Heap) : Prop where
  size : n ≤ scan.marks.val.length
  earlier : ∀ ρ ∈ s.waiting, ∃ i e, i < n ∧ es[i]? = some e ∧ e.place = ρ
  marked : ∀ (i : Nat) (e : Entry), i < n → es[i]? = some e →
    (scan.marks.val[i]? = some true ↔ e.place ∈ s.waiting)
  keys : KSet h (.Keys scan.keys) s.keys

variable {c : Ctx} {es : List Entry} {n : Nat} {e : Entry} {s : State}
    {scan next : Scan} {h out : eval.heap.Heap}

theorem Front.skip (f : Front es (n+1) s scan h) (get : es[n]? = some e)
    (off : scan.marks.val[n]? = some false) (P : Program) :
    Front es n (visit P e s) scan h := by
  have absent : e.place ∉ s.waiting := fun active => by
    have := (f.marked n e (by omega) get).mpr active
    simp [off] at this
  have same : visit P e s = s := by
    cases s with
    | mk waiting keys =>
      simp only at absent
      simp only [visit,absent,false_and,or_false,State.mk.injEq]
      exact ⟨Set.ext (fun ρ => ⟨And.left,fun w => ⟨w,fun eq => absent (eq ▸ w)⟩⟩),rfl⟩
  rw [same]
  refine ⟨Nat.le_of_succ_le f.size,?_,fun i a lt => f.marked i a (by omega),f.keys⟩
  intro ρ mem
  obtain ⟨i,a,lt,ha,rfl⟩ := f.earlier ρ mem
  refine ⟨i,a,?_,ha,rfl⟩
  by_contra later
  obtain rfl : i = n := by omega
  rw [get] at ha
  cases ha
  exact absent mem

theorem Front.advance (f : Front es (n+1) s scan h) (answer : IsAnswer c es)
    (get : es[n]? = some e) (onMark : scan.marks.val[n]? = some true)
    (length : next.marks.val.length = scan.marks.val.length)
    (edges : ∀ (j : Nat) (a : Entry), es[j]? = some a →
      (next.marks.val[j]? = some true ↔ scan.marks.val[j]? = some true ∨ Edge c.prog e.place a.place))
    (keys : KSet out (.Keys next.keys) {k | k ∈ s.keys ∨ Leaf e.place k}) :
    Front es n (visit c.prog e s) next out := by
  have active := (f.marked n e (by omega) get).mp onMark
  have lt := (List.getElem?_eq_some_iff.mp get).1
  have unvisited := earlier_visit answer lt s f.earlier
  rw [(List.getElem?_eq_some_iff.mp get).2] at unvisited
  refine ⟨length.symm ▸ Nat.le_of_succ_le f.size,unvisited,?_,?_⟩
  · intro i a before ha
    rw [edges i a ha,f.marked i a (by omega) ha]
    have diff := places_ne answer.1 ha get (Nat.ne_of_lt before)
    simp only [visit,Set.mem_ofPred,active,ne_eq,diff,not_false_eq_true,and_true,true_and]
  · simpa only [visit,active,true_and] using keys

end Lemma.Link.InspectionMarks
