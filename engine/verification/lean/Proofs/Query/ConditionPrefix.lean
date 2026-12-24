module
public import Proofs.Query.ConditionAdd

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work

variable [DecidableEq Place] {places : List Place} {rules : Place → Gate}
    {v dst : Votes} {i : Usize} {y : Place} {P : Program} {base same : Place → Bool} {b : Bool}

abbrev inputs (rules : Place → Gate) := fun y => (rules y).inputs
abbrev allowanceAt (rules : Place → Gate) := fun y => (rules y).slack

def votes (r : Gate) := Work.pending [] r.inputs - r.slack

theorem any_votes (xs : List Place) : votes (.any xs) = 1 := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [votes,Gate.any,Work.pending]

theorem gate_votes (off : base y = false) :
    votes (gate P base same b y) = 1 ∨ votes (gate P base same b y) = 2 := by
  simp only [gate,off,Bool.false_eq_true,↓reduceIte]
  split
  · split
    · exact .inl rfl
    · exact .inl (any_votes _)
  · unfold Gate.choice
    split
    · exact .inl (any_votes _)
    · exact .inr rfl
  · exact .inl (any_votes _)

def indexAt (rules : Place → Gate) (places : List Place) (n : Nat) :=
  reverseIndex (inputs rules) (places.take n)

structure Prefix (places : List Place) (rules : Place → Gate) (i : Nat) (v : Votes) : Prop where
  rows : Registered places v (indexAt rules places i)
  size : v.left.val.length = places.length
  value : ∀ (j : Nat) (a : Usize) x, v.left.val[j]? = some a → places[j]? = some x →
      a.val = if j < i then votes (rules x) else 1

omit [DecidableEq Place] in
theorem empty_counts (init : EmptyAt places.length v) :
    ∀ (j : Nat) (a : Usize), v.left.val[j]? = some a → a.val = 1 := by
  intro j a get
  rw [init.2,List.getElem?_replicate] at get
  split at get
  · cases get; rfl
  · contradiction

theorem begin_prefix (init : EmptyAt places.length v) : Prefix places rules 0 v :=
  ⟨init.registered,by simp [init.2],fun j a _ ha _ => by simpa using empty_counts init j a ha⟩

theorem Prefix.complete (built : Prefix places rules places.length v) :
    Registered places v (reverseIndex (inputs rules) places) ∧
    Counters places v.left.val (start (inputs rules) (allowanceAt rules) places).left := by
  refine ⟨by simpa only [indexAt,List.take_length] using built.rows,built.size,?_⟩
  intro j a x ha hx
  have inside := (List.getElem?_eq_some_iff.mp hx).1
  simpa only [votes,inputs,allowanceAt,start,List.mem_of_getElem? hx,inside,↓reduceIte] using built.value j a x ha hx

theorem Prefix.advance (built : Prefix places rules i.val v) (key : places[i.val]? = some y)
    (registered : Registered places dst
      ((edges (rules y).inputs).foldl (link y) (indexAt rules places i.val)))
    (change : (dst.left = v.left ∧ votes (rules y) = 1) ∨
       ∃ val : Usize, dst.left = v.left.set i val ∧ val.val = votes (rules y)) :
    Prefix places rules (i.val+1) dst := by
  have valid := (List.getElem?_eq_some_iff.mp key).1
  have cap : i.val < v.left.val.length := by rwa [built.size]
  constructor
  · rw [indexAt,List.take_succ_eq_append_getElem valid,reverseIndex,List.foldl_append,
      List.foldl_cons,List.foldl_nil,(List.getElem?_eq_some_iff.mp key).2]
    exact registered
  · rcases change with ⟨eq,_⟩ | ⟨val,eq,_⟩ <;> simp [eq,alloc.vec.Vec.set_val_eq,built.size]
  · intro j a x ha hx
    by_cases eq : i.val = j
    · subst j
      rw [key] at hx
      cases hx
      rcases change with ⟨same,one⟩ | ⟨val,replace,number⟩
      · rw [same] at ha
        simpa [one] using built.value _ _ _ ha key
      · rw [replace,alloc.vec.Vec.set_val_eq,List.getElem?_set_self cap] at ha
        cases ha
        simpa using number
    · have kept : v.left.val[j]? = some a := by
        rcases change with ⟨same,_⟩ | ⟨val,replace,_⟩
        · rwa [same] at ha
        · rwa [replace,alloc.vec.Vec.set_val_eq,List.getElem?_set_ne eq] at ha
      simp only [show j < i.val + 1 ↔ j < i.val by omega]
      exact built.value _ _ _ kept hx

theorem Prefix.seed (built : Prefix places (gate P base same b) i.val v)
    (key : places[i.val]? = some y) (seed : base y = true) :
    Prefix places (gate P base same b) (i.val+1) {v with left := v.left.set i 0#usize} := by
  refine built.advance key ?_ (.inr ⟨0#usize,rfl,?_⟩)
  · simp only [gate,seed,↓reduceIte]
    exact built.rows
  · simp only [gate,seed,↓reduceIte]; rfl

theorem Prefix.settle (built : Prefix places (gate P base same b) i.val v)
    (key : places[i.val]? = some y) (off : base y = false)
    (placed : Built places v (indexAt (gate P base same b) places i.val) i y
      (gate P base same b y) dst) :
    Prefix places (gate P base same b) (i.val+1) dst := by
  refine built.advance key placed.1 ?_
  have counts := placed.2
  change dst.left = if votes (gate P base same b y) = 2 then _ else _ at counts
  rcases gate_votes (P := P) (same := same) (b := b) off with one | two
  · exact .inl ⟨by simpa [one] using counts,one⟩
  · exact .inr ⟨2#usize,by simpa [two] using counts,by rw [two]; rfl⟩

omit [DecidableEq Place] in
theorem gate_edges (x : Place) : (edges (gate P base same b x).inputs).length ≤ allowance x := by
  have any : ∀ xs : List Place, (edges (Gate.any xs).inputs).length = xs.length := by
    intro xs
    cases xs <;> rfl
  have min : 4 ≤ allowance x := le_max_left _ _
  unfold gate
  split
  · exact Nat.zero_le _
  split
  · split
    · exact Nat.zero_le _
    · rw [any,List.length_singleton]; omega
  · unfold Gate.choice
    dsimp only
    split
    · rw [any,List.length_cons,List.length_singleton]; omega
    · exact min
  · rw [any,List.length_map]; exact le_max_right _ _

def traffic (places : List Place) := (places.map allowance).sum

theorem index_space (key : places[i.val]? = some y) (q : Place) :
    (indexAt (gate P base same b) places i.val q).length + allowance y ≤ traffic places := by
  have cap := (List.getElem?_eq_some_iff.mp key).1
  let needs := inputs (gate P base same b)
  have bound : ∀ xs : List Place, edgeCount needs xs ≤ traffic xs := by
    intro xs
    induction xs with
    | nil => simp [traffic,edgeCount]
    | cons x xs ih =>
      simp only [traffic,List.map_cons,List.sum_cons,edgeCount,List.flatMap_cons,List.length_append]
      exact Nat.add_le_add (gate_edges x) ih
  have row := index_slots needs (places.take i.val) {q}
  simp only [slots,Finset.sum_singleton] at row
  have cost := row.trans (bound _)
  have total : traffic (places.take i.val) + allowance y ≤ traffic places := by
    conv => rhs; rw [← List.take_append_drop i.val places,List.drop_eq_getElem_cons cap,
      (List.getElem?_eq_some_iff.mp key).2]
    simp [traffic]
  exact (Nat.add_le_add_right cost _).trans total

end Lemma.Ir.Execution.Conditions
