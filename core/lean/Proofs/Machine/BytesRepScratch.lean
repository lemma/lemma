module
public import Proofs.Machine.BytesSearchVisit

/-! Storage below Rep.add and Rep.join. A union starts by copying its left
set. The three unions are still allocated when at_top discards the lists. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

def UnionWork (a b y : IdSet) :=
  ∃ x flag, a.copy = ok x ∧ Retained x ∧ x.insert_all b = ok (flag,y) ∧ Inserts x.index y.index

theorem unionWork (word : Usize.max = 2^64-1) {a b y ids} (src : IdSetRep a ids)
    (len : ids.length ≤ 2^56) (call : IdSet.union a b = ok y) : UnionWork a b y := by
  unfold IdSet.union at call
  obtain ⟨x,copy,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨flag,u⟩,ins,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨v,eq,rep⟩ := spec_imp_exists (QueryTable.idSet_copy_spec src (by omega))
  cases Result.ok_injective (eq.symm.trans copy)
  exact ⟨x,flag,copy,retainSet word (setRoom_of_count rep len) (copyBuilt copy),ins,join ins⟩

def PartsWork (p q : Parts) := ∃ y, Parts.join p q = ok y ∧ PartSets Retained y ∧
  UnionWork p.lists q.lists y.lists ∧ UnionWork p.insts q.insts y.insts ∧
  UnionWork p.other q.other y.other

def JoinWork : Rep → Rep → Prop
  | .Top p, .Top q | .Top p, .Plain _ q | .Plain _ p, .Top q | .Plain _ p, .Plain _ q =>
    PartsWork p q
  | _, _ => True

theorem partsWork (word : Usize.max = 2^64-1) {nodes} {h : eval.heap.Heap} {p q a b}
    (cells : h.cells.val.length ≤ 2^55)
    (left : PartsRep nodes h p a) (right : PartsRep nodes h q b) : PartsWork p q := by
  have cap (u v) (rep : PartsRep nodes h u v) : v.size ≤ 3 * h.cells.val.length :=
    repRep_size_le_cells (rp := .Top u) (q := .top v) rep
  have small := cap _ _ left
  obtain ⟨y,call,c,rep,-⟩ := spec_imp_exists (QueryTable.parts_join_spec left right
    (by have := cap _ _ right; omega))
  have room := partsRoom_of_rep rep (cells.trans (by decide))
  have made := Creator.combine y call
  refine ⟨y,call,⟨retainSet word room.1 made.1,retainSet word room.2.1 made.2.1,
    retainSet word room.2.2 made.2.2⟩,?_⟩
  unfold Parts.join at call
  obtain ⟨ls,lc,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨is,ic,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨os,oc,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨⟨xs,l,fl⟩,⟨ys,i,fi⟩,⟨zs,o,fo⟩⟩ := left
  have vl := forall₂_ids_le l.2.1 fl (fun _ _ h => h.lt)
  have vi := forall₂_ids_le i.2.1 fi (fun _ _ h => h.lt)
  have vo := forall₂_ids_le o.2.1 fo (fun _ _ h => h.lt)
  exact ⟨unionWork word l (by rw [fl.length_eq]; omega) lc,
    unionWork word i (by rw [fi.length_eq]; omega) ic,
    unionWork word o (by rw [fo.length_eq]; omega) oc⟩

theorem joinWork (word : Usize.max = 2^64-1) {nodes} {h : eval.heap.Heap} {r s a b}
    (cells : h.cells.val.length ≤ 2^55) (left : RepRep nodes h r a) (right : RepRep nodes h s b) :
    JoinWork r s := by
  cases r <;> cases s <;> try trivial
  all_goals
    cases a <;> simp only [RepRep] at left
    cases b <;> simp only [RepRep] at right
    first | exact partsWork word cells left right | exact partsWork word cells left right.2 |
      exact partsWork word cells left.2 right | exact partsWork word cells left.2 right.2

theorem outcomeBuilt {h o r} (call : Rep.of_outcome h o = ok r) : RepSets Built r := by
  unfold Rep.of_outcome at call
  cases o with
  | Violation =>
    obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
    split at call
    all_goals
      obtain ⟨parts,empty,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact Creator.emptyParts _ empty
  | Val =>
    obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
    split at call
    · cases Result.ok_injective call; trivial
    obtain ⟨parts,empty,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨cell,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨l,i,o⟩ := Creator.emptyParts _ empty
    cases cell <;> try exact (fail_not_ok call).elim
    all_goals
      obtain ⟨⟨flag,y⟩,ins,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      first | exact ⟨l,i,o.more (single ins)⟩ | exact ⟨l,i.more (single ins),o⟩ |
        exact ⟨l.more (single ins),i,o⟩

def RepAddWork (h : eval.heap.Heap) (src : Rep) (o : eval.outcome.Outcome) (dst : Rep) :=
  ∃ one, Rep.of_outcome h o = ok one ∧ RepSets Retained one ∧
    src.join one = ok dst ∧ JoinWork src one

theorem repAddWork (word : Usize.max = 2^64-1) {nodes h} {src a o outcome dst}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (prev : RepRep nodes h src a) (rep : OutcomeRep nodes h o outcome)
    (call : Rep.add h src o = ok dst) : RepAddWork h src o dst := by
  unfold Rep.add at call
  obtain ⟨one,make,join⟩ := (bind_eq_ok ..).mp call
  obtain ⟨x,eq,hr⟩ := spec_imp_exists (QueryTable.rep_of_outcome_spec wf rep)
  cases Result.ok_injective (eq.symm.trans make)
  exact ⟨one,make,retainRep word (repRoom_of_rep hr (cells.trans (by decide))) (outcomeBuilt make),
    join,joinWork word cells prev hr⟩

abbrev AddWork (h : eval.heap.Heap) (g : Gathered) (o : eval.outcome.Outcome) (y : Gathered) :=
  RepAddWork h g.rep o y.rep

theorem addWork (word : Usize.max = 2^64-1) {nodes h} {g : Gathered} {a o outcome rs y}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (prev : RepRep nodes h g.rep a) (rep : OutcomeRep nodes h o outcome)
    (call : Gathered.add g h rs o = ok y) : AddWork h g o y := by
  unfold Gathered.add at call
  obtain ⟨r,add,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨z,reads,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have same : z.rep = r := (addGrowth reads).1
  change RepAddWork h g.rep o z.rep
  rw [same]
  exact repAddWork word wf cells prev rep add

end Lemma.Machine.GlobalBytes
