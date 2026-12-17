module
public import Proofs.Machine.BytesHeapVisit
public import Proofs.Steps.ReplayRuns

/-! Storage for the rational components of an exact operand, in insertion order. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

theorem StoreBytes.prefix {h last : Heap} (room : StoreBytes last) (ext : HeapExtends h last) :
    StoreBytes h :=
  ⟨VecFits.mono room.cells ext.cells.length_le le_rfl, arrayPrefix ext.ids room.ids,
   arrayPrefix ext.words room.words, arrayPrefix ext.dims room.dims,
   arrayPrefix ext.rows room.rows, arrayPrefix ext.args room.args,
   arrayPrefix ext.enclosings room.enclosings, VecFits.mono room.types ext.types.length_le le_rfl⟩

/-- Each component is interned before the dimension-bearing cell. The list records
both the scalar and the returned id, including hits on an earlier component. -/
inductive NumberWrites : Heap → List (math.rationals.Rational × Usize) → Heap → Prop
  | nil (h) : NumberWrites h [] h
  | cons {h q i u xs last d} (make : number_draft q = ok d)
      (put : DraftCall h (.Num d) i u) (rest : NumberWrites u xs last) :
      NumberWrites h ((q,i) :: xs) last

private theorem component {h q i u xs last} (call : eval.cells.value_num h q = ok (i,u))
    (rest : Replay.LightInv u → HeapExtends u last ∧ NumberWrites u xs last)
    (inv : Replay.LightInv h) (cap : u.cells.val.length < Usize.max) (room : StoreBytes last) :
    HeapExtends h last ∧ NumberWrites h ((q,i) :: xs) last := by
  unfold eval.cells.value_num at call
  obtain ⟨d,make,put⟩ := (bind_eq_ok ..).mp call
  have step := Replay.intern_ok_light inv put cap
  obtain ⟨ext,tail⟩ := rest (Replay.lightInv_of_internLight step)
  exact ⟨heapExtends_trans step.1 ext,.cons make (draftCall put (room.prefix ext)) tail⟩

def singleParts (x : math.quadratic.Quadratic) (id : eval.exact.StoredQuadratic) :=
  [(x.constant,id.constant), (x.coefficient,id.coefficient), (x.radicand,id.radicand)]

def pairParts (x : math.biquadratic.Biquadratic) (id : eval.exact.StoredPair) :=
  singleParts x.constant id.base ++ [(x.coefficient.constant,id.coefficient),
    (x.coefficient.coefficient,id.mixed), (x.radicand,id.radicand)]

private theorem numLength {h q i u} (call : eval.cells.value_num h q = ok (i,u)) :
    h.cells.val.length ≤ u.cells.val.length := by
  unfold eval.cells.value_num at call
  obtain ⟨_,_,put⟩ := (bind_eq_ok ..).mp call
  exact Replay.intern_ok_len put

theorem singleWrites {h x id u} (call : eval.exact.store h x = ok (id,u))
    (inv : Replay.LightInv h) (cap : u.cells.val.length < Usize.max) (room : StoreBytes u) :
    HeapExtends h u ∧ NumberWrites h (singleParts x id) u := by
  unfold eval.exact.store at call
  obtain ⟨⟨a,h1⟩,one,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨b,h2⟩,two,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨c,h3⟩,three,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have cap2 := (numLength three).trans_lt cap
  refine component one (fun inv1 => ?_) inv ((numLength two).trans_lt cap2) room
  refine component two (fun inv2 => ?_) inv1 cap2 room
  exact component three (fun _ => ⟨heapExtends_refl _,.nil _⟩) inv2 cap room

theorem NumberWrites.append {h m u xs ys} (left : NumberWrites h xs m)
    (right : NumberWrites m ys u) : NumberWrites h (xs ++ ys) u := by
  induction left with
  | nil => exact right
  | cons make put _ ih => exact .cons make put (ih right)

theorem pairWrites {h x id u} (call : eval.exact.store_pair h x = ok (id,u))
    (inv : Replay.LightInv h) (cap : u.cells.val.length < Usize.max) (room : StoreBytes u) :
    HeapExtends h u ∧ NumberWrites h (pairParts x id) u := by
  unfold eval.exact.store_pair at call
  obtain ⟨⟨base,h0⟩,first,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨a,h1⟩,one,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨b,h2⟩,two,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨c,h3⟩,three,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have cap2 := (numLength three).trans_lt cap
  have cap1 := (numLength two).trans_lt cap2
  have cap0 := (numLength one).trans_lt cap1
  have inv0 := ((Replay.runs_store (nodes := []) x.constant (fun _ => True) h _ first).2.2 inv cap0).1
  have tail : HeapExtends h0 u ∧ NumberWrites h0
      [(x.coefficient.constant,a),(x.coefficient.coefficient,b),(x.radicand,c)] u := by
    refine component one (fun inv1 => ?_) inv0 cap1 room
    refine component two (fun inv2 => ?_) inv1 cap2 room
    exact component three (fun _ => ⟨heapExtends_refl _,.nil _⟩) inv2 cap room
  obtain ⟨ext,front⟩ := singleWrites first inv cap0 (room.prefix tail.1)
  exact ⟨heapExtends_trans ext tail.1,front.append tail.2⟩

end Lemma.Machine.GlobalBytes
