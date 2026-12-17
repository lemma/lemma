module
public import Proofs.Heap.NumericReuse
public import Proofs.Heap.NumericMeaning
public import Proofs.Heap.Parts
public import Proofs.Query.RoomCountS

/-! Storage charges for an execution-local graph. Each numeric heap cell pays
for at most one leaf, however many times that cell is read. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open TableSpec Ir.NumericGraph

variable {program : List ir.program.Node} {heap : eval.heap.Heap}
  {s : eval.numeric.Graph} {g : Graph} {vs : List ℝ}

def source : eval.numeric.Node → Option Nat
  | .Leaf id => some id.val
  | _ => none

def operations (s : eval.numeric.Graph) : Nat :=
  s.nodes.val.countP fun n => (source n).isNone

theorem Stores.leaves (h : Stores program heap s g vs) :
    (s.nodes.val.filterMap source).length ≤ heap.cells.val.length := by
  have unique : s.nodes.val.Nodup := by
    refine List.nodup_iff_getElem?_ne_getElem?.mpr ?_
    intro i j lt bound eq
    have pos := List.getElem?_eq_getElem bound
    exact lt.ne (unique_id h.index (eq.trans pos) pos)
  have distinct : (s.nodes.val.filterMap source).Nodup := by
    refine List.Nodup.filterMap ?_ unique
    intro a b i ha hb
    cases a <;> cases b <;> simp [source] at ha hb
    exact congrArg eval.numeric.Node.Leaf (UScalar.eq_of_val_eq (ha.trans hb.symm))
  rw [← @List.length_range heap.cells.val.length]
  apply distinct.length_le_of_subset
  intro i hi
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp hi
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨n,_,rep⟩ := h.atNode j a pos
  cases rep <;> simp [source] at eq
  subst i
  exact List.mem_range.mpr (ValueRep.lt (by assumption))

theorem Stores.count (h : Stores program heap s g vs) :
    g.length ≤ heap.cells.val.length + operations s := by
  have split (xs : List eval.numeric.Node) :
      xs.length = (xs.filterMap source).length + xs.countP (fun n => (source n).isNone) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.filterMap_cons,List.countP_cons]; cases source a <;> simp <;> omega
  rw [← h.size,split]
  exact Nat.add_le_add_right h.leaves _

theorem Stores.query_bytes (h : Stores program heap s g vs)
    {P : Ir.Program} {A : Ir.Annotations} {N cells start : Nat} {width : Bytes.AddressWidth}
    (admission : P.queryRoom A N cells start ≤ width.roomLimit)
    (used : heap.cells.val.length ≤ start + Ir.Room.Hq P A N cells)
    (ops : operations s ≤ start + Ir.Room.Hq P A N cells) :
    width.fits s.nodes.val.length 24 ∧
    width.fits s.index.entries.val.length keyEntryBytes ∧
    width.fits s.index.slots.val.length slotBytes := by
  apply h.bytes
  have cap := (RoomCount.queryRoom_terms_for P A N cells start).1.trans admission
  have bound := h.count
  simp only [Ir.Room.bCell,cellBytes] at cap ⊢
  omega

end Lemma.Link.NumericStorage
