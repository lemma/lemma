module
public import Proofs.Query.SearchRangeBody
public import Proofs.Plan.TypesWf2

/-! A fold stores its final accumulator on completion and its current one on
failure. Both have the dimension of the declared element type. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists

namespace Lemma.Link.QuerySearch

open HeapSpec

variable {h hv : eval.heap.Heap}

theorem outputRoom {P : Program} {A : Annotations} {N cells base : Nat}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (used : hv.cells.val.length ≤ base + Hq P A N cells) (small : CellsSmall hv) :
    CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit :=
  ⟨small, (Nat.mul_le_mul used (show idBytes ≤ bCell by decide)).trans (requestHeapCharge admit)⟩

theorem dimensionLength {P : Program} {v d} (rep : DimListRep v d)
    (wf : Meas.WF P (.dimension d)) (small : P.measures.length ≤ largest) :
    v.length ≤ largest := by
  have count := pairwise_lt_length_le (n := P.measures.length) rep.1 (by
    intro m mem
    have supp := (Tt_dim_support rep m).mpr (List.mem_map.mp mem)
    exact (List.getElem?_eq_some_iff.mp (wf.2 _ supp).1).choose)
  simpa using count.trans small

namespace RangeWrites

private theorem boundedWrite {acc made id} (work : Written h acc made id hv)
    (fit : ∀ m, made = some m → m.dimension.val.length ≤ largest) :
    RangeWrites h hv := by
  cases made with
  | none => obtain ⟨_, rfl⟩ := work; exact same _
  | some x =>
    obtain ⟨_, write⟩ := work
    cases e : x.sc <;> rw [e] at write
    case Bool | Text => exact intern write.1 trivial
    case Ratio =>
      obtain ⟨_, _, put⟩ := write
      exact intern put.1 trivial
    case Num =>
      obtain ⟨_, _, _, _, put⟩ := write
      split at put
      · exact intern put.1 trivial
      exact intern put.1 (by simpa [DraftRanges] using
        (Nat.mul_le_mul_right dimBytes (fit _ rfl)).trans (show largest * dimBytes ≤ AddressWidth.w32.roomLimit by decide))

theorem foldOfTrace {ctx f op acc vs o} (which : op = .Mul ∨ op = .Add)
    (trace : FoldExit ctx h f op acc vs o hv) : RangeWrites h hv := by
  obtain ⟨made,i,fit,visit,_,⟨_,_,write,_⟩ | fault⟩ := trace
  · exact boundedWrite write fit
  obtain ⟨_,_,_,_,pair,_,_,lt,write,read,make,len,_,result,path,act⟩ := fault
  refine (boundedWrite write fit).trans (causeRaiseWith path act ?_ (by simp [len]; decide))
  rintro x _ rfl _ _
  obtain ⟨v,get,apply⟩ := visit.2 lt
  cases Result.ok_injective (get.symm.trans read)
  cases made with
  | none =>
    obtain ⟨rfl,_⟩ := write
    obtain ⟨_,_,_,two,_,_,_,_,run,work⟩ := apply
    cases Result.ok_injective (two.symm.trans make)
    cases Result.ok_injective (run.symm.trans result)
    exact (foldFault which work).elim
  | some =>
    obtain ⟨_,_,_,_,run,work⟩ := apply
    cases Result.ok_injective (run.symm.trans result)
    exact (foldFault which work).elim

theorem sumZero {ty z T xs} (zero : ZeroPath h ty z hv) (rep : ElemRep ty T)
    (side : Lists.FoldSide .add T xs) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, put⟩ := zero
  cases ty with
  | Number => exact intern put.1 trivial
  | Measure m =>
    cases m with
    | Ratio => exact intern put.1 trivial
    | Dimension dim =>
      obtain ⟨P, small, rfl | ⟨meas, rfl, wf⟩⟩ := side.2.1.2
      · contradiction
      cases meas with
      | ratio => contradiction
      | dimension d =>
        have len := dimensionLength (v := dim.val) (d := d) rep wf small
        exact intern put.1 (by simpa [DraftRanges] using
          (Nat.mul_le_mul_right dimBytes len).trans (show largest * dimBytes ≤ AddressWidth.w32.roomLimit by decide))
  | _ => contradiction

theorem elementwiseOfTrace {ctx m p l e kind s}
    (work : ElementRawWork ctx h m p l e kind s hv) (ranges : HeapRanges h)
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  cases s with
  | Need q k => exact bodyNeed (work.1 q k rfl)
  | Done rs o =>
    obtain ⟨_, _, _, ⟨pass,_⟩ | build⟩ := work.2 rs o rfl
    · have eq := (list_operand_heap pass).1
      subst hv; exact same _
    obtain ⟨v,n,ts,ps,os,result,heap,read,_,_,_,_,_,arrays,_,_,_,srcs,exit⟩ := build
    cases result with
    | Violation u =>
      obtain ⟨_,rfl⟩ := exit
      exact strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
    | Values vs =>
      obtain ⟨_,_,output⟩ := exit
      have cap : ts.val.length * idBytes ≤ AddressWidth.w32.roomLimit := by
        rw [arrays.1]
        exact ranges.list ((list_operand_heap read).2 _ _ _ rfl)
      cases kind with
      | Filter =>
        obtain ⟨kept,id,_,filtered,put,_⟩ := output
        exact intern put.1 (by simpa [DraftRanges] using (Nat.mul_le_mul_right idBytes filtered.2).trans cap)
      | «Sort» desc =>
        obtain ⟨sorted,id,⟨_,_,_,n,_,_,size,_,_,push⟩,put,_⟩ := output
        have le : sorted.val.length ≤ ts.val.length := by
          rw [push.2.1, size]
          simp
        exact intern put.1 (by simpa [DraftRanges] using (Nat.mul_le_mul_right idBytes le).trans cap)
      | Sum ty =>
        obtain ⟨_, z, h1, zero, ⟨_,_,rep,side⟩, _, finish⟩ := output
        exact (sumZero zero rep side).trans (foldOfTrace (.inr rfl) finish)
      | Product =>
        obtain ⟨_, ⟨_,fail⟩ | ⟨i,rest,_,_,_,finish⟩⟩ := output
        · exact raise fail (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
        · exact foldOfTrace (.inl rfl) finish

end RangeWrites
end Lemma.Link.QuerySearch
