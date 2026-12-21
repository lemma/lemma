module
public import Proofs.Plan.OccParts
public import Specification.Link.Heap

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Encode

/-- Only the final body of a list operator introduces a new frame. All other
operands are visited, with repetitions, in their original positions. -/
theorem outside_prefix (n : ir.program.Node) :
    ∃ tail, nodeParts n = partsOutside n ++ tail ∧ tail.length ≤ 1 := by
  cases n
  case Given label fallback => cases fallback <;> exact ⟨[],by simp [nodeParts,partsOutside]⟩
  case Map a b | Filter a b | «Sort» a b typ | Find a b | Any a b | All a b | Sum a b typ | Product a b =>
    exact ⟨[b.val],rfl,by simp⟩
  all_goals exact ⟨[],by simp [nodeParts,partsOutside]⟩

theorem outside_read {n : ir.program.Node} {v : alloc.vec.Vec Usize}
    (h : ids v = partsOutside n) (i : Usize) {w : Usize} (get : v.val[i.val]? = some w) :
    plan.occurrences.part n i = ok w := by
  obtain ⟨tail,parts,_⟩ := outside_prefix n
  obtain ⟨opt,call,item⟩ := part_at_spec n i
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [parts,← h,ids,List.getElem?_append_left (by simpa using lt),List.getElem?_map,get] at item
  cases opt with
  | none => contradiction
  | some a =>
    have eq : a = w := UScalar.eq_of_val_eq (Option.some.inj item)
    simp [plan.occurrences.part,call,bind_ok,eq]

/-- The view is a witness for reasoning about indices. The translated walk
only reads the length and individual operands. -/
theorem outside_view (n : ir.program.Node) (room : (partsOutside n).length < Usize.max) :
    ∃ v, eval.context.outside_len n = ok (alloc.vec.Vec.len v) ∧ ids v = partsOutside n := by
  obtain ⟨tail,parts,one⟩ := outside_prefix n
  obtain ⟨v,len,idsEq⟩ := operand_view n (by rw [parts,List.length_append]; omega)
  have casesOp :
      (plan.occurrences.body_op n = ok none ∧ nodeParts n = partsOutside n) ∨
      ∃ a b, plan.occurrences.body_op n = ok (some (a,b)) ∧ partsOutside n = [a.val] := by
    cases n
    case Given l opt => cases opt <;> exact .inl ⟨rfl,rfl⟩
    case Map a b | Filter a b | «Sort» a b typ | Find a b | Any a b | All a b | Sum a b typ | Product a b =>
      exact .inr ⟨a,b,rfl,rfl⟩
    all_goals exact .inl ⟨rfl,rfl⟩
  unfold eval.context.outside_len
  rcases casesOp with ⟨no,equal⟩ | ⟨a,b,yes,single⟩
  · exact ⟨v,by simp [no,core.option.Option.is_some,len],idsEq.trans equal⟩
  · obtain ⟨w,_,push⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) a (by simp; omega))
    have length : w.len = 1#usize := UScalar.eq_of_val_eq (by simp [push])
    exact ⟨w,by simp [yes,core.option.Option.is_some,length],by simp [ids,push,single]⟩

end Lemma.Link.Encode
