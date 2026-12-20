module
public import Proofs.Plan.OccAnn
public import Proofs.CommonRust

/-! The parts of a node (`node_parts`) and its list-operator form (`body_op`): the ids of
`nodeParts`, and the parts of the expression that the node stands for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem extend_usize_spec (v : alloc.vec.Vec Usize) (s : Slice Usize)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneUsize v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := core.clone.CloneUsize.clone) (l := s.val)
    (fun x _ => clone_usize_ok x)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

theorem to_vec_usize_spec (s : Slice Usize) :
    alloc.slice.Slice.to_vec core.clone.CloneUsize s ⦃ r => r.val = s.val ⦄ := by
  have := alloc.slice.Slice.to_vec_spec core.clone.CloneUsize s (by
    intro x _; exact clone_usize_ok x)
  refine spec_mono this ?_
  intro r hr
  rw [hr]
  rfl

private theorem branch_index (bs : List ir.program.Branch) (i : Nat) :
    (bs.flatMap fun b => [b.condition.val,b.value.val])[i]? =
      bs[i / 2]?.map (fun b => if i % 2 = 0 then b.condition.val else b.value.val) := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    match i with
    | 0 => simp
    | 1 => simp
    | i + 2 =>
      rw [show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega]
      simpa only [List.flatMap_cons,List.cons_append,List.nil_append,List.getElem?_cons_succ]
        using ih i

open plan.occurrences

private theorem listed_part_spec (s : Slice Usize) (i : Usize) :
    listed_part s i = ok s.val[i.val]? := by
  unfold listed_part
  by_cases h : i.val < s.val.length
  · have get := List.getElem?_eq_getElem h
    simp only [show i < Slice.len s by simpa [Slice.len] using h,ite_true,
      slice_at i get,bind_ok,get]
  · simp [Slice.len,h]

private theorem branch_part_spec (d : Usize) (bs : Slice ir.program.Branch) (i : Usize) :
    ∃ r, branch_part d bs i = ok r ∧ r.map (·.val) =
      (d.val :: bs.val.flatMap fun b => [b.condition.val,b.value.val])[i.val]? := by
  unfold branch_part
  by_cases zero : i = 0#usize
  · exact ⟨some d,by simp [zero],by simp [zero]⟩
  have pos : 0 < i.val := by scalar_tac
  have expand : ∀ l : List Nat, (d.val :: l)[i.val]? = l[i.val - 1]? := by
    intro l
    conv => lhs; rw [show i.val = i.val - 1 + 1 by omega]
    rfl
  rw [expand,branch_index]
  suffices branch_part d bs i ⦃ r => r.map (·.val) =
      bs.val[(i.val - 1) / 2]?.map (fun b =>
        if (i.val - 1) % 2 = 0 then b.condition.val else b.value.val) ⦄ by
    exact spec_imp_exists this
  unfold branch_part
  simp only [zero,ite_false]
  step as ⟨k,hk⟩
  step as ⟨j,hj⟩
  by_cases beyond : j ≥ Slice.len bs
  · have large : bs.val.length ≤ (i.val - 1) / 2 := by scalar_tac
    simp [beyond,List.getElem?_eq_none large]
  have lt : j.val < bs.val.length := by scalar_tac
  have get := List.getElem?_eq_getElem lt
  simp only [beyond,ite_false]
  step as ⟨r,hr⟩
  rw [hk] at hj
  rw [← hj,get]
  by_cases odd : r = 1#usize
  · have even : (i.val - 1) % 2 = 0 := by scalar_tac
    simp [odd,even,slice_at j get,bind_ok]
  have ne : (i.val - 1) % 2 ≠ 0 := by scalar_tac
  simp [odd,ne,slice_at j get,bind_ok]

private theorem pair_part_spec (a b i : Usize) :
    ∃ r, pair_part a b i = ok r ∧ r.map (·.val) = [a.val,b.val][i.val]? := by
  unfold pair_part
  match i.val with
  | 0 => exact ⟨_,rfl,rfl⟩
  | 1 => exact ⟨_,rfl,rfl⟩
  | _ + 2 => exact ⟨_,rfl,rfl⟩

theorem part_at_spec (n : ir.program.Node) (i : Usize) :
    ∃ r, part_at n i = ok r ∧ r.map (·.val) = (nodeParts n)[i.val]? := by
  cases n <;> simp only [part_at,nodeParts]
  all_goals try exact pair_part_spec _ _ _
  all_goals try exact ⟨none,rfl,by simp⟩
  case Prim | And | Or | Violate | List =>
    rw [listed_part_spec]
    refine ⟨_,rfl,?_⟩
    simp [ids,deref_val]
  case Choose d bs t =>
    simpa only [deref_val] using branch_part_spec d (alloc.vec.Vec.deref bs) i
  case Lookup t ks =>
    by_cases zero : i = 0#usize
    · exact ⟨some t,by simp [zero],by simp [zero]⟩
    have pos : 0 < i.val := by scalar_tac
    obtain ⟨k,sub,hk⟩ := spec_imp_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [zero,ite_false,sub,bind_ok,listed_part_spec]
    refine ⟨_,rfl,?_⟩
    conv => rhs; rw [show i.val = k.val + 1 by scalar_tac]
    simp [ids,deref_val]
  case Given l fallback =>
    cases fallback <;> by_cases zero : i = 0#usize
    all_goals simp [zero]
    have pos : 0 < i.val := by scalar_tac
    cases h : i.val <;> simp_all
  case Apply d label args =>
    by_cases lt : i.val < args.val.length
    · have item := List.getElem?_eq_getElem lt
      simp [show i < args.len by scalar_tac,alloc.vec.Vec.index_usize,bind_ok,item]
    simp [show ¬ i < args.len by scalar_tac,List.getElem?_eq_none (Nat.le_of_not_gt lt)]
  case Unit fs =>
    by_cases lt : i.val < fs.val.length
    · have item := List.getElem?_eq_getElem lt
      simp [show i < fs.len by scalar_tac,alloc.vec.Vec.index_usize,bind_ok,item]
    simp [show ¬ i < fs.len by scalar_tac,List.getElem?_eq_none (Nat.le_of_not_gt lt)]
  all_goals
    by_cases zero : i = 0#usize
    · simp [zero]
    have pos : 0 < i.val := by scalar_tac
    cases h : i.val with
    | zero => omega
    | succ k => simp [zero]

theorem node_parts_ids (n : ir.program.Node) (h : (nodeParts n).length ≤ Usize.max) :
    ∃ v, plan.occurrences.node_parts n = ok v ∧ ids v = nodeParts n := by
  apply spec_imp_exists
  unfold plan.occurrences.node_parts plan.occurrences.node_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize) => (nodeParts n).length - q.val.length)
    (inv := fun q => q.val.length ≤ (nodeParts n).length ∧
      ids q = (nodeParts n).take q.val.length)
  · intro q hq
    unfold plan.occurrences.node_parts_loop.body
    obtain ⟨opt,call,item⟩ := part_at_spec n q.len
    rw [alloc.vec.Vec.len_val] at item
    simp only [call,bind_ok]
    cases opt with
    | none =>
      have bound := List.getElem?_eq_none_iff.mp
        (show (nodeParts n)[q.val.length]? = none from item.symm)
      simp only [spec_ok]
      exact hq.2.trans (List.take_of_length_le bound)
    | some part =>
      change some part.val = (nodeParts n)[q.val.length]? at item
      have valid := (List.getElem?_eq_some_iff.mp item.symm).1
      step with alloc.vec.Vec.push_spec q part (by omega) as ⟨next,push⟩
      simp only [push,List.length_append,List.length_singleton]
      refine ⟨by omega,?_,by omega⟩
      unfold ids
      rw [push,List.map_append,List.take_add_one,← item]
      exact congrArg (· ++ [part.val]) hq.2
  · simp [ids,alloc.vec.Vec.new]

/-- A direct operand read agrees with the indexed node representation.
The caller supplies the path or loop position that makes it in bounds. -/
theorem operand_at {n : ir.program.Node} {xs : List Usize}
    (idsEq : xs.map (·.val) = nodeParts n) (i : Usize) {w : Usize} (get : xs[i.val]? = some w) :
    plan.occurrences.part n i = ok w := by
  obtain ⟨opt,call,item⟩ := part_at_spec n i
  rw [← idsEq,List.getElem?_map,get] at item
  cases opt with
  | none => contradiction
  | some a =>
    have eq : a = w := UScalar.eq_of_val_eq (Option.some.inj item)
    simp [plan.occurrences.part,call,bind_ok,eq]

theorem operand_read {n : ir.program.Node} {v : alloc.vec.Vec Usize}
    (idsEq : ids v = nodeParts n) (i : Usize) {w : Usize} (get : v.val[i.val]? = some w) :
    plan.occurrences.part n i = ok w := by
  exact operand_at (xs := v.val) idsEq i get

theorem operand_view (n : ir.program.Node) (h : (nodeParts n).length ≤ Usize.max) :
    ∃ v, plan.occurrences.part_len n = ok (alloc.vec.Vec.len v) ∧ ids v = nodeParts n := by
  obtain ⟨v, _, hids⟩ := node_parts_ids n h
  refine ⟨v, ?_, hids⟩
  have length : v.len.val = (nodeParts n).length := by
    rw [← hids,ids,List.length_map,alloc.vec.Vec.len_val]
  suffices plan.occurrences.part_len n ⦃ r => r = v.len ⦄ by
    obtain ⟨r,call,rfl⟩ := spec_imp_exists this
    exact call
  unfold plan.occurrences.part_len plan.occurrences.part_len_loop
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => (nodeParts n).length - i.val)
    (inv := fun i => i.val ≤ (nodeParts n).length)
  · intro i bound
    unfold plan.occurrences.part_len_loop.body
    obtain ⟨opt,call,item⟩ := part_at_spec n i
    simp only [call,bind_ok]
    cases opt with
    | none =>
      have endAt := List.getElem?_eq_none_iff.mp
        (show (nodeParts n)[i.val]? = none from item.symm)
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact UScalar.eq_of_val_eq (by omega)
    | some w =>
      change some w.val = (nodeParts n)[i.val]? at item
      have valid := (List.getElem?_eq_some_iff.mp item.symm).1
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      step as ⟨j,hj⟩
      exact ⟨by omega, by omega⟩
  · simp

end Lemma.Link
