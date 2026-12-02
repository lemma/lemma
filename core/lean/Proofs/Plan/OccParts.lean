module
public import Proofs.Plan.OccAnn

/-! The parts of a node (`node_parts`) and its list-operator form (`body_op`): the ids of
`nodeParts`, and the parts of the expression that the node stands for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem argument_parts_loop_spec (args : Slice ir.program.Argument) (out : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ args.val.length)
    (hlen : out.val.length + (args.val.length - i.val) ≤ Usize.max) :
    plan.occurrences.argument_parts_loop args out i ⦃ r =>
      r.val = out.val ++ (args.val.drop i.val).map (·.expr) ⦄ := by
  unfold plan.occurrences.argument_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      q.1.val.length + (args.val.length - q.2.val) ≤ Usize.max ∧
      out.val ++ (args.val.drop i.val).map (·.expr) =
        q.1.val ++ (args.val.drop q.2.val).map (·.expr))
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.occurrences.argument_parts_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < args.val.length := by simpa [Slice.len] using hc
      step as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hj', hx]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · rename_i hc
      simp only [spec_ok]
      have h1 : args.val.length ≤ j.val := by simpa [Slice.len] using hc
      rw [he, List.drop_of_length_le h1]
      simp
  · exact ⟨hi, hlen, rfl⟩

theorem clone_usize_ok (x : Usize) : core.clone.CloneUsize.clone x = ok x := by
  simp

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

theorem factor_parts_loop_spec (args : Slice ir.program.Factor) (out : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ args.val.length)
    (hlen : out.val.length + (args.val.length - i.val) ≤ Usize.max) :
    plan.occurrences.factor_parts_loop args out i ⦃ r =>
      r.val = out.val ++ (args.val.drop i.val).map (·.instance) ⦄ := by
  unfold plan.occurrences.factor_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      q.1.val.length + (args.val.length - q.2.val) ≤ Usize.max ∧
      out.val ++ (args.val.drop i.val).map (·.instance) =
        q.1.val ++ (args.val.drop q.2.val).map (·.instance))
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.occurrences.factor_parts_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < args.val.length := by simpa [Slice.len] using hc
      step as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hj', hx]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · rename_i hc
      simp only [spec_ok]
      have h1 : args.val.length ≤ j.val := by simpa [Slice.len] using hc
      rw [he, List.drop_of_length_le h1]
      simp
  · exact ⟨hi, hlen, rfl⟩

theorem lookup_parts_loop_spec (args : Slice Usize) (out : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ args.val.length)
    (hlen : out.val.length + (args.val.length - i.val) ≤ Usize.max) :
    plan.occurrences.lookup_parts_loop args out i ⦃ r =>
      r.val = out.val ++ args.val.drop i.val ⦄ := by
  unfold plan.occurrences.lookup_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      q.1.val.length + (args.val.length - q.2.val) ≤ Usize.max ∧
      out.val ++ args.val.drop i.val =
        q.1.val ++ args.val.drop q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.occurrences.lookup_parts_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < args.val.length := by simpa [Slice.len] using hc
      step as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hj', hx]
      simp only [List.append_assoc, List.singleton_append]
    · rename_i hc
      simp only [spec_ok]
      have h1 : args.val.length ≤ j.val := by simpa [Slice.len] using hc
      rw [he, List.drop_of_length_le h1]
      simp
  · exact ⟨hi, hlen, rfl⟩

theorem choose_parts_loop_spec (args : Slice ir.program.Branch) (out : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ args.val.length)
    (hlen : out.val.length + 2 * (args.val.length - i.val) ≤ Usize.max) :
    plan.occurrences.choose_parts_loop args out i ⦃ r =>
      r.val = out.val ++ (args.val.drop i.val).flatMap fun b => [b.condition, b.value] ⦄ := by
  unfold plan.occurrences.choose_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      q.1.val.length + 2 * (args.val.length - q.2.val) ≤ Usize.max ∧
      out.val ++ (args.val.drop i.val).flatMap (fun b => [b.condition, b.value]) =
        q.1.val ++ (args.val.drop q.2.val).flatMap fun b => [b.condition, b.value])
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.occurrences.choose_parts_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < args.val.length := by simpa [Slice.len] using hc
      step as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      have h2 : o1.val.length < Usize.max := by rw [ho1, List.length_append]; scalar_tac
      step as ⟨o2, ho2⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [he, ho2, ho1, hj1, List.drop_eq_getElem_cons hj', hx]
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    · rename_i hc
      simp only [spec_ok]
      have h1 : args.val.length ≤ j.val := by simpa [Slice.len] using hc
      rw [he, List.drop_of_length_le h1]
      simp
  · exact ⟨hi, hlen, rfl⟩

theorem spec_ex {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases hx : x <;> simp_all

theorem one_spec (a : Usize) : ∃ v, plan.occurrences.one a = ok v ∧ v.val = [a] := by
  have h := extend_usize_spec (alloc.vec.Vec.new Usize) (Array.make 1#usize [a] (by simp)).to_slice
    (by simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := spec_ex h
  refine ⟨v, ?_, ?_⟩
  · unfold plan.occurrences.one
    simpa [lift] using hv
  · simpa using hp

theorem two_spec (a b : Usize) : ∃ v, plan.occurrences.two a b = ok v ∧ v.val = [a, b] := by
  have h := extend_usize_spec (alloc.vec.Vec.new Usize)
    (Array.make 2#usize [a, b] (by simp)).to_slice (by simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := spec_ex h
  refine ⟨v, ?_, ?_⟩
  · unfold plan.occurrences.two
    simpa [lift] using hv
  · simpa using hp

theorem argument_parts_spec (args : Slice ir.program.Argument) :
    ∃ v, plan.occurrences.argument_parts args = ok v ∧ ids v = args.val.map (·.expr.val) := by
  have h := argument_parts_loop_spec args (alloc.vec.Vec.new Usize) 0#usize (by simp)
    (by simp)
  obtain ⟨v, hv, hp⟩ := spec_ex h
  refine ⟨v, hv, ?_⟩
  simp [ids, hp]

theorem factor_parts_spec (fs : Slice ir.program.Factor) :
    ∃ v, plan.occurrences.factor_parts fs = ok v ∧ ids v = fs.val.map (·.instance.val) := by
  have h := factor_parts_loop_spec fs (alloc.vec.Vec.new Usize) 0#usize (by simp)
    (by simp)
  obtain ⟨v, hv, hp⟩ := spec_ex h
  refine ⟨v, hv, ?_⟩
  simp [ids, hp]

theorem lookup_parts_spec (t : Usize) (ks : Slice Usize) (hk : ks.val.length + 1 ≤ Usize.max) :
    ∃ v, plan.occurrences.lookup_parts t ks = ok v ∧ ids v = t.val :: ks.val.map (·.val) := by
  obtain ⟨o, ho, hov⟩ := one_spec t
  have h := lookup_parts_loop_spec ks o 0#usize (by simp) (by
    rw [hov]; simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := spec_ex h
  refine ⟨v, ?_, ?_⟩
  · unfold plan.occurrences.lookup_parts
    rw [ho]
    simpa using hv
  · simp [ids, hp, hov]

theorem choose_parts_spec (d : Usize) (bs : Slice ir.program.Branch)
    (hb : 2 * bs.val.length + 1 ≤ Usize.max) :
    ∃ v, plan.occurrences.choose_parts d bs = ok v ∧
      ids v = d.val :: bs.val.flatMap fun b => [b.condition.val, b.value.val] := by
  obtain ⟨o, ho, hov⟩ := one_spec d
  have h := choose_parts_loop_spec bs o 0#usize (by simp) (by
    rw [hov]; simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := spec_ex h
  refine ⟨v, ?_, ?_⟩
  · unfold plan.occurrences.choose_parts
    rw [ho]
    simpa using hv
  · simp [ids, hp, hov, List.map_flatMap]

theorem to_vec_ids (es : alloc.vec.Vec Usize) :
    ∃ v, alloc.slice.Slice.to_vec core.clone.CloneUsize (alloc.vec.Vec.deref es) = ok v ∧
      ids v = ids es := by
  obtain ⟨v, hv, hp⟩ := spec_ex (to_vec_usize_spec (alloc.vec.Vec.deref es))
  refine ⟨v, hv, ?_⟩
  simp [ids, hp, alloc.vec.Vec.deref]

theorem node_parts_ids (n : ir.program.Node) (h : (nodeParts n).length ≤ Usize.max) :
    ∃ v, plan.occurrences.node_parts n = ok v ∧ ids v = nodeParts n := by
  cases n with
  | Given l fb =>
    cases fb with
    | none => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
    | some f =>
      obtain ⟨v, hv, hp⟩ := one_spec f
      exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Project e l s t =>
    obtain ⟨v, hv, hp⟩ := one_spec e
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Apply d n args =>
    obtain ⟨v, hv, hp⟩ := argument_parts_spec (alloc.vec.Vec.deref args)
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts, alloc.vec.Vec.deref]⟩
  | Unit fs =>
    obtain ⟨v, hv, hp⟩ := factor_parts_spec (alloc.vec.Vec.deref fs)
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts, alloc.vec.Vec.deref]⟩
  | Prim o es =>
    obtain ⟨v, hv, hp⟩ := to_vec_ids es
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts]⟩
  | Violate g es t =>
    obtain ⟨v, hv, hp⟩ := to_vec_ids es
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts]⟩
  | And es =>
    obtain ⟨v, hv, hp⟩ := to_vec_ids es
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts]⟩
  | Or es =>
    obtain ⟨v, hv, hp⟩ := to_vec_ids es
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts]⟩
  | List es t =>
    obtain ⟨v, hv, hp⟩ := to_vec_ids es
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts]⟩
  | Choose d bs t =>
    have hb : 2 * (alloc.vec.Vec.deref bs).val.length + 1 ≤ Usize.max := by
      simp [nodeParts] at h
      simp [alloc.vec.Vec.deref]
      omega
    obtain ⟨v, hv, hp⟩ := choose_parts_spec d (alloc.vec.Vec.deref bs) hb
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts, alloc.vec.Vec.deref]⟩
  | Lookup t ks =>
    have hk : (alloc.vec.Vec.deref ks).val.length + 1 ≤ Usize.max := by
      simp [nodeParts, ids] at h
      simp [alloc.vec.Vec.deref]
      omega
    obtain ⟨v, hv, hp⟩ := lookup_parts_spec t (alloc.vec.Vec.deref ks) hk
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by rw [hp]; simp [nodeParts, ids, alloc.vec.Vec.deref]⟩
  | Range a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Member a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Append a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Map a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Filter a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | «Sort» a b d =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Find a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Any a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | All a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Sum a b t =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Product a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Top a b =>
    obtain ⟨v, hv, hp⟩ := two_spec a b
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Lower a =>
    obtain ⟨v, hv, hp⟩ := one_spec a
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Upper a =>
    obtain ⟨v, hv, hp⟩ := one_spec a
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | First a =>
    obtain ⟨v, hv, hp⟩ := one_spec a
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Last a =>
    obtain ⟨v, hv, hp⟩ := one_spec a
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Unique a =>
    obtain ⟨v, hv, hp⟩ := one_spec a
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Index a =>
    obtain ⟨v, hv, hp⟩ := one_spec a
    exact ⟨v, by simpa [plan.occurrences.node_parts] using hv, by simp [ids, nodeParts, hp]⟩
  | Boolean _ => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
  | Number _ => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
  | Text _ => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
  | SelfInstance => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
  | Name _ => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
  | Binder _ => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩
  | SizeOf _ _ => exact ⟨alloc.vec.Vec.new Usize, by simp [plan.occurrences.node_parts], by simp [ids, nodeParts]⟩

end Lemma.Link
