module
public import Proofs.Plan.AnnotationRoots
public import Proofs.Plan.RoomCount
public import Proofs.Plan.OccRep
public import Proofs.Common
public import Proofs.Machine.History

/-! Annotation nodes refer to earlier nodes. The room check stores the exact
size of each tree until it reaches the first size that cannot fit. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.PlanRoom

def TreeSizes (nodes : List ir.annotations.AnnNode) (sizes : List Usize) : Prop :=
  ∀ i, i < sizes.length → ∀ a, AnnTreeRep nodes i a →
    ∃ k, sizes[i]? = some k ∧ k.val = min a.size (stepRoom + 1)

theorem tree_size_spec {nodes : List ir.annotations.AnnNode} (sizes parts : Slice Usize)
    (prev : TreeSizes nodes sizes.val)
    (earlier : ∀ j ∈ parts.val.map (·.val), j < sizes.val.length) :
    plan.room.tree_size sizes parts ⦃ r => ∀ ps,
      List.Forall₂ (AnnTreeRep nodes) (parts.val.map (·.val)) ps →
      r.val = min (1 + (ps.map Ann.size).sum) (stepRoom + 1) ⦄ := by
  unfold plan.room.tree_size plan.room.tree_size_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => parts.val.length - q.2.val)
    (inv := fun q => ∀ ps, List.Forall₂ (AnnTreeRep nodes) (parts.val.map (·.val)) ps →
      q.1.val = min (1 + ((ps.take q.2.val).map Ann.size).sum) (stepRoom + 1))
  · rintro ⟨m, i⟩ before
    dsimp only at before ⊢
    unfold plan.room.tree_size_loop.body
    have plen : (Slice.len parts).val = parts.val.length := by simp
    have slen : (Slice.len sizes).val = sizes.val.length := by simp
    by_cases lt : i < Slice.len parts
    · have hlt : i.val < parts.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      let j := parts.val[i.val]
      have atj : (parts.val.map (·.val))[i.val]? = some j.val := by rw [List.getElem?_map, get]; rfl
      have valid := earlier _ (List.mem_of_getElem? atj)
      have good : ¬ j ≥ Slice.len sizes := by scalar_tac
      have getSize := List.getElem?_eq_getElem valid
      unfold j at good getSize
      have index := typ_slice_index sizes parts.val[i.val] _ getSize
      simp only [lt, ↓reduceIte, typ_slice_index _ i _ get, bind_ok, good,
        massert, not_false_eq_true, index]
      step with add_size_spec m sizes.val[j.val] as ⟨v, hv⟩
      step as ⟨k, hk⟩
      refine ⟨?_, by omega⟩
      intro ps rep
      obtain ⟨a, ha, hr⟩ := forall₂_getElem? rep atj
      obtain ⟨u, hu, bound⟩ := prev _ valid a hr
      rw [getSize] at hu
      obtain rfl := Option.some.inj hu
      rw [hv, before ps rep, hk, List.take_add_one, ha]
      simp only [Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      omega
    · simp only [lt, ↓reduceIte, spec_ok]
      intro ps rep
      have len := rep.length_eq
      rw [List.length_map] at len
      have stop : ps.length ≤ i.val := by scalar_tac
      simpa only [List.take_of_length_le stop] using before ps rep
  · intro ps rep
    simp

def SizeTrace (ns : Slice ir.annotations.AnnNode) (r : alloc.vec.Vec Usize) : Prop :=
  Lemma.Machine.History
    (fun q : alloc.vec.Vec Usize × Usize => plan.room.tree_sizes_loop.body ns q.1 q.2)
    (fun q _ => q.1.val.length = q.2.val ∧ q.2.val ≤ ns.val.length ∧ TreeSizes ns.val q.1.val)
    (alloc.vec.Vec.new Usize,0#usize) r

theorem tree_sizes_trace (ns : Slice ir.annotations.AnnNode)
    (wf : ∀ i node, ns.val[i]? = some node → ∀ j ∈ ids node.parts, j < i) :
    plan.room.tree_sizes ns (alloc.vec.Vec.new Usize) ⦃ r =>
      SizeTrace ns r ∧ r.val.length = ns.val.length ∧ TreeSizes ns.val r.val ⦄ := by
  unfold plan.room.tree_sizes plan.room.tree_sizes_loop SizeTrace
  apply QueryWorld.invariantHistory (measure := fun q : alloc.vec.Vec Usize × Usize => ns.val.length - q.2.val)
    (post := fun r : alloc.vec.Vec Usize => r.val.length = ns.val.length ∧ TreeSizes ns.val r.val)
    (inv := fun q => q.1.val.length = q.2.val ∧ q.2.val ≤ ns.val.length ∧ TreeSizes ns.val q.1.val)
  · rintro ⟨sizes, i⟩ ⟨len, bound, prev⟩
    dsimp only at len bound prev ⊢
    unfold plan.room.tree_sizes_loop.body
    have length : (Slice.len ns).val = ns.val.length := by simp
    by_cases lt : i < Slice.len ns
    · have hlt : i.val < ns.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      simp only [lt, ↓reduceIte, typ_slice_index _ i _ get, bind_ok]
      step with tree_size_spec (nodes := ns.val) (alloc.vec.Vec.deref sizes)
        (alloc.vec.Vec.deref ns.val[i.val].parts) (by rw [deref_val]; exact prev)
        (by rw [deref_val, deref_val, len]; exact wf _ _ get) as ⟨v, hv⟩
      step with alloc.vec.Vec.push_spec sizes v (by scalar_tac) as ⟨more, hm⟩
      step as ⟨k, hk⟩
      rw [hm, hk, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro j hj a rep
      rw [List.length_append, List.length_singleton] at hj
      by_cases old : j < sizes.val.length
      · rw [List.getElem?_append_left old]
        exact prev j old a rep
      have eq : j = i.val := by omega
      subst j
      cases rep with
      | node hn hr hl hp =>
        rw [get, Option.some.injEq] at hn
        subst_vars
        refine ⟨v, by rw [← len]; simp, ?_⟩
        rw [Lemma.Ir.Typing.Ann.size_node]
        rw [deref_val] at hv
        exact hv _ hp
    · simp only [lt, ↓reduceIte, spec_ok]
      exact ⟨by scalar_tac, prev⟩
  · simp [TreeSizes]

theorem tree_sizes_spec (ns : Slice ir.annotations.AnnNode)
    (wf : ∀ i node, ns.val[i]? = some node → ∀ j ∈ ids node.parts, j < i) :
    plan.room.tree_sizes ns (alloc.vec.Vec.new Usize) ⦃ r => r.val.length = ns.val.length ∧ TreeSizes ns.val r.val ⦄ := by
  exact spec_mono (tree_sizes_trace ns wf) fun _ result => result.2

theorem size_of_tree_spec {ra : ir.annotations.Annotations} {sizes : Slice Usize}
    (length : sizes.val.length = ra.nodes.val.length) (trees : TreeSizes ra.nodes.val sizes.val)
    {r : plan.AnnRef} {a : Ann} (rep : RawAnnRefRep ra r a) :
    plan.room.size_of_tree sizes r ⦃ k => k.val = min a.size (stepRoom + 1) ⦄ := by
  cases r with
  | Default =>
    change a = default at rep
    subst a
    simp [plan.room.size_of_tree, default, Lemma.Ir.Typing.Ann.size_node]
  | Node i =>
    have valid : i.val < sizes.val.length := by
      rw [length]
      change AnnTreeRep ra.nodes.val i.val a at rep
      cases rep with
      | node hn _ _ _ => exact (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨k, get, hk⟩ := trees _ valid a rep
    simpa only [plan.room.size_of_tree, typ_slice_index _ i _ get, spec_ok] using hk

end Lemma.Link.PlanRoom
