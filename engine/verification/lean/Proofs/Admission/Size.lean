module
public import Proofs.Admission.Annotations
public import Proofs.ExecutionSuffix
public import Proofs.Common
public import Proofs.Plan.OccParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.Admission

theorem add_child_spec (sizes : Slice U64) (count : U64) (child : Usize) :
    plan.admission.add_child sizes count child ⦃ r =>
      match sizes.val[child.val]? with
      | none => r = none
      | some n => ∃ k, r = some k ∧ k.val = min (count.val + n.val) (2^64-1) ⦄ := by
  unfold plan.admission.add_child
  by_cases large : child ≥ Slice.len sizes
  · have h : sizes.val.length ≤ child.val := by scalar_tac
    simp [large, List.getElem?_eq_none h]
  · have h : child.val < sizes.val.length := by scalar_tac
    have get := List.getElem?_eq_getElem h
    simp only [large, ite_false, typ_slice_index _ _ _ get, bind_ok, get]
    have limit : core.num.U64.MAX.val = 2^64 - 1 := by decide
    step as ⟨left, hl⟩
    by_cases greater : sizes.val[child.val] > left
    · have : left.val < sizes.val[child.val].val := greater
      simp only [greater, ite_true, spec_ok]
      refine ⟨_, rfl, ?_⟩
      have top : U64.rMax = 2^64 - 1 := by decide
      rw [min_def]; split <;> omega
    · have : sizes.val[child.val].val ≤ left.val := le_of_not_gt greater
      simp only [greater, ite_false]
      step as ⟨k, hk⟩
      refine ⟨_, rfl, ?_⟩
      have top : U64.rMax = 2^64 - 1 := by decide
      rw [min_def]; split <;> omega

private theorem expanded_snoc {sizes : List U64} {xs : List Nat} {n i : Nat} {x : U64}
    (h : expandedSize sizes xs = some n) (get : sizes[i]? = some x) :
    expandedSize sizes (xs ++ [i]) = some (min (n + x.val) (2^64-1)) := by
  unfold expandedSize at *
  cases sel : xs.mapM (fun j => sizes[j]?) with
  | none => simp [sel] at h
  | some vs =>
    simp [sel] at h
    simp [List.mapM_append, sel, get]
    omega

theorem annotation_size_spec (sizes : Slice U64) (node : ir.annotations.AnnNode) :
    plan.admission.annotation_size sizes node ⦃ r => ∀ n, r = some n →
      node.parts.val.length < nameLimit ∧
      expandedSize sizes.val (ids node.parts) = some n.val ⦄ := by
  unfold plan.admission.annotation_size
  simp only [Execution.input_named, bind_ok]
  let parts := node.parts
  have plen : (alloc.vec.Vec.len parts).val = parts.val.length := by simp
  have scan : plan.admission.annotation_size_loop sizes parts 0#usize 1#u64
      (decide ((alloc.vec.Vec.len parts).val < nameLimit)) ⦃ r => r.2 = true →
        parts.val.length < nameLimit ∧ expandedSize sizes.val (ids parts) = some r.1.val ⦄ := by
    unfold plan.admission.annotation_size_loop
    apply loop.spec_decr_nat
      (measure := fun q : Usize × U64 × Bool => parts.val.length - q.1.val)
      (inv := fun q => q.2.2 = true → parts.val.length < nameLimit ∧
        expandedSize sizes.val ((ids parts).take q.1.val) = some q.2.1.val)
    · rintro ⟨i, count, valid⟩ prev
      dsimp only at prev ⊢
      unfold plan.admission.annotation_size_loop.body
      cases valid with
      | false => simp
      | true =>
        obtain ⟨bound, acc⟩ := prev rfl
        by_cases more : i < alloc.vec.Vec.len parts
        · have hi : i.val < parts.val.length := by scalar_tac
          have get := List.getElem?_eq_getElem hi
          simp only [more, ite_true, Lemma.Machine.scan_vec_index_ok _ _ _ get, bind_ok]
          step with add_child_spec as ⟨r, hr⟩
          cases child : sizes.val[parts.val[i.val].val]? with
          | none =>
            rw [child] at hr
            simp only [hr, bind_ok]
            step as ⟨j,hj⟩
            exact ⟨by simp, by omega⟩
          | some x =>
            rw [child] at hr
            obtain ⟨k, rfl, hk⟩ := hr
            simp only [bind_ok]
            step as ⟨j,hj⟩
            refine ⟨fun _ => ⟨bound, ?_⟩, by omega⟩
            rw [hj, List.take_add_one, ids, List.getElem?_map, get, hk]
            exact expanded_snoc acc child
        · have stop : (ids parts).length ≤ i.val := by rw [ids, List.length_map]; scalar_tac
          rw [List.take_of_length_le stop] at acc
          simp [more, bound, acc]
    · simp [plen, expandedSize]
  step with scan as ⟨v,valid,hr⟩
  cases valid <;> simp_all [parts]

/-- A successful scan validates all child references and counts each use. -/
theorem expanded_sound {sizes : List U64} {xs : List Nat} {n : Nat}
    (h : expandedSize sizes xs = some n) :
    (∀ i ∈ xs, i < sizes.length) ∧
    ∀ (ps : List Ann), List.Forall₂ (fun i (p : Ann) =>
      ∃ k, sizes[i]? = some k ∧ k.val = min p.size (2^64-1)) xs ps →
      n = min (1 + (ps.map Ann.size).sum) (2^64-1) := by
  unfold expandedSize at h
  cases sel : xs.mapM (fun j => sizes[j]?) with
  | none => simp [sel] at h
  | some vs =>
    simp [sel] at h
    subst n
    rw [List.mapM_eq_some_iff_forall₂] at sel
    constructor
    · induction sel with
      | nil => simp
      | cons get _ ih =>
        rw [List.forall_mem_cons]
        exact ⟨List.getElem?_eq_some_iff.mp get |>.choose, ih⟩
    · intro ps rep
      suffices min (vs.map (·.val)).sum (2^64-1) = min (ps.map Ann.size).sum (2^64-1) by omega
      induction rep generalizing vs with
      | nil => cases sel; rfl
      | cons pair _ ih =>
        cases sel with
        | cons get tail =>
          obtain ⟨k, hk, bound⟩ := pair
          rw [hk] at get
          cases get
          have := ih _ tail
          simp only [List.map_cons, List.sum_cons]
          omega

def Prefix (nodes : List ir.annotations.AnnNode) (sizes : List U64) : Prop :=
  ∀ i, i < sizes.length → ∀ node, nodes[i]? = some node →
    node.parts.val.length < nameLimit ∧ (∀ j ∈ ids node.parts, j < i) ∧
    ∀ a, AnnTreeRep nodes i a → ∃ k, sizes[i]? = some k ∧ k.val = min a.size (2^64-1)

private theorem extend {nodes : List ir.annotations.AnnNode} {sizes : List U64}
    (prev : Prefix nodes sizes) {node : ir.annotations.AnnNode}
    (get : nodes[sizes.length]? = some node) {n : U64}
    (bound : node.parts.val.length < nameLimit)
    (value : expandedSize sizes (ids node.parts) = some n.val) :
    Prefix nodes (sizes ++ [n]) := by
  intro i hi x hx
  simp only [List.length_append, List.length_singleton] at hi
  by_cases old : i < sizes.length
  · rw [List.getElem?_append_left old]
    exact prev i old x hx
  have eq : i = sizes.length := by omega
  subst i
  rw [get] at hx
  cases hx
  obtain ⟨earlier, sum⟩ := expanded_sound value
  refine ⟨bound, earlier, ?_⟩
  intro a rep
  cases rep with
  | node hn hr hl hp =>
    rw [get] at hn
    cases hn
    refine ⟨n, by simp, ?_⟩
    rw [Lemma.Ir.Typing.Ann.size_node]
    apply sum
    clear sum
    generalize ids node.parts = js at hp earlier
    induction hp with
    | nil => exact .nil
    | @cons j p js ps h _ ih =>
      have lt := earlier j (by simp)
      have inBounds : j < nodes.length := lt.trans (List.getElem?_eq_some_iff.mp get).choose
      exact .cons ((prev j lt _ (List.getElem?_eq_getElem inBounds)).2.2 p h)
        (ih fun i hi => earlier i (by simp [hi]))

theorem annotation_table (nodes : alloc.vec.Vec ir.annotations.AnnNode)
    (sizes : alloc.vec.Vec U64) (empty : sizes.val = []) :
    plan.admission.evidence.evidence_loop0 nodes sizes 0#usize true ⦃ r =>
      r.2 = true → r.1.val.length = nodes.val.length ∧ Prefix nodes.val r.1.val ⦄ := by
  unfold plan.admission.evidence.evidence_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec U64 × Usize × Bool => nodes.val.length - q.2.1.val)
    (inv := fun q => q.2.2 = true → q.1.val.length = q.2.1.val ∧
      q.2.1.val ≤ nodes.val.length ∧ Prefix nodes.val q.1.val)
  · rintro ⟨prev, i, valid⟩ ih
    dsimp only at ih ⊢
    unfold plan.admission.evidence.evidence_loop0.body
    have length : (alloc.vec.Vec.len nodes).val = nodes.val.length := by simp
    cases valid with
    | false => simp
    | true =>
      obtain ⟨len, bound, inv⟩ := ih rfl
      by_cases more : i < alloc.vec.Vec.len nodes
      · have hi : i.val < nodes.val.length := by scalar_tac
        have get := List.getElem?_eq_getElem hi
        simp only [more, ite_true, Lemma.Machine.scan_vec_index_ok _ _ _ get, bind_ok]
        step with annotation_size_spec as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [bind_ok]
          step as ⟨j,hj⟩
          exact ⟨by simp, by omega⟩
        | some n =>
          obtain ⟨limit, value⟩ := ho n rfl
          rw [deref_val] at value
          step with alloc.vec.Vec.push_spec prev n (by scalar_tac) as ⟨next,hn⟩
          step as ⟨j,hj⟩
          rw [hn, List.length_append, List.length_singleton]
          exact ⟨fun _ => ⟨by omega, by omega, extend inv (by rw [len]; exact get) limit value⟩,
            by omega⟩
      · simp only [more, ite_true, ite_false, spec_ok]
        exact fun _ => ⟨by scalar_tac, inv⟩
  · simp [empty, Prefix]

theorem expression_size_spec (sizes : Slice U64) (node : ir.program.Node)
    (room : (nodeParts node).length ≤ Usize.max) :
    plan.admission.expression_size sizes node ⦃ r => ∀ n, r = some n →
      expandedSize sizes.val (nodeParts node) = some n.val ⦄ := by
  obtain ⟨first, start, init⟩ := part_at_spec node 0#usize
  unfold plan.admission.expression_size
  rw [start, bind_ok]
  have scan : plan.admission.expression_size_loop sizes node 0#usize 1#u64 first true ⦃ r =>
      r.2 = true → expandedSize sizes.val (nodeParts node) = some r.1.val ⦄ := by
    unfold plan.admission.expression_size_loop
    apply loop.spec_decr_nat
      (measure := fun q : Usize × U64 × Option Usize × Bool => (nodeParts node).length - q.1.val)
      (inv := fun q => q.2.2.2 = true →
        q.2.2.1.map (·.val) = (nodeParts node)[q.1.val]? ∧
        expandedSize sizes.val ((nodeParts node).take q.1.val) = some q.2.1.val)
    · rintro ⟨i, count, child, valid⟩ prev
      dsimp only at prev ⊢
      unfold plan.admission.expression_size_loop.body
      cases valid with
      | false => simp
      | true =>
        obtain ⟨get, acc⟩ := prev rfl
        cases child with
        | none =>
          have stop := List.getElem?_eq_none_iff.mp get.symm
          rw [List.take_of_length_le stop] at acc
          simp [core.option.Option.is_some, acc]
        | some id =>
          have hi : i.val < (nodeParts node).length :=
            (List.getElem?_eq_some_iff.mp get.symm).choose
          simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
          step with add_child_spec as ⟨r, hr⟩
          cases atId : sizes.val[id.val]? with
          | none =>
            rw [atId] at hr
            simp only [hr, bind_ok]
            step as ⟨j,hj⟩
            obtain ⟨next, call, _⟩ := part_at_spec node j
            simp only [call, bind_ok, spec_ok]
            exact ⟨by simp, by omega⟩
          | some x =>
            rw [atId] at hr
            obtain ⟨k, rfl, hk⟩ := hr
            simp only [bind_ok]
            step as ⟨j,hj⟩
            obtain ⟨next, call, hnext⟩ := part_at_spec node j
            simp only [call, bind_ok, spec_ok]
            refine ⟨fun _ => ⟨hnext, ?_⟩, by omega⟩
            rw [hj, List.take_add_one, ← get, hk]
            exact expanded_snoc acc atId
    · exact fun _ => ⟨init, by simp [expandedSize]⟩
  step with scan as ⟨v,valid,hr⟩
  cases valid <;> simp_all

/-- Assemble the planner input from the checked expression index and the
evidence scan. Unused annotation nodes need no expansion bound. -/
theorem structural_of_scan (source checked : PlanData)
    (ann : checked.annotations = source.annotations)
    (prog : checked.program = {source.program with exprs := checked.program.exprs})
    (nodes : checked.program.exprs.nodes = source.program.exprs.nodes)
    (P : Program) (rep : ProgramRep checked.program P) (wf : WfProgram checked.program)
    (representable : P.Representable) (spots : AnnAtSpots checked.annotations P)
    (members : ∀ m ∈ checked.annotations.members.val, m.root.val < checked.annotations.nodes.val.length)
    (units : ∀ s ∈ checked.annotations.sizes.val, s.root.val < checked.annotations.nodes.val.length)
    (sizes : List U64) (len : sizes.length = checked.annotations.nodes.val.length)
    (scan : Prefix checked.annotations.nodes.val sizes)
    (total : ∀ A, AnnRep checked.annotations P A → Annotations.spotNodes P A < nameLimit) :
    StructuralAdmission source checked := by
  have entry (i : Nat) (n : ir.annotations.AnnNode)
      (get : checked.annotations.nodes.val[i]? = some n) :=
    scan i (by rw [len]; exact (List.getElem?_eq_some_iff.mp get).choose) n get
  have wa : WfAnnotations checked.annotations :=
    ⟨fun i n get => (entry i n get).2.1, members, units⟩
  obtain ⟨A, ha, names, onSpots⟩ := annotations_exist wa spots (by
    intro n hn
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp hn
    exact (entry i n get).1)
  exact ⟨ann, prog, nodes, P, A, ⟨rep, wf, ha, wa, spots⟩, representable,
    names, total A ha, onSpots⟩

end Lemma.Link.Admission
