module
public import Proofs.Admission.EndsNumbers
public import Proofs.Admission.Index
public import Proofs.Plan.SlotStorage
public import Specification.Link.Artifact

/-! The scan of the table of expressions returns for every table, or it stops at a request that the
machine does not pass. It names a node that the data format does not hold, or every node is one that
it holds and the sizes are the sizes of the trees, up to what 64 bits hold. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom Encode ControlFlow Lemma.Bytes

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-! ### Sizes of trees -/

theorem sizesOf_snoc (ps : List (List Nat)) (p : List Nat) :
    sizesOf (ps ++ [p]) = sizesOf ps ++ [1 + (p.map fun j => (sizesOf ps).getD j 0).sum] := by
  simp [sizesOf]

theorem sizesOf_length (ps : List (List Nat)) : (sizesOf ps).length = ps.length := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih => rw [sizesOf_snoc]; simp [ih]

/-- The words are the numbers up to what 64 bits hold. -/
def Capped (ss : List U64) (ns : List Nat) : Prop :=
  ss.map (·.val) = ns.map fun n => min n (2 ^ 64 - 1)

theorem Capped.length {ss : List U64} {ns : List Nat} (h : Capped ss ns) :
    ss.length = ns.length := by
  simpa using congrArg List.length h

theorem Capped.get {ss : List U64} {ns : List Nat} (h : Capped ss ns) {j : Nat} {x : U64}
    (get : ss[j]? = some x) : x.val = min (ns.getD j 0) (2 ^ 64 - 1) := by
  have same := congrArg (·[j]?) h
  simp only [List.getElem?_map,get,Option.map_some] at same
  cases found : ns[j]? with
  | none => simp [found] at same
  | some n =>
    rw [List.getD_eq_getElem?_getD,found]
    simpa [found] using same

theorem Capped.expanded {ss : List U64} {ns : List Nat} (h : Capped ss ns) {xs : List Nat}
    {n : Nat} (size : expandedSize ss xs = some n) :
    n = min (1 + (xs.map fun j => ns.getD j 0).sum) (2 ^ 64 - 1) := by
  unfold expandedSize at size
  cases sel : xs.mapM (fun j => ss[j]?) with
  | none => simp [sel] at size
  | some vs =>
    simp [sel] at size
    subst n
    rw [List.mapM_eq_some_iff_forall₂] at sel
    suffices min (vs.map (·.val)).sum (2 ^ 64 - 1) =
        min (xs.map fun j => ns.getD j 0).sum (2 ^ 64 - 1) by omega
    induction sel with
    | nil => rfl
    | cons get _ ih =>
      have one := h.get get
      simp only [List.map_cons,List.sum_cons]
      omega

theorem expanded_push {sizes : List U64} {xs : List Nat} {n i : Nat} {x : U64}
    (h : expandedSize sizes xs = some n) (get : sizes[i]? = some x) :
    expandedSize sizes (xs ++ [i]) = some (min (n + x.val) (2^64-1)) := by
  unfold expandedSize at *
  cases sel : xs.mapM (fun j => sizes[j]?) with
  | none => simp [sel] at h
  | some vs =>
    simp [sel] at h
    simp [List.mapM_append, sel, get]
    omega

/-- The size of a node, or a part of it that is no earlier node. -/
theorem expression_size_exact (sizes : Slice U64) (node : ir.program.Node)
    (room : (nodeParts node).length ≤ Usize.max) :
    plan.admission.expression_size sizes node ⦃ r => match r with
      | some n => expandedSize sizes.val (nodeParts node) = some n.val
      | none => ∃ j ∈ nodeParts node, sizes.val.length ≤ j ⦄ := by
  obtain ⟨first, start, init⟩ := part_at_spec node 0#usize
  unfold plan.admission.expression_size
  rw [start, bind_ok]
  have scan : plan.admission.expression_size_loop sizes node 0#usize 1#u64 first true ⦃ r =>
      if r.2 then expandedSize sizes.val (nodeParts node) = some r.1.val
      else ∃ j ∈ nodeParts node, sizes.val.length ≤ j ⦄ := by
    unfold plan.admission.expression_size_loop
    apply loop.spec_decr_nat
      (measure := fun q : Usize × U64 × Option Usize × Bool => (nodeParts node).length - q.1.val)
      (inv := fun q => if q.2.2.2 then
        q.2.2.1.map (·.val) = (nodeParts node)[q.1.val]? ∧
        expandedSize sizes.val ((nodeParts node).take q.1.val) = some q.2.1.val
        else ∃ j ∈ nodeParts node, sizes.val.length ≤ j)
    · rintro ⟨i, count, child, valid⟩ prev
      dsimp only at prev ⊢
      unfold plan.admission.expression_size_loop.body
      cases valid with
      | false => simpa using prev
      | true =>
        obtain ⟨get, acc⟩ := prev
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
            exact ⟨by simpa using ⟨id.val,List.mem_of_getElem? get.symm,
              List.getElem?_eq_none_iff.mp atId⟩, by omega⟩
          | some x =>
            rw [atId] at hr
            obtain ⟨k, rfl, hk⟩ := hr
            simp only [bind_ok]
            step as ⟨j,hj⟩
            obtain ⟨next, call, hnext⟩ := part_at_spec node j
            simp only [call, bind_ok, spec_ok]
            refine ⟨⟨hnext, ?_⟩, by omega⟩
            rw [hj, List.take_add_one, ← get, hk]
            exact expanded_push acc atId
    · exact ⟨init, by simp [expandedSize]⟩
  step with scan as ⟨v,valid,hr⟩
  cases valid <;> simpa using hr

/-! ### Nodes and their stored form -/

theorem parts_stored (n : ir.program.Node) : (storedNode n).parts = nodeParts n := by
  cases n <;> simp [storedNode,Stored.Node.parts,nodeParts,ids,List.flatMap_map]
  case Given l f => cases f <;> rfl

private theorem vec_ext {T : Type} {v w : alloc.vec.Vec T} (h : v.val = w.val) : v = w :=
  alloc.vec.Vec.eq_iff _ _ |>.mpr h

private theorem map_ext {T U : Type} {f : T → U} (inj : Function.Injective f)
    {v w : alloc.vec.Vec T} (h : v.val.map f = w.val.map f) : v = w :=
  vec_ext (List.map_injective_iff.mpr inj h)

theorem val_injective {t : UScalarTy} : Function.Injective fun x : UScalar t => x.val :=
  fun _ _ h => UScalar.eq_of_val_eq h

theorem ival_injective {t : IScalarTy} : Function.Injective fun x : IScalar t => x.val :=
  fun _ _ h => IScalar.eq_of_val_eq h

theorem ids_injective {v w : alloc.vec.Vec Usize} (h : ids v = ids w) : v = w :=
  map_ext val_injective h

theorem storedMeas_injective : Function.Injective storedMeas := by
  intro x y h
  cases x <;> cases y <;> simp only [storedMeas,reduceCtorEq,Stored.Meas.dimension.injEq] at h
  · rfl
  · congr 1
    refine map_ext ?_ h
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext (UScalar.eq_of_val_eq eq.1) (IScalar.eq_of_val_eq eq.2)

theorem storedPart_injective : Function.Injective storedPart := by
  intro x y h
  cases x <;> cases y <;> simp only [storedPart,reduceCtorEq,Stored.Part.measure.injEq] at h
  all_goals first | rfl | exact congrArg _ (storedMeas_injective h)

theorem storedKeyPart_injective : Function.Injective storedKeyPart := by
  intro x y h
  cases x <;> cases y <;> simp only [storedKeyPart,reduceCtorEq,Stored.KeyPart.plain.injEq,
    Stored.KeyPart.range.injEq] at h
  all_goals exact congrArg _ (storedPart_injective h)

theorem storedRange_injective : Function.Injective storedRange := by
  intro x y h
  cases x <;> cases y <;> simp only [storedRange,reduceCtorEq,Stored.RangeOf.measure.injEq] at h
  all_goals first | rfl | exact congrArg _ (storedMeas_injective h)

theorem storedElem_injective : Function.Injective storedElem := by
  intro x y h
  cases x <;> cases y <;> simp only [storedElem,reduceCtorEq,Stored.Elem.measure.injEq,
    Stored.Elem.range.injEq,Stored.Elem.inst.injEq,Stored.Elem.row.injEq] at h
  all_goals first
    | rfl
    | exact congrArg _ (storedMeas_injective h)
    | exact congrArg _ (storedRange_injective h)
    | exact congrArg _ (ids_injective h)
    | exact congrArg _ (UScalar.eq_of_val_eq h)

theorem storedTy_injective : Function.Injective storedTy := by
  intro x y h
  cases x <;> cases y <;> simp only [storedTy,reduceCtorEq,Stored.Ty.elem.injEq,
    Stored.Ty.list.injEq,Stored.Ty.keyed.injEq] at h
  · exact congrArg _ (storedElem_injective h)
  · exact congrArg _ (storedElem_injective h)
  · rw [ids_injective h.1,map_ext storedKeyPart_injective h.2]

theorem storedNumber_injective : Function.Injective storedNumber := by
  intro x y h
  cases x with
  | Small a =>
    cases y with
    | Large b => simp [storedNumber] at h
    | Small b =>
      simp only [storedNumber,Stored.Number.small.injEq] at h
      obtain ⟨n,d⟩ := a
      obtain ⟨n',d'⟩ := b
      rw [show n = n' from IScalar.eq_of_val_eq h.1,show d = d' from IScalar.eq_of_val_eq h.2]
  | Large a =>
    cases y with
    | Small b => simp [storedNumber] at h
    | Large b =>
      simp only [storedNumber,Stored.Number.large.injEq] at h
      obtain ⟨s,⟨n⟩,⟨d⟩⟩ := a
      obtain ⟨s',⟨n'⟩,⟨d'⟩⟩ := b
      obtain ⟨hs,hn,hd⟩ := h
      have hn := map_ext val_injective hn
      have hd := map_ext val_injective hd
      simp_all

theorem opIr_injective : Function.Injective opIr := by
  intro x y h
  cases x <;> cases y <;> first | rfl | (simp [opIr] at h)

theorem directionIr_injective : Function.Injective directionIr := by
  intro x y h
  cases x <;> cases y <;> first | rfl | (simp [directionIr] at h)

/-- Two nodes with one stored form are one node: the format has a duplicate exactly where the table
has one. -/
theorem storedNode_injective : Function.Injective storedNode := by
  intro x y h
  cases x <;> cases y <;> try (exfalso; simp only [storedNode,reduceCtorEq] at h; done)
  case Boolean.Boolean => simpa [storedNode] using h
  case Number.Number => exact congrArg _ (storedNumber_injective (by simpa [storedNode] using h))
  case Text.Text => exact congrArg _ (map_ext val_injective (by simpa [storedNode] using h))
  case Given.Given l f l' f' =>
    simp only [storedNode,Stored.Node.given.injEq] at h
    rw [show l = l' from UScalar.eq_of_val_eq h.1,Option.map_injective val_injective h.2]
  case Project.Project =>
    simp only [storedNode,Stored.Node.project.injEq] at h
    obtain ⟨a,b,c,d⟩ := h
    rw [UScalar.eq_of_val_eq a,UScalar.eq_of_val_eq b,ids_injective c,storedTy_injective d]
  case Apply.Apply =>
    simp only [storedNode,Stored.Node.apply.injEq] at h
    obtain ⟨a,b,c⟩ := h
    rw [UScalar.eq_of_val_eq a,UScalar.eq_of_val_eq b,map_ext (fun p q eq => by
      cases p; cases q
      simp only [Prod.mk.injEq] at eq
      rw [UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2]) c]
  case Unit.Unit =>
    simp only [storedNode,Stored.Node.unit.injEq] at h
    exact congrArg _ (map_ext (fun p q eq => by
      cases p; cases q
      simp only [Prod.mk.injEq] at eq
      obtain ⟨a,b,c,d⟩ := eq
      rw [UScalar.eq_of_val_eq a,UScalar.eq_of_val_eq b,UScalar.eq_of_val_eq c,
        IScalar.eq_of_val_eq d]) h)
  case Prim.Prim =>
    simp only [storedNode,Stored.Node.prim.injEq] at h
    rw [opIr_injective h.1,ids_injective h.2]
  case Choose.Choose =>
    simp only [storedNode,Stored.Node.choose.injEq] at h
    obtain ⟨a,b,c⟩ := h
    rw [UScalar.eq_of_val_eq a,storedTy_injective c,map_ext (fun p q eq => by
      cases p; cases q
      simp only [Prod.mk.injEq] at eq
      rw [UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2]) b]
  case Violate.Violate =>
    simp only [storedNode,Stored.Node.violate.injEq] at h
    obtain ⟨a,b,c⟩ := h
    rw [UScalar.eq_of_val_eq a,ids_injective b,storedTy_injective c]
  case List.List =>
    simp only [storedNode,Stored.Node.list.injEq] at h
    rw [ids_injective h.1,storedElem_injective h.2]
  case Sort.Sort =>
    simp only [storedNode,Stored.Node.sort.injEq] at h
    obtain ⟨a,b,c⟩ := h
    rw [UScalar.eq_of_val_eq a,UScalar.eq_of_val_eq b,directionIr_injective c]
  case Sum.Sum =>
    simp only [storedNode,Stored.Node.sum.injEq] at h
    obtain ⟨a,b,c⟩ := h
    rw [UScalar.eq_of_val_eq a,UScalar.eq_of_val_eq b,storedElem_injective c]
  case Lookup.Lookup =>
    simp only [storedNode,Stored.Node.lookup.injEq] at h
    rw [UScalar.eq_of_val_eq h.1,ids_injective h.2]
  case And.And => exact congrArg _ (ids_injective (by simpa [storedNode] using h))
  case Or.Or => exact congrArg _ (ids_injective (by simpa [storedNode] using h))
  case SelfInstance.SelfInstance => rfl
  all_goals
    simp only [storedNode,Stored.Node.«name».injEq,Stored.Node.binder.injEq,
      Stored.Node.range.injEq,Stored.Node.lower.injEq,Stored.Node.upper.injEq,
      Stored.Node.member.injEq,Stored.Node.append.injEq,Stored.Node.map.injEq,
      Stored.Node.filter.injEq,Stored.Node.find.injEq,Stored.Node.any.injEq,Stored.Node.all.injEq,
      Stored.Node.product.injEq,Stored.Node.top.injEq,Stored.Node.first.injEq,
      Stored.Node.last.injEq,Stored.Node.unique.injEq,Stored.Node.index.injEq,
      Stored.Node.sizeOf.injEq,Stored.Node.isVeto.injEq] at h
  all_goals first
    | exact congrArg _ (UScalar.eq_of_val_eq h)
    | (rw [UScalar.eq_of_val_eq h.1,UScalar.eq_of_val_eq h.2])

/-! ### The number of slots -/

/-- The search for a number of slots returns for every number of nodes. The slots are twice the
nodes, or as many as a word can count. -/
theorem root_slots_ends (slots count : Usize) (positive : 0 < slots.val) :
    eval.heap.root_slots slots count ⦃ r => 0 < r.val ∧
      (count.val ≤ r.val / 2 ∨ r.val = Usize.max) ⦄ := by
  unfold eval.heap.root_slots
  have pos : slots > 0#usize := positive
  simp only [massert,pos,ite_true,bind_ok]
  unfold eval.heap.root_slots_loop
  have mx : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  apply loop.spec_decr_nat (measure := fun s : Usize => Usize.max - s.val)
    (inv := fun s => 0 < s.val)
  · intro s hs
    unfold eval.heap.root_slots_loop.body
    obtain ⟨half,div,hq⟩ := UScalar.div_spec s (y := 2#usize) (by simp)
    have halfEq : half.val = s.val / 2 := hq
    rw [div,bind_ok]
    by_cases small : count > half
    · by_cases below : s < core.num.Usize.MAX
      · have lt : s.val < Usize.max := mx ▸ below
        obtain ⟨next,call,eq⟩ := spec_imp_exists (grown_count_spec s)
        simp only [small,below,ite_true,call,bind_ok,spec_ok]
        unfold grownSlots at eq
        split at eq <;> exact ⟨by omega,by omega⟩
      · have ge : ¬ s.val < Usize.max := fun h => below (show s.val < _ from mx ▸ h)
        simp only [small,below,ite_true,ite_false,spec_ok]
        exact ⟨hs,.inr (by have : s.val ≤ Usize.max := by scalar_tac
                           omega)⟩
    · have enough : ¬ half.val < count.val := small
      simp only [small,ite_false,spec_ok]
      exact ⟨hs,.inl (by omega)⟩
  · exact positive

/-! ### The scan -/

/-- What the scan says of the nodes before `i`, or of the node it stopped at. -/
def NodesOk (t : Artifact) (i : Nat) : Prop := ∀ k n, k < i → t.nodes[k]? = some n → t.NodeOk k n

/-- What the scan answers: the sizes of a table whose nodes are ones that the data format holds, or
the number of a node that is not. -/
def ScanSays (t : Artifact) (nodes : List ir.program.Node) (slots : List Usize) :
    core.result.Result (alloc.vec.Vec U64) Usize → Prop
  | .Ok sizes => NodesOk t nodes.length ∧ Capped sizes.val t.exprSizes ∧
      Indexed nodes slots sizes.val nodes.length
  | .Err i => ∃ n, t.nodes[i.val]? = some n ∧ ¬ t.NodeOk i.val n

/-- What holds before each node of the scan. -/
def ScanInv (t : Artifact) (nodes : List ir.program.Node) (slots : List Usize) (sizes : List U64)
    (i : Nat) (valid : Bool) : Prop :=
  if valid then i ≤ nodes.length ∧ Indexed nodes slots sizes i ∧
    Capped sizes (sizesOf ((nodes.take i).map nodeParts)) ∧ NodesOk t i
  else ∃ n, t.nodes[sizes.length]? = some n ∧ ¬ t.NodeOk sizes.length n

theorem expressions_loop_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (nodes : alloc.vec.Vec ir.program.Node)
    (t : Artifact) (stored : t.nodes = nodes.val.map storedNode)
    {slots : alloc.vec.Vec Usize} {sizes : alloc.vec.Vec U64}
    (init : Indexed nodes.val slots.val sizes.val 0) :
    plan.admission.expressions_loop host state nodes slots sizes 0#usize true ⦃ r =>
      EndsAt m live prior r.1 r.2.1 (ScanSays t nodes.val r.2.2.val) ⦄ := by
  have all : t.nodes.map Stored.Node.parts = nodes.val.map nodeParts := by
    rw [stored,List.map_map]
    exact List.map_congr_left fun n _ => parts_stored n
  unfold plan.admission.expressions_loop
  refine host_loop (S := M × alloc.vec.Vec Usize × alloc.vec.Vec U64 × Usize × Bool)
    (R := core.result.Result (core.result.Result (alloc.vec.Vec U64) Usize) eval.storage.Stop ×
      M × alloc.vec.Vec Usize) (at_ := (·.1))
    (measure := fun q => nodes.val.length - q.2.2.2.1.val)
    (inv := fun q => ScanInv t nodes.val q.2.1.val q.2.2.1.val q.2.2.2.1.val q.2.2.2.2)
    (answer := (·.1)) (last := (·.2.1)) (post := fun r => ScanSays t nodes.val r.2.2.val)
    ?_ here paid ⟨by simp,by simpa using init,?_,fun k n lt => by simp at lt⟩
  · rintro ⟨h,sl,ss,i,valid⟩ before alive passed inv
    dsimp only at alive inv ⊢
    cases valid with
    | false =>
      have step : plan.admission.expressions_loop.body host nodes h sl ss i false =
          ok (done (.Ok (.Err ss.len),h,sl)) := by simp [plan.admission.expressions_loop.body]
      simp only [step,spec_ok]
      exact EndsAt.here alive passed (by simpa [ScanInv,ScanSays] using inv)
    | true =>
      obtain ⟨le,table,capped,checked⟩ := inv
      by_cases more : i < nodes.len
      · have lt : i.val < nodes.val.length := by scalar_tac
        have get := List.getElem?_eq_getElem lt
        have at_ : t.nodes[i.val]? = some (storedNode nodes.val[i.val]) := by
          rw [stored,List.getElem?_map,get]; rfl
        obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        have hj : j.val = i.val + 1 := by simpa using eq
        have len := table.len
        have refuse (bad : ¬ t.NodeOk i.val (storedNode nodes.val[i.val])) :
            ScanInv t nodes.val sl.val ss.val j.val false := by
          simp only [ScanInv,Bool.false_eq_true,ite_false,len]
          exact ⟨_,at_,bad⟩
        have less : nodes.val.length - j.val < nodes.val.length - i.val := by omega
        obtain ⟨⟨decision,next⟩,check,ended⟩ := spec_imp_exists
          (unique_representation_ends physical alive passed nodes.val[i.val])
        cases decision with
        | Err reason =>
          have step : plan.admission.expressions_loop.body host nodes h sl ss i true =
              ok (done (.Err reason,next,sl)) := by
            simp only [plan.admission.expressions_loop.body,ite_true,more,vec_index_ok get,check,
              bind_ok,uncurry,branch_err,residual_err]
          rw [step,spec_ok]
          exact EndsAt.stopped ended
        | Ok b =>
          obtain ⟨events,alive',passed',fields⟩ := EndsAt.opened ended
          cases b with
          | false =>
            have step : plan.admission.expressions_loop.body host nodes h sl ss i true =
                ok (cont (next,sl,ss,j,false)) := by
              simp [plan.admission.expressions_loop.body,more,vec_index_ok get,check,uncurry,
                branch_ok,inc]
            rw [step,spec_ok]
            refine ⟨events,alive',passed',refuse fun ok => ?_,less⟩
            simpa using fields.mpr ok.1
          | true =>
            have fields := fields.mp rfl
            have good := node_valid_of_fields fields
            have width : (nodeParts nodes.val[i.val]).length < nameLimit := by
              rw [← parts_stored]; exact fields.1
            obtain ⟨o,measured,value⟩ := spec_imp_exists (expression_size_exact
              (alloc.vec.Vec.deref ss) nodes.val[i.val]
              (by unfold nameLimit at width; scalar_tac))
            rw [deref_val] at value
            cases o with
            | none =>
              obtain ⟨p,mem,big⟩ := value
              have step : plan.admission.expressions_loop.body host nodes h sl ss i true =
                  ok (cont (next,sl,ss,j,false)) := by
                simp [plan.admission.expressions_loop.body,more,vec_index_ok get,check,uncurry,
                  branch_ok,inc,measured]
              rw [step,spec_ok]
              refine ⟨events,alive',passed',refuse fun ok => ?_,less⟩
              have := ok.2.1 p (by rw [parts_stored]; exact mem)
              omega
            | some count =>
              obtain ⟨hit,found,verdict⟩ := spec_imp_exists
                (find_prefix nodes sl i.val le (lt_trans lt table.room) table.valid table.table _
                  good)
              cases hit with
              | some k =>
                have step : plan.admission.expressions_loop.body host nodes h sl ss i true =
                    ok (cont (next,sl,ss,j,false)) := by
                  simp [plan.admission.expressions_loop.body,more,vec_index_ok get,check,uncurry,
                    branch_ok,inc,measured,found,core.option.Option.is_none]
                rw [step,spec_ok]
                refine ⟨events,alive',passed',refuse fun ok => ?_,less⟩
                have twin : (nodes.val.take i.val)[k.val]? = some nodes.val[i.val] := verdict
                have small : k.val < i.val := by
                  have := (List.getElem?_eq_some_iff.mp twin).choose
                  rw [List.length_take] at this
                  omega
                apply ok.2.2 k.val small
                rw [List.getElem?_take_of_lt small] at twin
                rw [stored,List.getElem?_map,twin]; rfl
              | none =>
                obtain ⟨hash,hashOk⟩ := hash_node_ok nodes.val[i.val]
                have zero : ∃ k : Nat, (alloc.vec.Vec.deref sl).val[k]? = some 0#usize := by
                  rw [deref_val]
                  exact exists_zero_slot sl.val i.val (lt_trans lt table.room) table.table.1
                    table.table.2.1
                obtain ⟨k,empty,pos⟩ := spec_imp_exists (empty_slot_spec _ hash zero)
                rw [deref_val] at pos
                have small : k.val < sl.val.length := by
                  obtain ⟨d, -, e, -, -⟩ := pos
                  rw [e]; exact Nat.mod_lt _ (by have := table.room; omega)
                obtain ⟨nextSizes,push,contents⟩ := spec_imp_exists
                  (alloc.vec.Vec.push_spec ss count (by rw [len]; scalar_tac))
                have step : plan.admission.expressions_loop.body host nodes h sl ss i true =
                    ok (cont (next,sl.set k j,nextSizes,j,true)) := by
                  simp only [plan.admission.expressions_loop.body,ite_true,more,vec_index_ok get,
                    check,bind_ok,uncurry,branch_ok,measured,found,core.option.Option.is_none,
                    Option.isNone_none,hashOk,empty,inc,
                    vec_index_mut_ok (List.getElem?_eq_getElem small),push]
                have run : plan.admission.valid_node nodes.val[i.val] nodeLimitWord = ok true :=
                  (node_decides _).run ((fields_iff _).mp fields).1
                have earlier := (expanded_sound value).1
                have node : t.NodeOk i.val (storedNode nodes.val[i.val]) := by
                  refine ⟨fields,fun p hp => ?_,fun p hp twin => ?_⟩
                  · rw [parts_stored] at hp
                    rw [← len]
                    exact earlier p hp
                  · rw [stored,List.getElem?_map] at twin
                    obtain ⟨n,hn,eq⟩ := Option.map_eq_some_iff.mp twin
                    refine verdict p n ?_ (storedNode_injective eq)
                    rw [List.getElem?_take_of_lt hp]
                    exact hn
                rw [step,spec_ok]
                refine ⟨events,alive',passed',?_,less⟩
                show j.val ≤ _ ∧ _
                refine ⟨by omega,?_,?_,?_⟩
                · rw [contents,hj]
                  apply table.add get good run verdict value
                  · simp
                  · rw [alloc.vec.Vec.set_val_eq]
                    exact exprSlotsFor_insert _ _ _ table.table get hashOk pos j hj
                · rw [contents,hj,List.take_add_one,get]
                  simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil]
                  rw [sizesOf_snoc]
                  unfold Capped at capped ⊢
                  rw [List.map_append,List.map_append,← capped]
                  simp only [List.map_cons,List.map_nil,Capped.expanded capped value]
                · intro p n lt found
                  rw [hj] at lt
                  by_cases same : p = i.val
                  · subst p
                    rw [at_] at found
                    cases found
                    exact node
                  · exact checked p n (by omega) found
      · have step : plan.admission.expressions_loop.body host nodes h sl ss i true =
            ok (done (.Ok (.Ok ss),h,sl)) := by simp [plan.admission.expressions_loop.body,more]
        have eq : i.val = nodes.val.length := by scalar_tac
        rw [step,spec_ok]
        refine EndsAt.here alive passed ?_
        rw [eq] at table checked capped
        rw [List.take_length] at capped
        refine ⟨checked,?_,table⟩
        rw [Artifact.exprSizes,all]
        exact capped
  · have : sizes.val = [] := List.length_eq_zero_iff.mp init.len
    simp [Capped,this,sizesOf]

/-- The scan of the table returns for every table. -/
theorem expressions_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (e : ir.program.Exprs) (t : Artifact)
    (stored : t.nodes = e.nodes.val.map storedNode) :
    plan.admission.expressions host state e ⦃ r =>
      EndsAt m live prior r.1 r.2.1 (ScanSays t e.nodes.val r.2.2.slots.val) ∧
      r.2.2.nodes = e.nodes ⦄ := by
  unfold plan.admission.expressions
  obtain ⟨count,rooted,positive,big⟩ := spec_imp_exists
    (root_slots_ends 16#usize e.nodes.len (by decide))
  obtain ⟨⟨r1,s1,v1⟩,first,same1,ended1⟩ := spec_imp_exists
    (reserve_sizes physical here paid e.nodes.len)
  simp only [rooted,first,bind_ok,uncurry]
  cases r1 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact ⟨EndsAt.stopped ended1,trivial⟩
  | Ok u =>
    obtain ⟨ev1,alive1,passed1,fits⟩ := EndsAt.opened ended1
    dsimp only at alive1
    obtain ⟨⟨r2,s2,v2⟩,second,same2,ended2⟩ := spec_imp_exists
      (reserve_words physical alive1 passed1 count)
    simp only [branch_ok,second,bind_ok,uncurry]
    cases r2 with
    | Err reason =>
      simp only [branch_err,residual_err,bind_ok,spec_ok]
      exact ⟨EndsAt.extend (EndsAt.stopped ended2),trivial⟩
    | Ok u =>
      obtain ⟨ev2,alive2,passed2,_⟩ := EndsAt.opened ended2
      dsimp only at alive2
      dsimp only at same1 same2
      subst same1 same2
      obtain ⟨zeroed,clear,_,contents⟩ := spec_imp_exists (PlanRoom.clear_slots count)
      have zero : ∀ (k : Nat) x, zeroed.val[k]? = some x → x = 0#usize := by
        intro k x h
        rw [contents,List.getElem?_replicate] at h
        split at h <;> simp_all
      have space : e.nodes.val.length < count.val := by
        have size : e.nodes.len.val = e.nodes.val.length := by simp
        have : 0 < Usize.max := by scalar_tac
        omega
      have init : Indexed e.nodes.val zeroed.val (alloc.vec.Vec.new U64).val 0 := by
        refine ⟨by simpa [contents] using space, rfl, ⟨?_,?_,by simp⟩,
          by simp, by simp, by simp, by simp⟩
        · intro k x hx
          simp [zero k x hx]
        · intro k j x hx _ nz
          exact (nz (by rw [zero k x hx]; rfl)).elim
      obtain ⟨⟨r,last,sl⟩,scan,ended⟩ := spec_imp_exists
        (expressions_loop_ends physical alive2 passed2 e.nodes t stored init)
      simp only [branch_ok,clear,scan,bind_ok,spec_ok,uncurry]
      exact ⟨EndsAt.extend (EndsAt.extend ended),trivial⟩

end Lemma.Link.Admission
