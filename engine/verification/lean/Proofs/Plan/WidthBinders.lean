module
public import Proofs.Plan.WidthWalk
public import Proofs.Plan.OccRep

/-! The narrow runtime scans interned nodes in order. Only entering a list body
adds a binding, so a long chain of other operators can still have depth zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir

namespace Lemma.Link.BinderScan

/-- Maximum of the already computed depths of the direct operands. -/
def operands (depths : List Nat) (parts : List Nat) : Option Nat :=
  parts.foldlM (fun acc i => depths[i]?.map (max acc)) 0

/-- The runtime's binder-depth calculation on the translated Core node accessors. -/
def depth (depths : List Nat) (node : ir.program.Node) : Option Nat :=
  match (plan.occurrences.node_parts node).match, (plan.occurrences.body_op node).match with
  | .ok parts, .ok none => operands depths (ids parts)
  | .ok _, .ok (some (list, body)) => do
    let l ← depths[list.val]?
    let b ← depths[body.val]?
    pure (max l (1 + b))
  | _, _ => none

def push (depths : List Nat) (node : ir.program.Node) : Option (List Nat) := do
  let k ← depth depths node
  if k > 4096 then none else some (depths ++ [k])

def Fits (nodes : List ir.program.Node) : Prop :=
  ∃ depths, nodes.foldlM push [] = some depths

private theorem operands_bound {ds parts : List Nat} {acc val : Nat}
    (h : parts.foldlM (fun acc i => ds[i]?.map (max acc)) acc = some val) :
    acc ≤ val ∧ ∀ i ∈ parts, ∃ d, ds[i]? = some d ∧ d ≤ val := by
  induction parts generalizing acc with
  | nil => simp at h; simp [h]
  | cons i rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨bound, all⟩ := ih tail
    refine ⟨le_trans (le_max_left _ _) bound, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨k, hk, le_trans (le_max_right _ _) bound⟩
    · exact all j hj

private def Valid (nodes : List ir.program.Node) (ds : List Nat) : Prop :=
  ∀ i k, ds[i]? = some k → k ≤ 4096 ∧
    ∀ e, ExprRep nodes i e → ∀ n : Nat, n + k ≤ 4096 → ScopeFits e n

private theorem depth_fits {nodes : List ir.program.Node} {ds : List Nat} {node : ir.program.Node}
    {k i : Nat} {e : Expr} (valid : Valid nodes ds) (rep : ExprRep nodes i e)
    (atNode : nodes[i]? = some node) (count : (nodeParts node).length ≤ Usize.max)
    (call : depth ds node = some k) (n : Nat) (limit : n + k ≤ 4096) : ScopeFits e n := by
  obtain ⟨v, hv, hids⟩ := node_parts_ids node count
  obtain ⟨form, hf, shape⟩ := rep.body_op_rep atNode
  unfold depth at call
  rw [hv, hf, Result.match.ok, Result.match.ok] at call
  cases form with
  | none =>
    have plain : e.bodyOp? = none := by
      cases h : e.bodyOp? with
      | none => rfl
      | some x => simp [h] at shape
    change operands ds (ids v) = some k at call
    rw [hids] at call
    refine .node (by omega) ?_ (by simp [plain])
    intro p hp
    obtain ⟨j, hj, hjp⟩ := Encode.List.Forall₂.exists_of_mem_right' (rep.parts_rep atNode) hp
    obtain ⟨d, hd, bound⟩ := (operands_bound call).2 j hj
    exact (valid _ _ hd).2 _ hjp n (by omega)
  | some pair =>
    obtain ⟨l, b⟩ := pair
    cases h : e.bodyOp? with
    | none => simp [h] at shape
    | some body =>
      obtain ⟨x, y⟩ := body
      rw [h] at shape
      obtain ⟨-, hx, hy⟩ := shape
      obtain ⟨dl, hl, tail⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨db, hb, eq⟩ := Option.bind_eq_some_iff.mp tail
      change some (max dl (1 + db)) = some k at eq
      obtain rfl := Option.some.inj eq
      refine .node (by omega) ?_ ?_
      · intro p hp
        rw [Expr.parts_of_bodyOp h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (valid _ _ hl).2 _ hx n (by omega)
        · obtain rfl := List.mem_singleton.mp hp
          exact (valid _ _ hb).2 _ hy n (by omega)
      · intro u z hz
        rw [h] at hz
        obtain rfl := (Prod.mk.inj (Option.some.inj hz)).2
        exact (valid _ _ hb).2 _ hy (n + 1) (by omega)

private theorem push_valid {nodes : List ir.program.Node} {ds next : List Nat}
    {node : ir.program.Node} (valid : Valid nodes ds)
    (atNode : nodes[ds.length]? = some node) (count : (nodeParts node).length ≤ Usize.max)
    (call : push ds node = some next) : next.length = ds.length + 1 ∧ Valid nodes next := by
  unfold push at call
  obtain ⟨k, hk, tail⟩ := Option.bind_eq_some_iff.mp call
  by_cases large : k > 4096
  · simp [large] at tail
  simp only [large, ↓reduceIte, Option.some.injEq] at tail
  subst next
  refine ⟨by simp, ?_⟩
  intro i j hj
  by_cases old : i < ds.length
  · rw [List.getElem?_append_left old] at hj
    exact valid i j hj
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_append, List.length_cons, List.length_nil] at lt
  obtain rfl : i = ds.length := by omega
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hj
  obtain rfl := Option.some.inj hj
  exact ⟨by omega, fun _ rep => depth_fits valid rep atNode count hk⟩

private theorem scan_valid {nodes todo : List ir.program.Node} {ds out : List Nat}
    (stack : 1 + (nodes.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    (valid : Valid nodes ds) (start : ds.length ≤ nodes.length)
    (remaining : nodes.drop ds.length = todo) (call : todo.foldlM push ds = some out) :
    out.length = nodes.length ∧ Valid nodes out := by
  induction todo generalizing ds with
  | nil =>
    simp at call
    subst out
    have := congrArg List.length remaining
    rw [List.length_drop, List.length_nil] at this
    exact ⟨by omega, valid⟩
  | cons node rest ih =>
    rw [List.foldlM_cons] at call
    obtain ⟨next, hp, tail⟩ := Option.bind_eq_some_iff.mp call
    have atNode : nodes[ds.length]? = some node := by
      have := congrArg (fun l => l[0]?) remaining
      simpa using this
    have count : (nodeParts node).length ≤ (nodes.map fun n => (nodeParts n).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? atNode))
    obtain ⟨len, v⟩ := push_valid valid atNode (by omega) hp
    have lt := (List.getElem?_eq_some_iff.mp atNode).1
    rw [List.drop_eq_getElem_cons lt] at remaining
    exact ih v (by omega) (by rw [len]; exact (List.cons.inj remaining).2) tail

/-- Even a body rejected for excessive nesting has a representable successor in the
runtime's u16 table. A previous successful insertion never stored more than 4096. -/
theorem successor_fits {nodes : List ir.program.Node} {ds : List Nat}
    (stack : 1 + (nodes.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    (call : nodes.foldlM push [] = some ds) {i k : Nat} (get : ds[i]? = some k) :
    1 + k < 2 ^ 16 := by
  have valid := (scan_valid stack (ds := []) (by simp [Valid]) (by simp) (by simp) call).2
  have := (valid i k get).1
  omega

theorem Fits.roots {program : ir.program.Program} {P : Program} (rep : ProgramRep program P)
    (stack : 1 + (program.exprs.nodes.val.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    (scan : Fits program.exprs.nodes.val) (A : Annotations)
    (i : Nat) (D : Definition) (hd : P.definitions[i]? = some D) :
    ∀ r ∈ D.roots A i, ScopeFits r.1 0 := by
  obtain ⟨ds, call⟩ := scan
  obtain ⟨len, v⟩ := scan_valid stack (ds := []) (by simp [Valid]) (by simp) (by simp) call
  intro r hr
  obtain ⟨root, hroot, rfl⟩ := List.mem_map.mp hr
  obtain ⟨rd, -, hrD⟩ := Lemma.Link.forall₂_getElem?' rep.1 hd
  obtain ⟨t, -, expr⟩ := Encode.rootsOf_rep hrD hroot
  have lt : t.2.val < ds.length := by rw [len]; exact Encode.exprRep_index_lt expr
  obtain ⟨small, fits⟩ := v _ _ (List.getElem?_eq_getElem lt)
  exact fits _ expr 0 (by omega)

end Lemma.Link.BinderScan

namespace Lemma.Link

/-- The scan is performed once on the artifact. Its result also covers every later
admission check using the prepared program, including the synthetic size leaves. -/
theorem BudgetInputs.of_scan {d : CtxData} {c : Ctx} {L : Limits}
    (rep : CtxDataRep d c) (enc : c.Encodable) (setup : Setup c c.ann L)
    (nodes : d.program.exprs.nodes.val.length + (Encode.defsPairs d.program.definitions.val).length + 1 ≤
      Usize.max)
    (tables : (d.program.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (annotations : d.annotations.members.val.length + 1 ≤ Usize.max)
    (stack : 1 + (d.program.exprs.nodes.val.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    (scan : BinderScan.Fits d.program.exprs.nodes.val) :
    BudgetInputs d.program d.annotations c.prog c.ann ∧
    ∀ p, eval.context.Prepared.new d.program d.annotations = ok p →
      BudgetInputs p.program p.annotations c.prog c.ann := by
  have inputs := BudgetInputs.of_setup rep enc setup nodes tables annotations stack
    (BinderScan.Fits.roots rep.1 stack scan c.ann)
  exact ⟨inputs, fun _ => BudgetInputs.prepared rep setup inputs nodes stack⟩

end Lemma.Link
