module
public import Proofs.Plan.PremisesRepFun
public import Proofs.Plan.OccWalk
public import Proofs.Plan.RoomParts
public import Proofs.Plan.RoomTypes
public import Proofs.Plan.OccRep
public import Proofs.Encode.Annotations

/-! The maximum over the expression table. Every raw node is visited. Its
count bounds every expression it represents, at the same table index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.PlanRoom

theorem node_max_total (node : ir.program.Node) :
    ∃ r, plan.room.largest_node node = ok r := by
  obtain ⟨parts, hp, -⟩ := spec_imp_exists (parts_count_spec node)
  have finish : ∀ a, ∃ r, plan.room.larger a parts = ok r := by
    intro a
    obtain ⟨r, hr, -⟩ := spec_imp_exists (larger_spec a parts)
    exact ⟨r, hr⟩
  unfold plan.room.largest_node
  cases node <;> simp only [hp, bind_ok] <;> try exact finish _
  case Project j l ds t =>
    obtain ⟨d, hd, -⟩ := spec_imp_exists (largest_set_spec ds)
    obtain ⟨v, hv, -⟩ := spec_imp_exists (largest_ty_spec t)
    obtain ⟨m, hm, -⟩ := spec_imp_exists (larger_spec d v)
    simp only [hd, hv, hm, bind_ok]
    exact finish _
  case Choose d bs t | Violate d bs t =>
    obtain ⟨v, hv, -⟩ := spec_imp_exists (largest_ty_spec t)
    simp only [hv, bind_ok]
    exact finish _
  case List xs e | Sum a b e =>
    obtain ⟨v, hv, -⟩ := spec_imp_exists (largest_elem_spec e)
    simp only [hv, bind_ok]
    exact finish _

theorem node_max_iff {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (rep : ExprRep nodes i e) {node : ir.program.Node} (atNode : nodes[i]? = some node)
    {r : Usize} (run : plan.room.largest_node node = ok r)
    {n : Nat} (two : 2 ≤ n) (room : n ≤ stepRoom) : r.val ≤ n ↔ e.Below n := by
  have len := (rep.parts_rep atNode).length_eq
  obtain ⟨parts, hp, bound⟩ := spec_imp_exists (parts_count_spec node)
  have part := bound n two room
  rw [len] at part
  have finish : ∀ a, plan.room.larger a parts = ok r →
      (r.val ≤ n ↔ e.parts.length ≤ n ∧ a.val ≤ n) := by
    intro a call
    obtain ⟨v, hv, eq⟩ := spec_imp_exists (larger_spec a parts)
    rw [call, ok.injEq] at hv
    subst v
    rw [eq, max_le_iff, part, and_comm]
  unfold plan.room.largest_node at run
  cases rep
  all_goals
    simp only [atNode, Option.some.injEq] at *
    subst node
    simp only [hp, bind_ok] at run
  case project j u ds t operand l s ty he hl hs ht =>
    obtain ⟨d, hd, hdv⟩ := spec_imp_exists (largest_set_spec ds)
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (largest_ty_spec t)
    obtain ⟨m, hm, hmv⟩ := spec_imp_exists (larger_spec d v)
    simp only [hd, hv, hm, bind_ok] at run
    rw [finish _ run, hmv, max_le_iff, hdv s hs, hvv ty ht]
    rfl
  case choose d bs t x bl ty hd hb ht | violate g v t gl es ty hg he ht =>
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (largest_ty_spec t)
    simp only [hv, bind_ok] at run
    rw [finish _ run, hvv ty ht]
    rfl
  case list v t es ty he ht | sum a b x y t ty hx hy ht =>
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (largest_elem_spec t)
    simp only [hv, bind_ok] at run
    rw [finish _ run, hvv ty ht]
    rfl
  all_goals rw [finish _ run]; simp [Expr.Below]

def NodesBelow (xs : List ir.program.Node) (n : Nat) : Prop :=
  ∀ node ∈ xs, ∀ r, plan.room.largest_node node = ok r → r.val ≤ n

theorem largest_expression_spec (ns : Slice ir.program.Node) :
    plan.room.largest_expression ns ⦃ r => ∀ n, r.val ≤ n ↔ NodesBelow ns.val n ⦄ := by
  unfold plan.room.largest_expression plan.room.largest_expression_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ns.val.length - q.2.val)
    (inv := fun q => ∀ n, q.1.val ≤ n ↔ NodesBelow (ns.val.take q.2.val) n)
  · rintro ⟨m, i⟩ prev
    dsimp only at prev ⊢
    unfold plan.room.largest_expression_loop.body
    have len : (Slice.len ns).val = ns.val.length := by simp
    by_cases lt : i < Slice.len ns
    · have hlt : i.val < ns.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      obtain ⟨v, hv⟩ := node_max_total ns.val[i.val]
      simp only [lt, ↓reduceIte, typ_slice_index _ i _ get, bind_ok, hv]
      step with larger_spec m v as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      intro n
      rw [hj, hn, max_le_iff, prev, List.take_add_one, get]
      simp only [NodesBelow, List.mem_append, List.mem_singleton, or_imp, forall_and, Option.toList_some]
      simp only [forall_eq, hv, ok.injEq, forall_eq']
    · have stop : ns.val.length ≤ i.val := by scalar_tac
      simp only [lt, ↓reduceIte, spec_ok]
      simpa only [List.take_of_length_le stop] using prev
  · simp [NodesBelow]

theorem sub_node {nodes : List ir.program.Node} {x e : Expr} (sub : x.Sub e)
    {i : Nat} (rep : ExprRep nodes i e) : ∃ j, ExprRep nodes j x := by
  induction sub generalizing i with
  | refl => exact ⟨i, rep⟩
  | tail _ part ih =>
    obtain ⟨node, atNode⟩ := rep.node
    obtain ⟨j, -, child⟩ := ow_forall₂_mem_right (rep.parts_rep atNode) part
    exact ih child

/-- A unit read is interned during preparation. Its row is already present
at admission, even when the expression index has no slot for it yet. -/
theorem stored_or_unit {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (e : Expr) (he : P.HasExpr e) :
    (∃ i, ExprRep rp.exprs.nodes.val i e) ∨
    ∃ s ∈ Encode.sizeSpots P, Expr.sizeOf s.2.1 s.2.2 = e := by
  obtain ⟨D, hd, root⟩ := he
  obtain ⟨rd, -, defn⟩ := ow_forall₂_mem_right h.1 hd
  rcases root with ⟨m, hm, sub⟩ | ⟨t, ht, row, hr, sub | rfl⟩
  · obtain ⟨rm, -, member⟩ := ow_forall₂_mem_right defn.1 hm
    exact .inl (sub_node sub member.2.2.2.1)
  · obtain ⟨rt, -, table⟩ := ow_forall₂_mem_right defn.2.2 ht
    obtain ⟨rr, -, unit⟩ := ow_forall₂_mem_right table.2 hr
    exact .inl (sub_node sub unit.2)
  · obtain ⟨d, get⟩ := List.mem_iff_getElem?.mp hd
    exact .inr ⟨(d,t.measure,row.name), Encode.mem_sizeSpots.mpr ⟨D,t,row,get,ht,hr,rfl,rfl⟩, rfl⟩

theorem expressions_le_nodes_rows {rp : ir.program.Program} {P : Program}
    (h : ProgramRep rp P) (wf : WfProgram rp) :
    P.expressions ≤ rp.exprs.nodes.val.length + P.rowCount := by
  classical
  have : Nonempty Expr := ⟨.boolean false⟩
  let decode (i : Nat) := Classical.epsilon (fun x => ExprRep rp.exprs.nodes.val i x)
  refine (Program.expressions_le (es := (List.range rp.exprs.nodes.val.length).map decode ++
    (Encode.sizeSpots P).map (fun s => Expr.sizeOf s.2.1 s.2.2)) ?_).trans
    (by simp [Encode.sizeSpots_length])
  intro e he
  rw [List.mem_append]
  rcases stored_or_unit h e he with ⟨i, rep⟩ | ⟨s,hs,rfl⟩
  · refine .inl (List.mem_map.mpr ⟨i, List.mem_range.mpr rep.lt, ?_⟩)
    exact PremRep_functional wf.1.1 i _ _ (Classical.epsilon_spec ⟨e, rep⟩) rep
  · exact .inr (List.mem_map.mpr ⟨s,hs,rfl⟩)

theorem rows_le_spotNodes (P : Program) (A : Annotations) :
    P.rowCount ≤ Annotations.spotNodes P A := by
  have lower (xs : List Ann) : xs.length ≤ (xs.map Ann.size).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases a
      rw [List.length_cons, List.map_cons, List.sum_cons, Lemma.Ir.Typing.Ann.size_node]
      omega
  rw [Encode.spotNodes_eq]
  refine le_trans ?_ (lower _)
  simp [Encode.spotTrees, Encode.sizeSpots_length]

theorem below_of_nodes {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    {n : Nat} (two : 2 ≤ n) (room : n ≤ stepRoom) (below : NodesBelow rp.exprs.nodes.val n) :
    ∀ e, P.HasExpr e → e.Below n := by
  intro e he
  rcases stored_or_unit h e he with ⟨i, rep⟩ | ⟨s, _, rfl⟩
  case inr => simp [Expr.Below, Expr.parts]
  obtain ⟨node, atNode⟩ := rep.node
  obtain ⟨v, hv⟩ := node_max_total node
  exact (node_max_iff rep atNode hv two room).mp (below node (List.mem_of_getElem? atNode) v hv)

theorem nodes_of_below {nodes : List ir.program.Node} {P : Program}
    (all : ∀ i < nodes.length, ∃ e, ExprRep nodes i e ∧ P.HasExpr e)
    (counted : P.Counted) (room : P.largest ≤ stepRoom) : NodesBelow nodes P.largest := by
  intro node hn r run
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨e, rep, he⟩ := all i (List.getElem?_eq_some_iff.mp hi).choose
  have bounds := Program.largest_spec counted
  exact (node_max_iff rep hi run bounds.1 room).mpr (bounds.2.2 e he)

end Lemma.Link.PlanRoom
