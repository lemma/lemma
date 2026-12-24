module
public import Proofs.Plan.RoomNode
public import Proofs.Plan.RoomMembers
public import Proofs.Encode.ProgramTable

/-! The items counted before the walk through the annotation trees. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.PlanRoom

theorem table_rows_sum {nodes : List ir.program.Node} {ts : List ir.program.Table}
    {us : List Table} (rel : List.Forall₂ (TableRep nodes) ts us) :
    (ts.map rows).sum = (us.map fun t => t.rows.length).sum := by
  induction rel with
  | nil => simp
  | cons h _ ih => simp only [List.map_cons, List.sum_cons, ih, rows, h.2.length_eq]

theorem definition_sum {nodes : List ir.program.Node} {ds : List ir.program.Definition}
    {xs : List Definition} (rep : List.Forall₂ (DefRep nodes) ds xs) :
    (ds.map definitionItems).sum = (xs.map fun D => D.members.length).sum +
      (xs.map fun D => D.tables.length).sum +
      (xs.map fun D => (D.tables.map fun t => t.rows.length).sum).sum := by
  induction rep with
  | nil => simp
  | @cons d x ds xs h _ ih =>
    have units := table_rows_sum h.2.2
    simp only [List.map_cons, List.sum_cons, ih, definitionItems, units, h.1.length_eq, h.2.2.length_eq]
    omega

def items (rp : ir.program.Program) (ra : ir.annotations.Annotations) (k : Nat × Nat) : Nat :=
  rp.definitions.val.length + 2 * rp.measures.val.length +
  (rp.definitions.val.map definitionItems).sum + rp.exprs.nodes.val.length + k.2 + 2 * k.1 +
  ra.nodes.val.length + ra.members.val.length + ra.sizes.val.length + ra.unit_ranks.val.length

def Maximum (rp : ir.program.Program) (P : Program) (k : Nat × Nat) : Prop :=
  k.2 = P.rowArgumentCount ∧
  ∀ n, k.1 ≤ n ↔ (2 ≤ n ∧ ∀ D ∈ P.definitions, ∀ m ∈ D.members, m.ty.Below n) ∧
    NodesBelow rp.exprs.nodes.val n

local macro "charge " proof:term " into " dest:ident " by " fact:ident : tactic =>
  `(tactic| (
    step with $proof as ⟨result, $fact:ident⟩
    cases result
    case Err =>
      have fail := ($fact)
      simp only [Counted] at fail
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
      exact ⟨fail.1, by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, deref_val] at *; omega⟩
    rename_i $dest:ident
    change _ = _ ∧ _ ≤ stepRoom at $fact:ident
    simp only [bind_ok]))

/-- The arithmetic of the first room check uses only raw vector lengths
and the two maxima. It also applies before a program has been decoded. -/
theorem raw_items_spec {rp : ir.program.Program} (ra : ir.annotations.Annotations)
    {a b c bindings : Usize}
    (ha : plan.room.largest_member (alloc.vec.Vec.deref rp.definitions) = ok (a, bindings))
    (hb : plan.room.largest_expression (alloc.vec.Vec.deref rp.exprs.nodes) = ok b)
    (hc : plan.room.larger a b = ok c) :
    plan.room.count_items rp ra ⦃ r => Counted (items rp ra (c.val,bindings.val)) r ⦄ := by
  unfold plan.room.count_items items
  simp only [ha, hb, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  charge (count_spec 0#usize (alloc.vec.Vec.len rp.definitions) (by simp)) into defs by hd
  charge (count_spec defs (alloc.vec.Vec.len rp.measures) hd.2) into meas by hm
  charge (count_spec meas (alloc.vec.Vec.len rp.measures) hm.2) into dims by hi
  charge (count_definitions_spec dims (alloc.vec.Vec.deref rp.definitions) hi.2) into members by hu
  charge (count_spec members (alloc.vec.Vec.len rp.exprs.nodes) hu.2) into nodes by hn
  simp only [hc, bind_ok]
  charge (count_spec nodes bindings hn.2) into bound by hx
  charge (count_spec bound c hx.2) into first by hf
  charge (count_spec first c hf.2) into second by hs
  charge (count_spec second (alloc.vec.Vec.len ra.nodes) hs.2) into spots by hp
  charge (count_spec spots (alloc.vec.Vec.len ra.members) hp.2) into evidence by he
  charge (count_spec evidence (alloc.vec.Vec.len ra.sizes) he.2) into sizes by hz
  refine spec_mono (count_spec sizes (alloc.vec.Vec.len ra.unit_ranks) hz.2) ?_
  intro r hr
  convert hr using 1
  congr 1
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, deref_val] at *
  omega

theorem items_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (ra : ir.annotations.Annotations) :
    ∃ k, Maximum rp P k ∧ (plan.room.count_items rp ra ⦃ r => Counted (items rp ra k) r ⦄) := by
  obtain ⟨⟨a, bindings⟩, ha, ma⟩ := spec_imp_exists (largest_member_spec h)
  obtain ⟨b, hb, mb⟩ := spec_imp_exists (largest_expression_spec (alloc.vec.Vec.deref rp.exprs.nodes))
  obtain ⟨c, hc, mc⟩ := spec_imp_exists (larger_spec a b)
  have width : bindings.val = P.rowArgumentCount :=
    Nat.le_antisymm ((ma.2 _).mpr ⟨Nat.zero_le _, Program.rowArgumentCount_le.mp le_rfl⟩)
      (Program.rowArgumentCount_le.mpr ((ma.2 _).mp le_rfl).2)
  refine ⟨(c.val, bindings.val), ⟨width, ?_⟩, ?_⟩
  · intro n
    rw [mc, max_le_iff, ma.1, mb, deref_val]
  exact raw_items_spec ra ha hb hc

theorem items_fit {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    (h : ProgramRep rp P) (wf : WfProgram rp) (rep : P.Representable)
    {k : Nat × Nat} (largest : Maximum rp P k) (space : items rp ra k ≤ stepRoom) :
    (∀ A, items rp ra k + Annotations.spotNodes P A ≤ stepRoom → P.Fits) ∧ DataRoom rp ra := by
  have width := largest.1
  have within : k.1 ≤ stepRoom := by unfold items at space; omega
  obtain ⟨⟨two, types⟩, nodes⟩ := (largest.2 k.1).mp le_rfl
  have bound := Program.largest_le two types (below_of_nodes h two within nodes)
  have size := expressions_le_nodes_rows h wf
  unfold items at space ⊢
  rw [definition_sum h.1, h.1.length_eq, h.2.1.length_eq] at space ⊢
  constructor
  · intro A total
    have rows := rows_le_spotNodes P A
    refine ⟨?_, rep⟩
    rw [wordLimit_usize]
    unfold Program.size Program.memberCount Program.tableCount Program.rowCount at *

    omega
  · unfold DataRoom
    omega

theorem items_work {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (h : ProgramRep rp P) (wf : WfProgram rp) (rep : P.Representable)
    (sized : PlanSized rp ra P A) {k : Nat × Nat} (largest : Maximum rp P k)
    (room : planWork P A ≤ stepRoom) : items rp ra k + Annotations.spotNodes P A ≤ planWork P A := by
  have within : P.largest ≤ stepRoom := by unfold planWork Program.size at room; omega
  obtain ⟨two, types, exprs⟩ := Program.largest_spec rep.2.1
  have width := largest.1
  have bound := (largest.2 P.largest).mpr ⟨⟨two, types⟩, nodes_of_below sized.1 rep.2.1 within⟩
  have size := Encode.nodes_le_expressions rep.2.1 wf.1.2.1 sized.1
  obtain ⟨-, nodes, members, sizes, ranks⟩ := sized
  unfold items planWork Program.size
  rw [definition_sum h.1, h.1.length_eq, h.2.1.length_eq]
  unfold Program.memberCount Program.tableCount Program.rowCount at *
  omega

end Lemma.Link.PlanRoom
