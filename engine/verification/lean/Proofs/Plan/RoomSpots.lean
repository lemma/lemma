module
public import Proofs.Plan.RoomTrees
public import Proofs.Plan.Pl2Roots
public import Proofs.Table.BuildAnn

/-! Each member and each table row contributes its tree once, even when two
spots select the same annotation. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.PlanRoom

open TableSpec

structure Evidence (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (sizes : Slice Usize) where
  rep : AnnRep ra P A
  length : sizes.val.length = ra.nodes.val.length
  trees : TreeSizes ra.nodes.val sizes.val

variable {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {sizes : Slice Usize} {d : Usize} {rd : ir.program.Definition}
    {D : Definition} {index : eval.table.KeyTable}

local macro "advance_count " call:term : tactic =>
  `(tactic| (
    step with $call as ⟨r, hr⟩
    cases r with
    | Err s =>
      simp only [Counted] at hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
      exact ⟨hr.1, by omega⟩
    | Ok total =>
      simp only [Counted] at hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step as ⟨j, hj⟩
      rw [hj]
      exact ⟨by omega, by omega, by omega⟩))

def memberTrees (A : Annotations) (d : Nat) (m : MemberDecl) := (A.member d m.label).size
def rowTrees (A : Annotations) (d m : Nat) (r : UnitRow) := (A.size d m r.name).size
def tableTrees (A : Annotations) (d : Nat) (t : Table) :=
  (t.rows.map (rowTrees A d t.measure)).sum

theorem member_trees_spec (ev : Evidence ra P A sizes)
    (idx : KeyTableRep index (onTwo (memberAnnAt ra)))
    (getD : rp.definitions.val[d.val]? = some rd) (atD : P.definitions[d.val]? = some D)
    (rep : DefRep rp.exprs.nodes.val rd D) (n : Usize) (hn : n.val ≤ stepRoom) :
    plan.room.count_member_trees n rp ra index sizes d ⦃ r =>
      Counted (n.val + (D.members.map (memberTrees A d.val)).sum) r ⦄ := by
  unfold plan.room.count_member_trees plan.room.count_member_trees_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => rd.members.val.length - q.2.val)
    (inv := fun q => q.1.val ≤ stepRoom ∧
      q.1.val + ((D.members.drop q.2.val).map (memberTrees A d.val)).sum =
        n.val + (D.members.map (memberTrees A d.val)).sum)
  · rintro ⟨m, i⟩ ⟨room, rest⟩
    dsimp only at room rest ⊢
    unfold plan.room.count_member_trees_loop.body
    simp only [vec_at d getD, bind_ok]
    by_cases h : i < alloc.vec.Vec.len rd.members
    · have lt : i.val < rd.members.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      obtain ⟨x, hx, hr⟩ := forall₂_getElem? rep.1 get
      obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons valid, List.map_cons, List.sum_cons, memberTrees] at rest
      simp only [h, ↓reduceIte, vec_at i get, bind_ok, root_annotation_eq idx]
      step with raw_member_ann_rep ev.rep atD (List.getElem_mem valid) d rd.members.val[i.val].label
        rfl hr.1.1 as ⟨tree, ht⟩
      step with size_of_tree_spec ev.length ev.trees ht as ⟨v, hv⟩
      advance_count (count_spec m v room)
    · have stop : rd.members.val.length ≤ i.val := by scalar_tac
      rw [rep.1.length_eq] at stop
      rw [List.drop_eq_nil_of_le stop, List.map_nil, List.sum_nil, Nat.add_zero] at rest
      simp only [h, ↓reduceIte, spec_ok, Counted]
      exact ⟨rest, room⟩
  · simp [hn]

theorem table_trees_spec (ev : Evidence ra P A sizes)
    (getD : rp.definitions.val[d.val]? = some rd) (atD : P.definitions[d.val]? = some D)
    {t : Usize} {rt : ir.program.Table} {T : Table}
    (getT : rd.tables.val[t.val]? = some rt) (atT : T ∈ D.tables)
    (rep : TableRep rp.exprs.nodes.val rt T) (n : Usize) (hn : n.val ≤ stepRoom) :
    plan.room.count_table_trees n rp ra sizes d t ⦃ r =>
      Counted (n.val + tableTrees A d.val T) r ⦄ := by
  unfold plan.room.count_table_trees plan.room.count_table_trees_loop tableTrees
  simp only [vec_at d getD, vec_at t getT, bind_ok]
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => rt.rows.val.length - q.2.val)
    (inv := fun q => q.1.val ≤ stepRoom ∧
      q.1.val + ((T.rows.drop q.2.val).map (rowTrees A d.val T.measure)).sum =
        n.val + (T.rows.map (rowTrees A d.val T.measure)).sum)
  · rintro ⟨m, i⟩ ⟨room, rest⟩
    dsimp only at room rest ⊢
    unfold plan.room.count_table_trees_loop.body
    simp only [vec_at d getD, vec_at t getT, bind_ok]
    by_cases h : i < alloc.vec.Vec.len rt.rows
    · have lt : i.val < rt.rows.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      obtain ⟨x, hx, hr⟩ := forall₂_getElem? rep.2 get
      obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons valid, List.map_cons, List.sum_cons, rowTrees] at rest
      simp only [h, ↓reduceIte, vec_at i get, bind_ok]
      step with raw_size_ann_rep ev.rep atD atT (List.getElem_mem valid) d rt.measure
        rt.rows.val[i.val].name rfl rep.1.1 hr.1.1 as ⟨tree, ht⟩
      step with size_of_tree_spec ev.length ev.trees ht as ⟨v, hv⟩
      advance_count (count_spec m v room)
    · have stop : rt.rows.val.length ≤ i.val := by scalar_tac
      rw [rep.2.length_eq] at stop
      rw [List.drop_eq_nil_of_le stop, List.map_nil, List.sum_nil, Nat.add_zero] at rest
      simp only [h, ↓reduceIte, spec_ok, Counted]
      exact ⟨rest, room⟩
  · simp [hn]

theorem unit_trees_spec (ev : Evidence ra P A sizes)
    (getD : rp.definitions.val[d.val]? = some rd) (atD : P.definitions[d.val]? = some D)
    (rep : DefRep rp.exprs.nodes.val rd D) (n : Usize) (hn : n.val ≤ stepRoom) :
    plan.room.count_unit_trees n rp ra sizes d ⦃ r =>
      Counted (n.val + (D.tables.map (tableTrees A d.val)).sum) r ⦄ := by
  unfold plan.room.count_unit_trees plan.room.count_unit_trees_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => rd.tables.val.length - q.2.val)
    (inv := fun q => q.1.val ≤ stepRoom ∧
      q.1.val + ((D.tables.drop q.2.val).map (tableTrees A d.val)).sum =
        n.val + (D.tables.map (tableTrees A d.val)).sum)
  · rintro ⟨m, i⟩ ⟨room, rest⟩
    dsimp only at room rest ⊢
    unfold plan.room.count_unit_trees_loop.body
    simp only [vec_at d getD, bind_ok]
    by_cases h : i < alloc.vec.Vec.len rd.tables
    · have lt : i.val < rd.tables.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      obtain ⟨x, hx, hr⟩ := forall₂_getElem? rep.2.2 get
      obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons valid, List.map_cons, List.sum_cons] at rest
      simp only [h, ↓reduceIte]
      advance_count (table_trees_spec ev getD atD get (List.getElem_mem valid) hr m room)
    · have stop : rd.tables.val.length ≤ i.val := by scalar_tac
      rw [rep.2.2.length_eq] at stop
      rw [List.drop_eq_nil_of_le stop, List.map_nil, List.sum_nil, Nat.add_zero] at rest
      simp only [h, ↓reduceIte, spec_ok, Counted]
      exact ⟨rest, room⟩
  · simp [hn]

def spotTrees (A : Annotations) (p : Definition × Nat) :=
  (p.1.members.map (memberTrees A p.2)).sum + (p.1.tables.map (tableTrees A p.2)).sum

theorem count_trees_spec (ev : Evidence ra P A sizes)
    (idx : KeyTableRep index (onTwo (memberAnnAt ra))) (rep : ProgramRep rp P)
    (n : Usize) (hn : n.val ≤ stepRoom) :
    plan.room.count_trees n rp ra index sizes ⦃ r =>
      Counted (n.val + Annotations.spotNodes P A) r ⦄ := by
  unfold plan.room.count_trees plan.room.count_trees_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => rp.definitions.val.length - q.2.val)
    (inv := fun q => q.1.val ≤ stepRoom ∧
      q.1.val + ((P.definitions.zipIdx.drop q.2.val).map (spotTrees A)).sum =
        n.val + Annotations.spotNodes P A)
  · rintro ⟨m, i⟩ ⟨room, rest⟩
    dsimp only at room rest ⊢
    unfold plan.room.count_trees_loop.body
    by_cases h : i < alloc.vec.Vec.len rp.definitions
    · have lt : i.val < rp.definitions.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      obtain ⟨x, hx, hr⟩ := forall₂_getElem? rep.1 get
      obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      have pos : i.val < P.definitions.zipIdx.length := by simpa using valid
      rw [List.drop_eq_getElem_cons pos, List.map_cons, List.sum_cons, List.getElem_zipIdx] at rest
      simp only [spotTrees, Nat.zero_add] at rest
      simp only [h, ↓reduceIte]
      step with member_trees_spec ev idx get (List.getElem?_eq_getElem valid) hr m room as ⟨r, first⟩
      cases r with
      | Err s =>
        simp only [Counted] at first
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
        exact ⟨first.1, by omega⟩
      | Ok total =>
        simp only [Counted] at first
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with unit_trees_spec ev get (List.getElem?_eq_getElem valid) hr total first.2 as ⟨r, last⟩
        cases r with
        | Err s =>
          simp only [Counted] at last
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
          exact ⟨last.1, by omega⟩
        | Ok paid =>
          simp only [Counted] at last
          simp only [bind_ok]
          step as ⟨j, hj⟩
          rw [hj]
          exact ⟨by omega, by omega, by omega⟩
    · have stop : rp.definitions.val.length ≤ i.val := by scalar_tac
      rw [rep.1.length_eq, ← List.length_zipIdx (l := P.definitions) (i := 0)] at stop
      rw [List.drop_eq_nil_of_le stop, List.map_nil, List.sum_nil, Nat.add_zero] at rest
      simp only [h, ↓reduceIte, spec_ok, Counted]
      exact ⟨rest, room⟩
  · simp only [hn, true_and]
    rfl

end Lemma.Link.PlanRoom
